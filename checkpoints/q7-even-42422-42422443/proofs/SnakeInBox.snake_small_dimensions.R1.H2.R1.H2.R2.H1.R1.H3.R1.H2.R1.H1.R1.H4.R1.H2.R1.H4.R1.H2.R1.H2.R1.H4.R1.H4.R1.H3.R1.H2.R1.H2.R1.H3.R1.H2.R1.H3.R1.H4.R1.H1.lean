import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s34742 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506479) (lf 57349) (lf 57349)) (node (lf 221199) (lf 105559559241744) (lf 221199) (lf 221199)) (node (lf 1153027620231119008) (lf 860290892048072712) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 68727060930605) (lf 97867943788586) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1138699) (lf 3490145) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 8043555121041219354652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1941725) (lf 860290894329774122) (lf 1941725) (lf 1941725)) (node (lf 7986896951) (lf 127556905664586) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659219) (lf 107212584894488) (lf 10134659219) (lf 10134659219)) (node (lf 3825623061) (lf 981879283209945132) (lf 3825623061) (lf 3825623061)) (node (lf 67626072694859) (lf 1004413780195098684) (lf 67626072694859) (lf 67626072694859)) (lf 70926889492573)) (node (node (lf 119309428072601) (lf 13087146062) (lf 119309428072601) (lf 119309428072601)) (node (lf 138001394393259) (lf 12885819456) (lf 138001394393259) (lf 138001394393259)) (node (lf 15906709733) (lf 8707773004689676255240) (lf 15906709733) (lf 15906709733)) (lf 141304157634752))) (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 1318945) (lf 6862891440528599253016) (lf 1318945) (lf 1318945)) (node (lf 1876165) (lf 860288693293219852) (lf 1876165) (lf 1876165)) (node (lf 7449731119) (lf 8560262121186212380714) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 3178861) (lf 13624369291) (lf 13624369291)) (node (lf 1417261) (lf 9150449837458353291292) (lf 1417261) (lf 1417261)) (node (lf 12470404365078690807826) (lf 14966816828) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 70926621122665) (lf 134156257230956) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 86321931657349) (lf 107212853608476) (lf 86321931657349) (lf 86321931657349)) (node (lf 93694038668630720082395158) (lf 11677728814) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1567320846287716380) (lf 1098986074036666436) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 141304224653501)) (node (node (lf 10537361547) (lf 981902379597906006) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860077) (lf 16643981390) (lf 68723570860077) (lf 68723570860077)) (node (lf 6912794663) (lf 120955675049996) (lf 6912794663) (lf 6912794663)) (lf 3293449))) (node (node (node (lf 1613957) (lf 3227975) (lf 1613957) (lf 1613957)) (node (lf 352291) (lf 9297933715856727310360) (lf 352291) (lf 352291)) (node (lf 1777861) (lf 9932627988) (lf 1777861) (lf 1777861)) (node (lf 8255332435) (lf 115461069619256) (lf 8255332435) (lf 8255332435))) (node (node (lf 11610988683) (lf 3375481) (lf 11610988683) (lf 11610988683)) (node (lf 15906218125) (lf 1134992876326748188) (lf 15906218125) (lf 15906218125)) (node (lf 65426781003847) (lf 15570821224) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283577) (lf 9002893914660080746552) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10268893319) (lf 1135001672419401772) (lf 10268893319) (lf 10268893319)) (node (lf 3825655833) (lf 136351656640566) (lf 3825655833) (lf 3825655833)) (node (lf 12986944728738600517664) (lf 1099000918718709842) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 974959)) (node (node (lf 51129505521677) (lf 864774695634010128) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100906021037) (lf 16643981424) (lf 139100906021037) (lf 139100906021037)) (node (lf 1621361844068098150) (lf 111060607123476) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3326229))) (node (node (node (lf 7305658333200028598407) (lf 3277139) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503646887) (lf 10201186328) (lf 15503646887) (lf 15503646887)) (node (lf 15772377291) (lf 12819152934) (lf 15772377291) (lf 15772377291)) (node (lf 8389566579) (lf 111063828348996) (lf 8389566579) (lf 8389566579))) (node (node (lf 9346855575561) (lf 3408255) (lf 9346855575561) (lf 9346855575561)) (node (lf 3691405331) (lf 9297996777246626889772) (lf 3691405331) (lf 3691405331)) (node (lf 66526426882073) (lf 1099000916571226162) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255266907) (lf 9002893916859104002108) (lf 8255266907) (lf 8255266907))) (node (node (lf 31338296188937) (lf 1135014320695902262) (lf 31338296188937) (lf 31338296188937)) (node (lf 16711688377) (lf 136351925076026) (lf 16711688377) (lf 16711688377)) (node (lf 1990885) (lf 93467615510536) (lf 1990885) (lf 1990885)) (lf 1827007)) (node (node (lf 88521223348365) (lf 981879282806915088) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581247) (lf 122606687084582) (lf 1581247) (lf 1581247)) (node (lf 7181262891) (lf 9002983966861419020308) (lf 7181262891) (lf 7181262891)) (lf 3162407)))) (node (node (node (node (lf 155655) (lf 3424565) (lf 155655) (lf 155655)) (node (lf 1319055) (lf 14630469648) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 1004413776705437704) (lf 614467) (lf 614467)) (node (lf 13429788191944845590572) (lf 108863060230186) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5033271307) (lf 3195235) (lf 5033271307) (lf 5033271307)) (node (lf 96218878664843) (lf 95667980976156) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832672909) (lf 1004418177033715754) (lf 14832672909) (lf 14832672909)) (node (lf 16712130775) (lf 127557442535506) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 963877532842246168) (lf 12013723795) (lf 12013723795)) (node (lf 7852154901) (lf 9298276000423524368428) (lf 7852154901) (lf 7852154901)) (node (lf 8191345281055680184474) (lf 1044940129527726140) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 68726792364093)) (node (node (lf 7969822186296669536392) (lf 14362894422) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9224227824150620029082) (lf 9298122889031309770816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443613413) (lf 91268860657676) (lf 16443613413) (lf 16443613413)) (lf 3219847))) (node (node (node (lf 872488965) (lf 3473729) (lf 872488965) (lf 872488965)) (node (lf 6509830173) (lf 8043483061248158040088) (lf 6509830173) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 1004410478438940684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856946281) (lf 107764085456946) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944059559947) (lf 3309933) (lf 15944059559947) (lf 15944059559947)) (node (lf 59927477723149) (lf 119857237147676) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410953375891) (lf 13289119814) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926621024345) (lf 7969840214434912895026) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 83572884127876) (lf 837764092583575587) (lf 83572884127876) (lf 83572884127876)) (node (lf 101717107957911) (lf 1116988373153349678) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 1004421477447696454) (lf 139103053766813) (lf 139103053766813)) (lf 139104127525053)) (node (node (lf 14698111123) (lf 119859854442586) (lf 14698111123) (lf 14698111123)) (node (lf 8389140541) (lf 119861129461846) (lf 8389140541) (lf 8389140541)) (node (lf 15638257831) (lf 7231952416195958210572) (lf 15638257831) (lf 15638257831)) (lf 3244301))) (node (node (node (lf 2617319431) (lf 3195211) (lf 2617319431) (lf 2617319431)) (node (lf 1876101) (lf 7084369463003828371480) (lf 1876101) (lf 1876101)) (node (lf 14564237449) (lf 1004403881905946644) (lf 14564237449) (lf 14564237449)) (node (lf 16846332147) (lf 129754720993336) (lf 16846332147) (lf 16846332147))) (node (node (lf 774704907278172292) (lf 3539321) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11142328850567594852366) (lf 783720899605282860) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748167) (lf 15839518828) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956185305) (lf 7969903268128231079992) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14429642899) (lf 11677491246) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136281) (lf 1116992771199860790) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 1062972122370768988) (lf 843877) (lf 843877)) (lf 2105583)) (node (node (lf 51131384569869) (lf 774704900767711248) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472861) (lf 1135024762163822678) (lf 139101174472861) (lf 139101174472861)) (node (lf 1908967) (lf 127553281785876) (lf 1908967) (lf 1908967)) (lf 3473689))) (node (node (node (lf 9739988966106397196292) (lf 3178841) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1908903) (lf 10201464856) (lf 1908903) (lf 1908903)) (node (lf 1663173) (lf 1004406082137194534) (lf 1663173) (lf 1663173)) (node (lf 139104933028083) (lf 127556503011396) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224996691971784712) (lf 3539327) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 63225610002451) (lf 864785693971841068) (lf 63225610002451) (lf 63225610002451)) (node (lf 1549304248956297240) (lf 1004410481391730744) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16980599019) (lf 7453376426261984362564) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252200188107210772) (lf 981891933633462330) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1531963) (lf 9150566947541339553850) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 103363220307976) (lf 1892547) (lf 1892547)) (lf 8658067569)) (node (node (lf 103914386137229) (lf 11677319184) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 122609103093823) (lf 1581121) (lf 1581121)) (node (lf 15906726091) (lf 103365233573926) (lf 15906726091) (lf 15906726091)) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 1269903) (lf 16912449552) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 1098983321566609416) (lf 1663171) (lf 1663171)) (node (lf 16980484325) (lf 127554758180906) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033517067) (lf 3342691) (lf 5033517067) (lf 5033517067)) (node (lf 129204227498123) (lf 102265050841116) (lf 129204227498123) (lf 129204227498123)) (node (lf 43435743043599) (lf 1099000916034355242) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577781975) (lf 127557845188696) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 1135014318682636312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852236821) (lf 837765194645454894) (lf 7852236821) (lf 7852236821)) (node (lf 1810525) (lf 1004411581708681284) (lf 1810525) (lf 1810525)) (lf 114852675792886373586534460)) (node (node (lf 1946378259) (lf 786499) (lf 1946378259) (lf 1946378259)) (node (lf 4362575931) (lf 1135012667535917120) (lf 4362575931) (lf 4362575931)) (node (lf 1876165) (lf 97865930522636) (lf 1876165) (lf 1876165)) (lf 3293443))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 4362346513) (lf 6420241640352802766872) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575395639430) (lf 1004421473555382284) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1657395039200723052) (lf 120958225186866) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 24740957921293) (lf 3441009) (lf 24740957921293) (lf 24740957921293)) (node (lf 12684992683) (lf 138548935098396) (lf 12684992683) (lf 12684992683)) (node (lf 981902380672499858) (lf 14966997074) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445145505848) (lf 9002893911361545863218) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1677910035) (lf 864785690951942188) (lf 1677910035) (lf 1677910035)) (node (lf 135801968418983) (lf 105565330604086) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 1004418179181199434) (lf 794719) (lf 794719)) (lf 9445872513899808129212)) (node (node (lf 1286173) (lf 136352529055840) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 138552827412566) (lf 4094009373) (lf 4094009373)) (node (lf 16577781927) (lf 9002956940865608237068) (lf 16577781927) (lf 16577781927)) (lf 3457297))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 56628540203047) (lf 9150404799263056248856) (lf 56628540203047) (lf 56628540203047)) (node (lf 1908873) (lf 1004410478975811604) (lf 1908873) (lf 1908873)) (node (lf 16577880243) (lf 111063291478076) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 3391869) (lf 5301739535) (lf 5301739535)) (node (lf 131403384971407) (lf 819749696624312364) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571270) (lf 1004406082942500914) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9187586568371679461560) (lf 8560262128882793775160) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1253401) (lf 878304194132918326) (lf 1253401) (lf 1253401)) (node (lf 66524816023577) (lf 105565599039546) (lf 66524816023577) (lf 66524816023577)) (node (lf 942183) (lf 1099008064269221996) (lf 942183) (lf 942183)) (lf 2056431)) (node (node (lf 85837127663781805736280076) (lf 10469212176) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898730652) (lf 1117012562409160794) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 2040041) (lf 7969795161945964691476) (lf 2040041) (lf 2040041)) (lf 3473693))) (node (node (node (lf 1188963496839159812) (lf 3244381) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1515657) (lf 981868288093667352) (lf 1515657) (lf 1515657)) (node (lf 14832722117) (lf 1004418176765280294) (lf 14832722117) (lf 14832722117)) (node (lf 138555110105330) (lf 115462009143366) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1812111379) (lf 117660831105040) (lf 1812111379) (lf 1812111379)) (node (lf 133602945163411) (lf 1116987273641574444) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711884953) (lf 972882535221231672) (lf 16711884953) (lf 16711884953)) (node (lf 16846315707) (lf 8707908156658962727000) (lf 16846315707) (lf 16846315707))) (node (node (lf 119307280507029) (lf 1135014320964337722) (lf 119307280507029) (lf 119307280507029)) (node (lf 94902964506261946789871642) (lf 1116994970223247418) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1089999768121016514) (lf 115457848393736) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 8658034785)) (node (node (lf 6936696433977169445004) (lf 100062001020944) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806492703664705601568) (lf 860264503768612872) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250187) (lf 115459861659686) (lf 16846250187) (lf 16846250187)) (lf 3309867)))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 1138823) (lf 1138823)) (node (lf 1564823) (lf 138546787385360) (lf 1564823) (lf 1564823)) (node (lf 178125514752004) (lf 860280996711710732) (lf 178125514752004) (lf 178125514752004)) (node (lf 1957999) (lf 8560118005998136262698) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 3260777) (lf 13624254603) (lf 13624254603)) (node (lf 1053944579064430763) (lf 105563585773596) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 63228026216531) (lf 12819300408) (lf 63228026216531) (lf 63228026216531)) (node (lf 2039929) (lf 129757136912476) (lf 2039929) (lf 2039929))) (node (node (lf 1946361877) (lf 10469531676) (lf 1946361877) (lf 1946361877)) (node (lf 1387172460931514388) (lf 11677581358) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 68725987057693) (lf 1004423676336767044) (lf 68725987057693) (lf 68725987057693)) (lf 139105067180221)) (node (node (lf 3959644179) (lf 1597552) (lf 3959644179) (lf 3959644179)) (node (lf 4094124077) (lf 14362001486) (lf 4094124077) (lf 4094124077)) (node (lf 7047274567) (lf 108861046964236) (lf 7047274567) (lf 7047274567)) (lf 3178761))) (node (node (node (lf 10000375941) (lf 3293509) (lf 10000375941) (lf 10000375941)) (node (lf 12953329821) (lf 94568200896536) (lf 12953329821) (lf 12953329821)) (node (lf 1777863) (lf 1098983321835044876) (lf 1777863) (lf 1777863)) (node (lf 8255348851) (lf 103366441533496) (lf 8255348851) (lf 8255348851))) (node (node (lf 9887652997285959254020) (lf 3539313) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130304812884139) (lf 85769423945756) (lf 130304812884139) (lf 130304812884139)) (node (lf 1761367) (lf 14967046232) (lf 1761367) (lf 1761367)) (node (lf 136905775456473) (lf 7969840217733447778360) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3691175955) (lf 981879282807103532) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651826838) (lf 117659958689846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827035) (lf 1099000918181838922) (lf 1827035) (lf 1827035)) (lf 1056887)) (node (node (lf 51129237069837) (lf 1135043458626453624) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187757) (lf 138553095848026) (lf 106115557187757) (lf 106115557187757)) (node (lf 66528037642343) (lf 101165002326036) (lf 66528037642343) (lf 66528037642343)) (lf 3195157))) (node (node (node (lf 13355835527) (lf 3490127) (lf 13355835527) (lf 13355835527)) (node (lf 12282355879) (lf 105563317338136) (lf 12282355879) (lf 12282355879)) (node (lf 58829979639883) (lf 1062972117538930708) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224480056519836713138) (lf 127555966140476) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 3506557) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664260750) (lf 102266124582956) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 1004413779524010034) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 9003002001051137835064) (lf 8389615731) (lf 8389615731))) (node (node (lf 18143619751945) (lf 981891933365026870) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639129) (lf 9298023806540972556346) (lf 12416639129) (lf 12416639129)) (node (lf 876579) (lf 7231754255613330292744) (lf 876579) (lf 876579)) (lf 2023647)) (node (node (lf 103914386186389) (lf 837764092583575568) (lf 103914386186389) (lf 103914386186389)) (node (lf 532543) (lf 136347495825504) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 7969840197942238478356) (lf 7315742795) (lf 7315742795)) (lf 3440927))) (node (node (node (lf 10268778629) (lf 3375457) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 1116976278525575192) (lf 1400875) (lf 1400875)) (node (lf 14832722061) (lf 1099000915765919782) (lf 14832722061) (lf 14832722061)) (node (lf 2023543) (lf 129755660517446) (lf 2023543) (lf 2023543))) (node (node (lf 5570224147) (lf 878287699444989976) (lf 5570224147) (lf 5570224147)) (node (lf 133053122240658) (lf 11543642156) (lf 133053122240658) (lf 133053122240658)) (node (lf 67626206978131) (lf 1098983324787834936) (lf 67626206978131) (lf 67626206978131)) (lf 2072701)) (node (node (lf 119307817394325) (lf 105559559241763) (lf 119307817394325) (lf 119307817394325)) (node (lf 103916399648939) (lf 105559559356480) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258181) (lf 129751499767816) (lf 7047258181) (lf 7047258181)) (lf 8657838145)) (node (node (lf 8117414155484147122316) (lf 102261024309264) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118368) (lf 12818907144) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1941613) (lf 129753513033766) (lf 1941613) (lf 1941613)) (lf 3359023))))) (node (node (node (node (node (lf 90117) (lf 3522863) (lf 90117) (lf 90117)) (node (lf 86441664369572614215221262) (lf 1116998268757737488) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 1004406080123928584) (lf 1597507) (lf 1597507)) (node (lf 13429788193594314408036) (lf 101166478721066) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 90068884532266470469812234) (lf 774704904257503260) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1810573) (lf 1004406082405629994) (lf 1810573) (lf 1810573)) (node (lf 7986667575) (lf 129755928952906) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 10200834072) (lf 10403094675) (lf 10403094675)) (node (lf 7852204083) (lf 9298140892434703007788) (lf 7852204083) (lf 7852204083)) (node (lf 50033349713947) (lf 1004418178241675324) (lf 50033349713947) (lf 50033349713947)) (lf 68727329366109)) (node (node (lf 6789122479188201341064) (lf 136352529055822) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001260109979) (lf 136352327729216) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443580645) (lf 8707809033486695284744) (lf 16443580645) (lf 16443580645)) (lf 3162371))) (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 2214830105) (lf 7084252369413516525592) (lf 2214830105) (lf 2214830105)) (node (lf 1613957) (lf 1004403881369075724) (lf 1613957) (lf 1613957)) (node (lf 16040943791) (lf 9002983978956046925866) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 3195245) (lf 13624500363) (lf 13624500363)) (node (lf 33538124898317) (lf 9298023790048298139676) (lf 33538124898317) (lf 33538124898317)) (node (lf 12470512451469747699730) (lf 13153894463) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528306077785) (lf 6936804531906789441586) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 702645114753925252) (lf 1116999920441557020) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93696104730989123407855638) (lf 11677859886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846489067548) (lf 1099000917779185732) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 139104664527069)) (node (node (lf 12550643867) (lf 117660831187030) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 16912449614) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040927463) (lf 127552744914956) (lf 16040927463) (lf 16040927463)) (lf 3326217))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 6715398552731947221016) (lf 417827) (lf 417827)) (node (lf 1908933) (lf 12819005460) (lf 1908933) (lf 1908933)) (node (lf 8255332403) (lf 118759604551736) (lf 8255332403) (lf 8255332403))) (node (node (lf 95118293049477) (lf 3424633) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 9298275991627431346204) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 47834326425623) (lf 15571083368) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641238745) (lf 7969885253729721565240) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12282175639) (lf 1135014320024813612) (lf 12282175639) (lf 12282175639)) (node (lf 8120639543) (lf 138550679928886) (lf 8120639543) (lf 8120639543)) (node (lf 106390194929471084095537184) (lf 1004423677678944344) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 115457138689183988937637950)) (node (node (lf 33537050976269) (lf 10200743952) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 16912449648) (lf 139100906021021) (lf 139100906021021)) (node (lf 1621361844068098148) (lf 115458653700116) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3375385))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652230) (lf 117657945423896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698504331) (lf 14966636582) (lf 14698504331) (lf 14698504331)) (node (lf 8389599349) (lf 115461874925636) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143082815497) (lf 3441023) (lf 18143082815497) (lf 18143082815497)) (node (lf 7717969971) (lf 105564659515436) (lf 7717969971) (lf 7717969971)) (node (lf 66526963769369) (lf 860290895269298232) (lf 66526963769369) (lf 66526963769369)) (node (lf 8255266875) (lf 7969885255928744820796) (lf 8255266875) (lf 8255266875))) (node (node (lf 48930482233353) (lf 107214866595898) (lf 48930482233353) (lf 48930482233353)) (node (lf 136902151184537) (lf 138550948364346) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876163) (lf 8707628889501600137224) (lf 1876163) (lf 1876163)) (lf 9445859000902036996286)) (node (node (lf 103914654638229) (lf 94564442800144) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564859) (lf 1564767) (lf 1564859) (lf 1564859)) (node (lf 109412288176133265261412394) (lf 93469628776486) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3211559)))) (node (node (node (node (lf 155659) (lf 3359031) (lf 155659) (lf 155659)) (node (lf 1564833) (lf 786448) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 1004418174752014344) (lf 680003) (lf 680003)) (node (lf 13429788193594314358828) (lf 111062083518506) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5033287691) (lf 3228003) (lf 5033287691) (lf 5033287691)) (node (lf 129204361732267) (lf 7084369465202851627036) (lf 129204361732267) (lf 129204361732267)) (node (lf 15906414733) (lf 1004423674591936554) (lf 15906414733) (lf 15906414733)) (node (lf 16712130743) (lf 129756465823826) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 981891931351760920) (lf 12013756563) (lf 12013756563)) (node (lf 4094107669) (lf 100067235512366) (lf 4094107669) (lf 4094107669)) (node (lf 9224371956933029675162) (lf 1062972120223285308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672658419772)) (node (node (lf 7969822190145161576584) (lf 14630469667) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9224227824150619963546) (lf 981890278326222912) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1941733) (lf 7231871351402665394188) (lf 1941733) (lf 1941733)) (lf 3227907))) (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (node (lf 2214797329) (lf 702645111196188696) (lf 2214797329) (lf 2214797329)) (node (lf 12027736550504384708614) (lf 1004411577950584844) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 70926084186217) (lf 108863597101106) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 24740152582155) (lf 3342701) (lf 24740152582155) (lf 24740152582155)) (node (lf 1351112876580225036) (lf 10469769244) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 133605092909203) (lf 14966898758) (lf 133605092909203) (lf 133605092909203)) (node (lf 66527500640313) (lf 9002857882564526833714) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85771907383428) (lf 837764093187670060) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669491) (lf 7084387493895012302902) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353181) (lf 1004423676470984774) (lf 16980353181) (lf 16980353181)) (lf 9445872513900345131228)) (node (node (lf 12550627467) (lf 1117012567442522202) (lf 12550627467) (lf 12550627467)) (node (lf 35738221912093) (lf 14362083414) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911047) (lf 7305739392490930634764) (lf 16040911047) (lf 16040911047)) (lf 3293453))) (node (node (node (lf 4764803079) (lf 3244363) (lf 4764803079) (lf 4764803079)) (node (lf 15302230148) (lf 100065759117336) (lf 15302230148) (lf 15302230148)) (node (lf 15637979273) (lf 860290892853379092) (lf 15637979273) (lf 15637979273)) (node (lf 16443662547) (lf 134152767569976) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594819598) (lf 7084369473998944649260) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415303) (lf 16375513151) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360920) (lf 8117477220718175928376) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12282159239) (lf 13087653934) (lf 12282159239) (lf 12282159239)) (node (lf 4362543129) (lf 1135007169977778230) (lf 4362543129) (lf 4362543129)) (node (lf 876645) (lf 1099000919389798492) (lf 876645) (lf 876645)) (lf 2105567)) (node (node (lf 85835946946058649289785356) (lf 819740897712504848) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100905906333) (lf 1117010363386036310) (lf 139100905906333) (lf 139100905906333)) (node (lf 16712016101) (lf 129752305074196) (lf 16712016101) (lf 16712016101)) (lf 3490073))) (node (node (node (lf 1188959098322862084) (lf 3211609) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416508041) (lf 136349643374616) (lf 12416508041) (lf 12416508041)) (node (lf 1810635) (lf 1004410480183771174) (lf 1810635) (lf 1810635)) (node (lf 139104933028069) (lf 129755526299716) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224996691971768328) (lf 107214061027344) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 63225878437907) (lf 9150449846254446313516) (lf 63225878437907) (lf 63225878437907)) (node (lf 16711885015) (lf 1004411580903374904) (lf 16711885015) (lf 16711885015)) (node (lf 16980599003) (lf 8707908145663846449220) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252200188107210760) (lf 107214866743354) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064487979) (lf 102262098362426) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 107761266884616) (lf 1990891) (lf 1990891)) (lf 8658067553)) (node (node (lf 121506572181645) (lf 864791188308672528) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806208975238779568160) (lf 122609640030271) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906726059) (lf 107763280150566) (lf 15906726059) (lf 15906726059)) (lf 3162411)))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 1138821) (lf 1138821)) (node (lf 1564827) (lf 1135024762163740688) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 1099000913752653832) (lf 1728707) (lf 1728707)) (node (lf 15906676909) (lf 129753781469226) (lf 15906676909) (lf 15906676909))) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 102816082649227) (lf 837755299040804892) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322848423038629232654) (lf 12819251250) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577781943) (lf 129756868477016) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 878301993364799516) (lf 1220629) (lf 1220629)) (node (lf 1387141674337452052) (lf 864786791201767470) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 68725987057755) (lf 1004413780731969604) (lf 68725987057755) (lf 68725987057755)) (lf 139105067245805)) (node (node (lf 1946378251) (lf 1597536) (lf 1946378251) (lf 1946378251)) (node (lf 35738222026797) (lf 1116998268758130752) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892455) (lf 101164465455116) (lf 1892455) (lf 1892455)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 6509830161) (lf 6715389545532692463640) (lf 6509830161) (lf 6509830161)) (node (lf 1630405) (lf 1004423672578670604) (lf 1630405) (lf 1630405)) (node (lf 1657395039200723048) (lf 127555295051826) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887580933094851559428) (lf 3457393) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11611234445) (lf 963856088607408156) (lf 11611234445) (lf 11611234445)) (node (lf 1089988771729391762) (lf 14496235583) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554793) (lf 9002983983354093436978) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677910023) (lf 107213927071788) (lf 1677910023) (lf 1677910023)) (node (lf 7010591510958326464662) (lf 864791190456238134) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 1004421477716131914) (lf 778331) (lf 778331)) (lf 9335178535360133824700)) (node (node (lf 15944730714125) (lf 138551552344160) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107757) (lf 14630518874) (lf 8389107757) (lf 8389107757)) (node (lf 15503777959) (lf 91269397528596) (lf 15503777959) (lf 15503777959)) (lf 3490065))) (node (node (node (lf 11208302727) (lf 3359055) (lf 11208302727) (lf 11208302727)) (node (lf 10846928735012479320070) (lf 102264782405656) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15638143113) (lf 1004411578487455764) (lf 15638143113) (lf 15638143113)) (node (lf 16846315731) (lf 115461338054716) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154239499) (lf 3416479) (lf 3154239499) (lf 3154239499)) (node (lf 131403384938639) (lf 9150404810258172526636) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191327264458147414166) (lf 882810542271004722) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302006923448) (lf 8707836081472738623544) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 13745439023113) (lf 107214598160438) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526455) (lf 864793389479493690) (lf 12953526455) (lf 12953526455)) (node (lf 843843) (lf 1099008066416705644) (lf 843843) (lf 843843)) (lf 2056415)) (node (node (lf 85837127663780156267462668) (lf 85768349646864) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1135011022429847708) (lf 1135026961187078234) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925227) (lf 6936804515414115024916) (lf 1925227) (lf 1925227)) (lf 3490077))) (node (node (node (lf 10268778631) (lf 3277149) (lf 10268778631) (lf 10268778631)) (node (lf 1908921) (lf 9298140881439586730008) (lf 1908921) (lf 1908921)) (node (lf 15906463941) (lf 1004421475300212774) (lf 15906463941) (lf 15906463941)) (node (lf 136355885498596) (lf 118760544075846) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3422724115) (lf 13087014928) (lf 3422724115) (lf 3422724115)) (node (lf 133603213598867) (lf 117659287601196) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354006220952) (lf 1004421476508172344) (lf 136354006220952) (lf 136354006220952)) (node (lf 16846250203) (lf 9003074085033454960744) (lf 16846250203) (lf 16846250203))) (node (node (lf 119309428007063) (lf 12885426211) (lf 119309428007063) (lf 119309428007063)) (node (lf 94905178124558541550665770) (lf 1135009369001164858) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876069) (lf 118756383326216) (lf 1876069) (lf 1876069)) (lf 8658034753)) (node (node (lf 8117288054694580748428) (lf 100063074762768) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806492703664705568800) (lf 1004379691844468744) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846250155) (lf 118758396592166) (lf 16846250155) (lf 16846250155)) (lf 3326251)))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 1204359) (lf 1204359)) (node (lf 1826967) (lf 136347495825424) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 9395757068) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211023) (lf 7453367404769078444074) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 1053937981860438154) (lf 7896071240443822080028) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 50033618214931) (lf 14966784056) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440393833) (lf 134155183489116) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1677893637) (lf 13087506460) (lf 1677893637) (lf 1677893637)) (node (lf 1499191) (lf 95663954706478) (lf 1499191) (lf 1499191)) (node (lf 1567320846489067610) (lf 1044942878508122180) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 141304224719085)) (node (node (lf 6107127827) (lf 16643981347) (lf 6107127827) (lf 6107127827)) (node (lf 4094124061) (lf 14630469710) (lf 4094124061) (lf 4094124061)) (node (lf 7047274535) (lf 111060070252556) (lf 7047274535) (lf 7047274535)) (lf 3211529))) (node (node (node (lf 1155205) (lf 3342661) (lf 1155205) (lf 1155205)) (node (lf 12953329817) (lf 8043555118842196099096) (lf 12953329817) (lf 12953329817)) (node (lf 1908935) (lf 1099000914021089292) (lf 1908935) (lf 1908935)) (node (lf 7852679251) (lf 107764488110136) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887652997286160605188) (lf 3277173) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 130303739125901) (lf 1116978477548699676) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106587207) (lf 14765514844) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775456441) (lf 8117414170323392626744) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838659603) (lf 981891932693938220) (lf 5838659603) (lf 5838659603)) (node (lf 9076653868811560468630) (lf 119858981978166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 1004421478253002834) (lf 1827031) (lf 1827031)) (lf 1056879)) (node (node (lf 18143888187405) (lf 702645106632753168) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557187741) (lf 917600) (lf 106115557187741) (lf 106115557187741)) (node (lf 13282196226605860044900) (lf 103364025614356) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3227925))) (node (node (node (lf 11208417415) (lf 3539279) (lf 11208417415) (lf 11208417415)) (node (lf 11745419399) (lf 864774697781821464) (lf 11745419399) (lf 11745419399)) (node (lf 58829979607051) (lf 1098983322371915796) (lf 58829979607051) (lf 58829979607051)) (node (lf 2007157) (lf 129754989428796) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 3539325) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664227982) (lf 7896044227642150830124) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1777753) (lf 1004418177570586674) (lf 1777753) (lf 1777753)) (node (lf 8389615707) (lf 8707908139066776682552) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759285257) (lf 107214598307894) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622839) (lf 119859250413626) (lf 16711622839) (lf 16711622839)) (node (lf 106994141370981130044981282) (lf 8707493781512778776584) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2023615)) (node (node (lf 121506572230805) (lf 864785690750451728) (lf 121506572230805) (lf 121506572230805)) (node (lf 516155) (lf 138546787516512) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 8117414150532183326740) (lf 7315742763) (lf 7315742763)) (lf 3473695))) (node (node (node (lf 10268778629) (lf 3408225) (lf 10268778629) (lf 10268778629)) (node (lf 32438747504683) (lf 9298275989428408090648) (lf 32438747504683) (lf 32438747504683)) (node (lf 1810629) (lf 12819185706) (lf 1810629) (lf 1810629)) (node (lf 8121147507) (lf 134153707094086) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422773267) (lf 878296495538143256) (lf 3422773267) (lf 3422773267)) (node (lf 133053390676114) (lf 136350985551916) (lf 133053390676114) (lf 133053390676114)) (node (lf 51133398278171) (lf 1099000916973879352) (lf 51133398278171) (lf 51133398278171)) (lf 68727732084845)) (node (node (lf 101715094446217) (lf 105559559266368) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916399648923) (lf 117660629778496) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852630117) (lf 134149546344456) (lf 7852630117) (lf 7852630117)) (lf 17249050873)) (node (node (lf 8117414157133615890572) (lf 102262098051088) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1153027620231151800) (lf 14966390792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68727060930667) (lf 134151559610406) (lf 68727060930667) (lf 68727060930667)) (lf 3408175))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 155653) (lf 155653)) (node (lf 1319067) (lf 638992) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 1004410478170505224) (lf 565315) (lf 565315)) (node (lf 13429734148749317144620) (lf 103365502009386) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1812045835) (lf 3539297) (lf 1812045835) (lf 1812045835)) (node (lf 90068884532267569981440010) (lf 774704905331245084) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1941645) (lf 1004410480452206634) (lf 1941645) (lf 1941645)) (node (lf 16712130803) (lf 134153975529546) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 10201096216) (lf 12013707411) (lf 12013707411)) (node (lf 4094058517) (lf 1116987273641721900) (lf 4094058517) (lf 4094058517)) (node (lf 67626072694811) (lf 1004421476776607804) (lf 67626072694811) (lf 67626072694811)) (lf 68727329366077)) (node (node (lf 7969714099905612644488) (lf 138546787237955) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7010609527555859234970) (lf 138551351017536) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638241477) (lf 8707854069482969071624) (lf 15638241477) (lf 15638241477)) (lf 3187075))) (node (node (node (lf 873778601320824964) (lf 3408193) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 2214830097) (lf 85772107743256) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 1004406080392364044) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 101167015591986) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 10469621788) (lf 59927477723179) (lf 59927477723179)) (node (lf 12470512453668770955282) (lf 13154902084) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528306077753) (lf 7969822200036403380274) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 702645114753925252) (lf 1135014318951071772) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93696104730989123407757334) (lf 136351119769646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353243) (lf 1004413780866187334) (lf 16980353243) (lf 16980353243)) (lf 139104664527037)) (node (node (lf 14698127515) (lf 117660831318102) (lf 14698127515) (lf 14698127515)) (node (lf 4362575917) (lf 119853210615886) (lf 4362575917) (lf 4362575917)) (node (lf 16577798375) (lf 129751768203276) (lf 16577798375) (lf 16577798375)) (lf 3178765))) (node (node (node (lf 1006706695) (lf 3342663) (lf 1006706695) (lf 1006706695)) (node (lf 1417349) (lf 95667712540696) (lf 1417349) (lf 1417349)) (node (lf 1613961) (lf 14966489108) (lf 1613961) (lf 1613961)) (node (lf 7718199347) (lf 120958627840056) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246853) (lf 3449251) (lf 10537246853) (lf 10537246853)) (node (lf 1433647) (lf 7084333445201925619756) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 15838576703) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641238713) (lf 8117459206319666413624) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429659287) (lf 107214061289518) (lf 14429659287) (lf 14429659287)) (node (lf 35737953558553) (lf 963870383332311094) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450695200) (lf 1062972122102333528) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2105595)) (node (node (lf 51129237020685) (lf 83569326358544) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557073053) (lf 138555109113976) (lf 106115557073053) (lf 106115557073053)) (node (lf 16712016103) (lf 118757188632596) (lf 16712016103) (lf 16712016103)) (lf 3408153))) (node (node (node (lf 13745036271623) (lf 3490135) (lf 13745036271623) (lf 13745036271623)) (node (lf 1515687) (lf 119856968712216) (lf 1515687) (lf 1515687)) (node (lf 15772246155) (lf 1004400584578973734) (lf 15772246155) (lf 15772246155)) (node (lf 8389566565) (lf 118760409858116) (lf 8389566565) (lf 8389566565))) (node (node (lf 10035172900632860393480) (lf 3473791) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3959840787) (lf 7896071249239915102252) (lf 3959840787) (lf 3959840787)) (node (lf 1549291054346977304) (lf 1004406083345154104) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 8255135803) (lf 7969939299124273365052) (lf 8255135803) (lf 8255135803))) (node (node (lf 48932092846089) (lf 13087752250) (lf 48932092846089) (lf 48932092846089)) (node (lf 16711622809) (lf 963872582355566650) (lf 16711622809) (lf 16711622809)) (node (lf 1925351) (lf 97865662087176) (lf 1925351) (lf 1925351)) (lf 2105473)) (node (node (lf 103914654638221) (lf 1116987273641295888) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564855) (lf 122607492390962) (lf 1564855) (lf 1564855)) (node (lf 16040960235) (lf 97867675353126) (lf 16040960235) (lf 16040960235)) (lf 3227943)))) (node (node (node (node (lf 286739) (lf 3408183) (lf 286739) (lf 286739)) (node (lf 1826977) (lf 917520) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 1004421473286946824) (lf 1614019) (lf 1614019)) (node (lf 16980484331) (lf 118758665027626) (lf 16980484331) (lf 16980484331))) (node (node (lf 2885902347) (lf 3260771) (lf 2885902347) (lf 2885902347)) (node (lf 102815948431499) (lf 100066027552796) (lf 102815948431499) (lf 102815948431499)) (node (lf 1062970471896088716) (lf 1062972119015325738) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880279) (lf 134154512400466) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 107212585041944) (lf 14161240211) (lf 14161240211)) (node (lf 7852236857) (lf 9150404811357684154414) (lf 7852236857) (lf 7852236857)) (node (lf 9224371956933029609626) (lf 1098983325056270396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 114852675792889672658288700)) (node (node (lf 7969822190145161560200) (lf 14631329882) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9224227823600260169882) (lf 105560633245760) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547845) (lf 7305658327697637818380) (lf 16443547845) (lf 16443547845)) (lf 3260675))) (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (node (lf 4362346521) (lf 9150287705672744402968) (lf 4362346521) (lf 4362346521)) (node (lf 15503909063) (lf 1004413776973873164) (lf 15503909063) (lf 15503909063)) (node (lf 13577380161132323242088) (lf 111062620389426) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944059559941) (lf 3285391) (lf 15944059559941) (lf 15944059559941)) (node (lf 11068532865973856059404) (lf 10469900316) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 133605361344659) (lf 14966931530) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445950943320) (lf 7748515314347014651954) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 85772108734596) (lf 878304193461829676) (lf 85772108734596) (lf 85772108734596)) (node (lf 101717107859607) (lf 837769592691966006) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553297944732) (lf 1062972120894373958) (lf 138553297944732) (lf 138553297944732)) (lf 9445872513900345131196)) (node (node (lf 14698111115) (lf 1135026965952036954) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311917) (lf 14362214486) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040911015) (lf 7969822179145682452492) (lf 16040911015) (lf 16040911015)) (lf 3326221))) (node (node (node (lf 4765048839) (lf 3260747) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 819738701508034584) (lf 1368103) (lf 1368103)) (node (lf 1908953) (lf 1004406080929234964) (lf 1908953) (lf 1908953)) (node (lf 16443662515) (lf 107764756545596) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973579) (lf 3219847) (lf 1140973579) (lf 1140973579)) (node (lf 96218744414351) (lf 100067101294636) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164807) (lf 16376127604) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360888) (lf 8560199078488010473528) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642887) (lf 107214061436974) (lf 14429642887) (lf 14429642887)) (node (lf 8120705081) (lf 1116992771199991862) (lf 8120705081) (lf 8120705081)) (node (lf 942181) (lf 1062977068226936936) (lf 942181) (lf 942181)) (lf 2105535)) (node (node (lf 85837127537679366701088780) (lf 837755296490422288) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 864795044787617948) (lf 1135024762163953750) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16712016101) (lf 134150351650836) (lf 16712016101) (lf 16712016101)) (lf 3375389))) (node (node (node (lf 1188963496369373188) (lf 3277145) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637880999) (lf 138548666662936) (lf 15637880999) (lf 15637880999)) (node (lf 1941707) (lf 1004411579695415334) (lf 1941707) (lf 1941707)) (node (lf 1135043461982863588) (lf 134153572876356) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1204243) (lf 13086867472) (lf 1204243) (lf 1204243)) (node (lf 102816619585683) (lf 9298023798844391161900) (lf 102816619585683) (lf 102816619585683)) (node (lf 14564384921) (lf 1004413779926663224) (lf 14564384921) (lf 14564384921)) (node (lf 16980598971) (lf 9003056050843736145988) (lf 16980598971) (lf 16980598971))) (node (node (lf 84122774184073) (lf 107214866874426) (lf 84122774184073) (lf 84122774184073)) (node (lf 67623924949035) (lf 1116994970223116346) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 108860778528776) (lf 1925315) (lf 1925315)) (lf 8658067521)) (node (node (lf 121508719730837) (lf 12214255632) (lf 121508719730837) (lf 121508719730837)) (node (lf 11806492703664705601592) (lf 122610042732607) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943819) (lf 108862791794726) (lf 16040943819) (lf 16040943819)) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 1826971) (lf 119853210615824) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 860268902083624972) (lf 1613893) (lf 1613893)) (node (lf 16980484269) (lf 134151828045866) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403029131) (lf 3211625) (lf 10403029131) (lf 10403029131)) (node (lf 129205167055019) (lf 837755300114546716) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339945998) (lf 14966734898) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577650871) (lf 134154915053656) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677893651) (lf 878304192388087836) (lf 1677893651) (lf 1677893651)) (node (lf 1387172460931514418) (lf 105564793733166) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 53332555816989) (lf 1004418178778546244) (lf 53332555816989) (lf 53332555816989)) (lf 139105067245789)) (node (node (lf 3959660571) (lf 917539) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 1135012667536048192) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449944167) (lf 103363488743436) (lf 7449944167) (lf 7449944167)) (lf 3326211))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (node (lf 6510092321) (lf 7084324427007554584600) (lf 6510092321) (lf 6510092321)) (node (lf 14564253893) (lf 1044940126306500620) (lf 14564253893) (lf 14564253893)) (node (lf 1657395039200706664) (lf 129754318340146) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15906218155) (lf 981870488190664732) (lf 15906218155) (lf 15906218155)) (node (lf 1089990970752647314) (lf 14497079384) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554777) (lf 7305757431078695960632) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3691192343) (lf 13087637548) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 864791191529979958) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 1004423676739420234) (lf 778327) (lf 778327)) (lf 9445872510601273245884)) (node (node (lf 51129237069845) (lf 136352529055856) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107741) (lf 14630649946) (lf 8389107741) (lf 8389107741)) (node (lf 9076870068535266164902) (lf 93468420816916) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522833))) (node (node (node (lf 13355786375) (lf 3440975) (lf 13355786375) (lf 13355786375)) (node (lf 10847144907794593103878) (lf 7896044216647034552344) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044953874094915720) (lf 1004421474092253204) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16846315699) (lf 118759872987196) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723147) (lf 3441021) (lf 5301723147) (lf 5301723147)) (node (lf 855780147877691534) (lf 9297978762848117375020) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571222) (lf 1004410480989077554) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854496202495295672) (lf 8560280143281303289912) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 31337759301641) (lf 13087719478) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719513) (lf 864793390553235514) (lf 106115288719513) (lf 106115288719513)) (node (lf 843811) (lf 76974940848136) (lf 843811) (lf 843811)) (lf 2056383)) (node (node (lf 85837127663781805736230924) (lf 1116978477548142608) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1135012671898615964) (lf 1135026961187209306) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7449976939) (lf 7453331363877431509012) (lf 7449976939) (lf 7449976939)) (lf 3522845))) (node (node (node (lf 10268778631) (lf 3342685) (lf 10268778631) (lf 10268778631)) (node (lf 1908873) (lf 1116976278525444120) (lf 1908873) (lf 1908873)) (node (lf 13624713357) (lf 1004423674323501094) (lf 13624713357) (lf 13624713357)) (node (lf 138554908754148) (lf 120959567364166) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570207763) (lf 13087146000) (lf 5570207763) (lf 5570207763)) (node (lf 102266796662930) (lf 119858310889516) (lf 102266796662930) (lf 102266796662930)) (node (lf 1794139) (lf 1044940129259290680) (lf 1794139) (lf 1794139)) (lf 16846250171)) (node (node (lf 88520954912905) (lf 12885450816) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550665754) (lf 9298276008120105762874) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 120955406614536) (lf 7315726437) (lf 7315726437)) (lf 8657969249)) (node (node (lf 8117414157133615939732) (lf 1116992771199516688) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171361) (lf 1004384089891045384) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772246187) (lf 120957419880486) (lf 15772246187) (lf 15772246187)) (lf 3391789)))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 1826959) (lf 138546787516432) (lf 1826959) (lf 1826959)) (node (lf 1459221259480481796) (lf 12818939916) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584210991) (lf 7969885246033140170794) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 3342697) (lf 13624270987) (lf 13624270987)) (node (lf 1053944578930204810) (lf 864776896805077020) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 63228026183699) (lf 12616982588) (lf 63228026183699) (lf 63228026183699)) (node (lf 66528440295513) (lf 129757942218856) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182728842672787832836) (lf 981891931620196380) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772796967) (lf 117659421818926) (lf 31339772796967) (lf 31339772796967)) (node (lf 1567305453124927516) (lf 1062957277017636932) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 141304224719069)) (node (node (lf 6107389979) (lf 16644595832) (lf 6107389979) (lf 6107389979)) (node (lf 8389107771) (lf 786510) (lf 8389107771) (lf 8389107771)) (node (lf 7449927719) (lf 115458116829196) (lf 7449927719) (lf 7449927719)) (lf 3227913))) (node (node (node (lf 1220741) (lf 3162439) (lf 1220741) (lf 1220741)) (node (lf 105563922071704) (lf 774702705234247704) (lf 105563922071704) (lf 105563922071704)) (node (lf 1630345) (lf 1004393986301149204) (lf 1630345) (lf 1630345)) (node (lf 7852679219) (lf 108863999754296) (lf 7852679219) (lf 7852679219))) (node (node (lf 95118293049483) (lf 3309941) (lf 95118293049483) (lf 95118293049483)) (node (lf 12684992653) (lf 1134992876326617116) (lf 12684992653) (lf 12684992653)) (node (lf 65426915254355) (lf 14967079004) (lf 65426915254355) (lf 65426915254355)) (node (lf 141303956283625) (lf 8707709980683172020280) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838921751) (lf 107213927219244) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 12214599734) (lf 1515577) (lf 1515577)) (node (lf 53332555800609) (lf 1004423677276291154) (lf 53332555800609) (lf 53332555800609)) (lf 1007735)) (node (node (lf 51129505521685) (lf 774702701744422928) (lf 51129505521685) (lf 51129505521685)) (node (lf 139101174472891) (lf 16643981408) (lf 139101174472891) (lf 139101174472891)) (node (lf 1621357445551800420) (lf 107762072190996) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3277077))) (node (node (node (lf 13355901063) (lf 3162451) (lf 13355901063) (lf 13355901063)) (node (lf 15503581351) (lf 864774698855563288) (lf 15503581351) (lf 15503581351)) (node (lf 12175328513094792527882) (lf 1099000914557960212) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727597867123) (lf 134153036005436) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222791) (lf 3359103) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 837764095133827116) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 1004423675128807474) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615675) (lf 9003074058645175894072) (lf 8389615675) (lf 8389615675))) (node (node (lf 48929945329673) (lf 107214598438966) (lf 48929945329673) (lf 48929945329673)) (node (lf 136901614297241) (lf 12483035194) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892581) (lf 81372987424776) (lf 1892581) (lf 1892581)) (lf 1958111)) (node (node (lf 103914386186381) (lf 11543085072) (lf 103914386186381) (lf 103914386186381)) (node (lf 516151) (lf 1135043453861691488) (lf 516151) (lf 516151)) (node (lf 7449960523) (lf 9002857866071852417044) (lf 7449960523) (lf 7449960523)) (lf 3490079))) (node (node (node (lf 1122437) (lf 3440993) (lf 1122437) (lf 1122437)) (node (lf 32438747488267) (lf 7084324429206577840156) (lf 32438747488267) (lf 32438747488267)) (node (lf 1941701) (lf 14966669354) (lf 1941701) (lf 1941701)) (node (lf 8121147479) (lf 118760812511306) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 878301993096364056) (lf 5570256915) (lf 5570256915)) (node (lf 1089973376620322962) (lf 138550008840236) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 67626206978123) (lf 882810542942093372) (lf 67626206978123) (lf 67626206978123)) (lf 68727732019293)) (node (node (lf 119307280490633) (lf 1597518) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001394393267) (lf 119859653066816) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315693637) (lf 7969822176946659196936) (lf 7315693637) (lf 7315693637)) (lf 17249050817)) (node (node (lf 270363) (lf 1135009369000722448) (lf 270363) (lf 270363)) (node (lf 9445602264933595545760) (lf 1004400582565707784) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129722712109) (lf 7969840207837843128358) (lf 62129722712109) (lf 62129722712109)) (lf 3440943))))) (node (node (node (node (node (lf 90119) (lf 3391797) (lf 90119) (lf 90119)) (node (lf 1319063) (lf 14362001424) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 1004411577682149384) (lf 581699) (lf 581699)) (node (lf 13429788193594314407980) (lf 107763548586026) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 2885787659) (lf 3162467) (lf 2885787659) (lf 2885787659)) (node (lf 102816082665643) (lf 9297933718055750565916) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906611397) (lf 1004413778987139114) (lf 15906611397) (lf 15906611397)) (node (lf 16712130791) (lf 118761349382226) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 13087473688) (lf 14161191059) (lf 14161191059)) (node (lf 7852236851) (lf 1135001672419639340) (lf 7852236851) (lf 7852236851)) (node (lf 9224371956933029675210) (lf 1004423675799896124) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 68727329235005)) (node (node (lf 7969822190145161576596) (lf 138551552344142) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150620029098) (lf 963875879816708160) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1908965) (lf 81373255860236) (lf 1908965) (lf 1908965)) (lf 3195139))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 4362346525) (lf 7895909108658213191704) (lf 4362346525) (lf 4362346525)) (node (lf 47834057990151) (lf 882810539720867852) (lf 47834057990151) (lf 47834057990151)) (node (lf 131407344877742) (lf 103366038880306) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1155085) (lf 3260781) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 117658213859356) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361377491) (lf 14966882372) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305946681) (lf 8117396152626348228658) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85772108734610) (lf 878301994438541356) (lf 85772108734610) (lf 85772108734610)) (node (lf 101717107957927) (lf 138550143057966) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 1004418178912763974) (lf 14832853149) (lf 14832853149)) (lf 139104664395965)) (node (node (lf 12550627475) (lf 1135024766928781398) (lf 12550627475) (lf 12550627475)) (node (lf 4362575901) (lf 136347495694414) (lf 4362575901) (lf 4362575901)) (node (lf 15638257863) (lf 134149814779916) (lf 15638257863) (lf 15638257863)) (lf 3195149))) (node (node (node (lf 1543577607) (lf 3162443) (lf 1543577607) (lf 1543577607)) (node (lf 1876141) (lf 9150368770466037219352) (lf 1876141) (lf 1876141)) (node (lf 15638143173) (lf 1004400583371014164) (lf 15638143173) (lf 15638143173)) (node (lf 16577896691) (lf 127555697705016) (lf 16577896691) (lf 16577896691))) (node (node (lf 11611119757) (lf 3506553) (lf 11611119757) (lf 11611119757)) (node (lf 61026049810471) (lf 95669054717996) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215052822) (lf 15839256684) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641107641) (lf 8560181064089500958776) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12282159251) (lf 11677319203) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023607) (lf 100063075106870) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450662432) (lf 1099000919121363032) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 2105591)) (node (node (lf 51131384569877) (lf 1116976278524854288) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472877) (lf 1117010363385905238) (lf 139101174472877) (lf 139101174472877)) (node (lf 16712016103) (lf 120956211920916) (lf 16712016103) (lf 16712016103)) (lf 3424537))) (node (node (node (lf 13745036271621) (lf 3539287) (lf 13745036271621) (lf 13745036271621)) (node (lf 1368201) (lf 10201333784) (lf 1368201) (lf 1368201)) (node (lf 1053962173196812426) (lf 1004403883113906214) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13724936103172250681444) (lf 120959433146436) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1224996691971784716) (lf 3506559) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 7717937171) (lf 864785692898099244) (lf 7717937171) (lf 7717937171)) (node (lf 1549304248486510616) (lf 882810542673657912) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16980599027) (lf 9002983988851651575868) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054144109948558278664) (lf 963877535123947578) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1116998273120780440) (lf 9298122885732774887482) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1990887) (lf 101164197019656) (lf 1990887) (lf 1990887)) (lf 8658067577)) (node (node (lf 121506840682637) (lf 1135001672419213328) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564847) (lf 122608834625599) (lf 1564847) (lf 1564847)) (node (lf 16846266603) (lf 101166210285606) (lf 16846266603) (lf 16846266603)) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 16643981328) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 1004423672310235144) (lf 1630403) (lf 1630403)) (node (lf 15906726061) (lf 120957688315946) (lf 15906726061) (lf 15906726061))) (node (node (lf 5033385995) (lf 3309923) (lf 5033385995) (lf 5033385995)) (node (lf 129205167038635) (lf 819740901605031964) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028197556295) (lf 1098983323848310826) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880247) (lf 120960775323736) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 1116999920173121560) (lf 14161436819) (lf 14161436819)) (node (lf 7852204053) (lf 102266258800686) (lf 7852204053) (lf 7852204053)) (node (lf 9224371956382669815962) (lf 1099000917242314812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 114852675792889672121417788)) (node (node (lf 1269787) (lf 786467) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1116998268757999680) (lf 1548349) (lf 1548349)) (node (lf 2007269) (lf 93467883945996) (lf 2007269) (lf 2007269)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 6509830169) (lf 9297861658262689251352) (lf 6509830169) (lf 6509830169)) (node (lf 14430036103) (lf 1004418175020449804) (lf 14430036103) (lf 14430036103)) (node (lf 1657386792662171752) (lf 118759201898546) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 24740152582149) (lf 3375473) (lf 24740152582149) (lf 24740152582149)) (node (lf 1351139265865949196) (lf 136349911810076) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1089990970954113218) (lf 14094426194) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445950812216) (lf 8560172053591711318066) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237015) (lf 864785690750451747) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 837769593765707830) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 1099000917913403462) (lf 1826911) (lf 1826911)) (lf 9445872513900345000124)) (node (node (lf 14698373275) (lf 13087146080) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311901) (lf 136353804124246) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781959) (lf 8560117989505461846028) (lf 16577781959) (lf 16577781959)) (lf 3375377))) (node (node (node (lf 9597689991) (lf 3293515) (lf 9597689991) (lf 9597689991)) (node (lf 30239724199943) (lf 819738702581776408) (lf 30239724199943) (lf 30239724199943)) (node (lf 1777801) (lf 882810540257738772) (lf 1777801) (lf 1777801)) (node (lf 16577880275) (lf 108864268189756) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 3375485) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971431) (lf 7896026213243641315372) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211661586583) (lf 16376389748) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812229816) (lf 8117513249515194957880) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429905047) (lf 107214061568046) (lf 14429905047) (lf 14429905047)) (node (lf 8120639513) (lf 1135007169977909302) (lf 8120639513) (lf 8120639513)) (node (lf 876647) (lf 1099005865245966440) (lf 876647) (lf 876647)) (lf 2056439)) (node (node (lf 85837127663781805736280084) (lf 864776894657298448) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135012671898730668) (lf 119854284406874) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1908965) (lf 6936777493816350752788) (lf 1908965) (lf 1908965)) (lf 3391773))) (node (node (node (lf 1188963496839159814) (lf 3178845) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15637733513) (lf 9298122867041077215256) (lf 15637733513) (lf 15637733513)) (node (lf 1663117) (lf 1004413778718703654) (lf 1663117) (lf 1663117)) (node (lf 1135043461982863588) (lf 111063962566726) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1543675923) (lf 1597456) (lf 1543675923) (lf 1543675923)) (node (lf 133603213631667) (lf 11543363628) (lf 133603213631667) (lf 133603213631667)) (node (lf 136903762043033) (lf 1004418177973239864) (lf 136903762043033) (lf 136903762043033)) (node (lf 16846315739) (lf 9003074065242245660740) (lf 16846315739) (lf 16846315739))) (node (node (lf 101715094462613) (lf 1116999922454822970) (lf 101715094462613) (lf 101715094462613)) (node (lf 67623924883483) (lf 1135009369001033786) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990851) (lf 111059801817096) (lf 1990851) (lf 1990851)) (lf 8658034801)) (node (node (lf 121508719730829) (lf 963870381587218448) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288241696) (lf 134155384815679) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943787) (lf 111061815083046) (lf 16040943787) (lf 16040943787)) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 1237135) (lf 136347495694352) (lf 1237135) (lf 1237135)) (node (lf 178127595151426) (lf 1004393985764278284) (lf 178127595151426) (lf 178127595151426)) (node (lf 1135037413930598572) (lf 7969822195638356869162) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11476770955) (lf 3228009) (lf 11476770955) (lf 11476770955)) (node (lf 837765199746654346) (lf 9297996768450533867548) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12322920488879339913230) (lf 12348547128) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9150697582724241866934) (lf 127558113624156) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1946329107) (lf 10469269532) (lf 1946329107) (lf 1946329107)) (node (lf 11363716799950966112276) (lf 864786792409727022) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 68725718605853) (lf 1004421477313478724) (lf 68725718605853) (lf 68725718605853)) (lf 139105067245757)) (node (node (lf 6107144219) (lf 917571) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 9298276011418640646208) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986815079) (lf 107761535320076) (lf 7986815079) (lf 7986815079)) (lf 3350935))) (node (node (node (lf 1122437) (lf 3260741) (lf 1122437) (lf 1122437)) (node (lf 10805813401) (lf 774702704026288152) (lf 10805813401) (lf 10805813401)) (node (lf 15637995717) (lf 1062972117002059788) (lf 15637995717) (lf 15637995717)) (node (lf 1990771) (lf 134152364916786) (lf 1990771) (lf 1990771))) (node (node (lf 9887652997286160605194) (lf 3506545) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 103915460059277) (lf 9150566931048665137180) (lf 103915460059277) (lf 103915460059277)) (node (lf 8929206034056095482002) (lf 14496292952) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 7748479288848530505784) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838675991) (lf 963877534184423468) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651925142) (lf 9150449851752004452406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 1062972121162809418) (lf 778319) (lf 778319)) (lf 1056891)) (node (node (lf 33537051025421) (lf 138551552344176) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570745373) (lf 136354072559706) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908841) (lf 97866467393556) (lf 1908841) (lf 1908841)) (lf 3178773))) (node (node (node (lf 11208351879) (lf 3457359) (lf 11208351879) (lf 11208351879)) (node (lf 10847144912192639614982) (lf 837753100017549336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 1004423673115541524) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 120958896275516) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723143) (lf 3473789) (lf 5301723143) (lf 5301723143)) (node (lf 1071961176664260774) (lf 7084387488397454164012) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061472918) (lf 1004411580500721714) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 8707854095871248138296) (lf 2056315) (lf 2056315))) (node (node (lf 48929945346057) (lf 963877534855512118) (lf 48929945346057) (lf 48929945346057)) (node (lf 136902151184567) (lf 9150449853951027707962) (lf 136902151184567) (lf 136902151184567)) (node (lf 942187) (lf 6789032397843495747592) (lf 942187) (lf 942187)) (lf 2023663)) (node (node (lf 86322065875085) (lf 819749693805658128) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 9298276025712291807322) (lf 1564735) (lf 1564735)) (node (lf 8255283307) (lf 7748479269057321205780) (lf 8255283307) (lf 8255283307)) (lf 3359007))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 127555698213000) (lf 1134990677303361560) (lf 127555698213000) (lf 127555698213000)) (node (lf 15906611403) (lf 1062972118746890278) (lf 15906611403) (lf 15906611403)) (node (lf 138555110105316) (lf 127556637229126) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 3422740499) (lf 136352529055760) (lf 3422740499) (lf 3422740499)) (node (lf 133053390700723) (lf 11543511084) (lf 133053390700723) (lf 133053390700723)) (node (lf 51133398278219) (lf 1062972119954849848) (lf 51133398278219) (lf 51133398278219)) (lf 16846119099)) (node (node (lf 101715631349909) (lf 13087801408) (lf 101715631349909) (lf 101715631349909)) (node (lf 94905178124558541550600218) (lf 12885540928) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 127552476479496) (lf 7852597349) (lf 7852597349)) (lf 8657969217)) (node (node (lf 8117414157133615939724) (lf 12482723856) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197728441) (lf 1004393985495842824) (lf 141300197728441) (lf 141300197728441)) (node (lf 9224444023324234301610) (lf 127554489745446) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457325)))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 8191210140627507527822) (lf 1135043453861691408) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1459221259480481796) (lf 14966423564) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960527) (lf 9002920928561263624234) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476885643) (lf 3506539) (lf 11476885643) (lf 11476885643)) (node (lf 1053944579064422538) (lf 864776897878818844) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12470512453668972421186) (lf 12819333180) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528440295481) (lf 134155988795496) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 86321931657363) (lf 107212853477404) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633258023) (lf 119858445107246) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839492374438441861148) (lf 1062972120760156228) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224719037)) (node (node (lf 10537361555) (lf 16913031292) (lf 10537361555) (lf 10537361555)) (node (lf 33539064438813) (lf 917582) (lf 33539064438813) (lf 33539064438813)) (node (lf 7986798631) (lf 118756651761676) (lf 7986798631) (lf 7986798631)) (lf 3260681))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (node (lf 319523) (lf 9150359763266782461976) (lf 319523) (lf 319523)) (node (lf 14564253833) (lf 1004396185324437524) (lf 14564253833) (lf 14564253833)) (node (lf 7986896947) (lf 111063023042616) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537246859) (lf 3252619) (lf 10537246859) (lf 10537246859)) (node (lf 15906349229) (lf 1116978477548830748) (lf 15906349229) (lf 15906349229)) (node (lf 48934106587159) (lf 15570108479) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956283609) (lf 9002857885863061717048) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10268893331) (lf 1135001672419213347) (lf 10268893331) (lf 10268893331)) (node (lf 4362543159) (lf 12214730806) (lf 4362543159) (lf 4362543159)) (node (lf 12987084341976450695256) (lf 1062972121699680338) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 1007727)) (node (node (lf 33537319477261) (lf 819738698689216528) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399599773) (lf 16912449632) (lf 103916399599773) (lf 103916399599773)) (node (lf 1621361843598311524) (lf 108861583835156) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3293461))) (node (node (node (lf 13356032135) (lf 3227987) (lf 13356032135) (lf 13356032135)) (node (lf 12282290311) (lf 9150449835259330035736) (lf 12282290311) (lf 12282290311)) (node (lf 12175328519691862294538) (lf 11140587558) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121131123) (lf 108864805060676) (lf 8121131123) (lf 8121131123))) (node (node (lf 95667109314694) (lf 3383707) (lf 95667109314694) (lf 95667109314694)) (node (lf 3959873587) (lf 9150422824656682041388) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348761) (lf 1044940128856637490) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255332411) (lf 8560172059089269456956) (lf 8255332411) (lf 8255332411))) (node (node (lf 48932092846101) (lf 1116999922186387510) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526425) (lf 12483166266) (lf 12953526425) (lf 12953526425)) (node (lf 1925349) (lf 91268592222216) (lf 1925349) (lf 1925349)) (lf 1958079)) (node (node (lf 121506572230797) (lf 963864884028997648) (lf 121506572230797) (lf 121506572230797)) (node (lf 516143) (lf 1135043453861691504) (lf 516143) (lf 516143)) (node (lf 8255266891) (lf 8707745989688981749780) (lf 8255266891) (lf 8255266891)) (lf 3522847))) (node (node (node (lf 1253513) (lf 3473761) (lf 1253513) (lf 1253513)) (node (lf 58827831894059) (lf 94568469331996) (lf 58827831894059) (lf 58827831894059)) (node (lf 1613965) (lf 1004403883382341674) (lf 1613965) (lf 1613965)) (node (lf 8121147447) (lf 120959835799626) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 878304192119652376) (lf 5570453523) (lf 5570453523)) (node (lf 4094107699) (lf 9298122878036193493036) (lf 4094107699) (lf 4094107699)) (node (lf 51133398212635) (lf 1004410481660166204) (lf 51133398212635) (lf 51133398212635)) (lf 70926889558125)) (node (node (lf 119309428007061) (lf 13087014990) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916399583387) (lf 12885688384) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852564549) (lf 8117396129536604045320) (lf 7852564549) (lf 7852564549)) (lf 17249018049)) (node (node (lf 221207) (lf 12885426192) (lf 221207) (lf 221207)) (node (lf 1153027620231151776) (lf 1004403881100640264) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 68727060930661) (lf 7305793449980110340134) (lf 68727060930661) (lf 68727060930661)) (lf 3457327))))))
set_option maxRecDepth 524288 in
private def p34742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcca19bc3e5066d19de06d8676966f0f8c59b4431881e10c225ac4130969134629d84d089a714ec26943fb87c20fea1fec3e107f90fe61f083f88a1f14e4287450b8a72142a284c5390a11143629c850ca05f103c817502b86ba40aa812c4ed20494036209900c9f7b08e47de4f518a763d427adc3e51eb540f60b4903b90fa1f1e46287c6a073076410f503780663da281ac5670cdd40ce408886591062192407c8c5101d40c60d181f0917b20e445e46d584720ffa2d8c23b07fd16a62d885a90d99014e02986d485a71d8c169821ea05f017c2d98430a05b037406d8024a0570f943458143066d40a629887790a85409e6e38e5703863682259c413096540960a29016a04706540e75021845222140e787d5905e1f522a3c5310a8d407e1f281430665407643e88c3918a230a80dc7470e9e1caa259c657096540660d080bd03e1405e29d8691085a135a259c10f0965405620885f50ae10e261f18388a027081410781828fe720843f95011841a086c0c1500f8a7613ca806c5390a7612ba805c5b10b5a1d8a804c287070d401e11b8182a00b104c08384b2a0071bb41c450018bb609041528f6c9fff1df41fe4ffd882612ca7fdc599009616fc7fcc06d1e83226c3d0c8770f411fe67a087f89fef033c165431f8b3e18fc18f855b04ae1e5c448438b87c60e2a7fac3e30dda0e2a7f9c1a303ed3fc62fa80a305393fbe3b386630e190b6e1f382da9fdb0f8411c83f89fd7163c1254fd99fb23f7a7f4cd8f1b2a0a946d24fe78af216fa7f2c2d71fc7189431185709fc312ec2734fdf8482021c141441f854e107a7eec43108a910762bc841c9fb7099419b82629fb321243d24fd79b72359c0ae8e429fab00f40914fd38e9e1d143694fd18ed21c327e7c14509a93f361f186490c9a0e32799c4090bc23ccc7e3441b8062106a7e5c205041e06127e4c3e30c9219341c34fc7848202441414fc5857a1fba20fc57d0bb61014120808700620a0c3f5841e907321dc41c4fc3840a083c0c54fc18b1e19ba3dfc8770f7d1fbe01d824a8fcb1c9c33847c190761ec641087c08d031df4398413984661dd4298861d07be033c1b4887910fe237c45a87d70ff223743d888b31f7e0b2c07380e90c6218cc13c859b0092021c01485db0aea0a0c3f887ef10ee22fc3c8888b0fca003c2ad825702721a041018743031e1b5c1c54fbf8c3a0f7c06782c89f7b0f247ddc77d07fd0fc63b583d9046a0eb41f84fb98c3a18043184fb78eda0fba7dac5310eea15127d9c405083715f420d4fb19f1e1dec3b14faf881e14ec2184fad81220a020c6cdbd02ba39920c4c189040e06327d5c10f096d0c8e1ee83229f5300b420d80691f4f1e6c4194f7f87b23dfa7d2c02d08353e8e207805908613e860128f1b05e20cda7cfc8231f3b237c3fc4f9b8a6215140e68f9990f63e5e46987ce9f2b08ec7c9c14503153e467a088529f1f1ba437385709f1b17b4313440187c21dfc1ab84009f170f842004f898dd614a43984f878a520f2c3994f858a6208d47bf85451f0720ac440c88311013e061e3872c9eff08d41f94f7d80721fa40124f7b828608ec1aa818a9ef31b940ce83749eef14e41f186f70ec53dd632b810f05f107ee32385710d0e19ca0fcc1f9040a07ea7b6c55b1eda18227b9c5a1009a10aa3cdc8cd0f353dc60a8806c8dab017c22a46d18daa1d1c3684f6f8e0618227b6c8a11196221a7b5c5d90c093da6202841e9ecf08ec0c34f65846e061a7b1c0c903ae078410f4f6186fe087a7afc41b0c123d7641a88a5917e22927abc1dd01911fae7ab87ea9eb71a540a783369eb30de417d4847908e3d5e4658830882f101420b4f5582ea05b410f4f538afe00cc20f4f518d2a053c26a4f4f8452080c2a187d711be21e23dec8ad0f793d3642388cb0f493d2e35986bd0ec53d263e58883118d3d1e104820705b61d5c19c412d8dd6142a093c12d002a049a305c0970191181e305854b0c0d3d162ec86089e7b15c431386490ec51fa60818101043d1f862df87359e7a1f8216cc3e705b11cce39987450e691e5e3cb87e89e5b3cb43f54f438e8618cc46e8f4191be22ba41ec8cb108d1e163c2883c9e7f20f479ec8cb1125212646587ea907f20fc4244f358bb63cd270dc145043d21862ed85d91c351e3e3c78860912b166421447898f12225279dc5bf0aa2199a41fc789107d3ce62198d989e6f1a8c6d34f3591421822799c45d1e631e4c3f84f2f908e3cb646588a08fc723343f1484f9b2a0afc6d242d587ce0b523c9c793109d3cae3f188cd0fd93ca646587e09e4f22fc3f74f258b3616fa791c10702553c8643f8f1f916a1ec278ec149029a009278dc14b028e009209fc141027e00921ffc3e107fd3c6637581a50a153c5e06780e8966f0eec11c83fe919f205446f88ce94bf0f641f84a51820a0be233bc74d0e920a2416c46718cee15843384a4994a2297c1a783431491297e5288b370682297a528c34d067e0d2c5284f159e2a0e941c88ad89e2b2b8c1cc8b509e27283c50584dd140d3c460828f0f8c9a0be2786c207041e07da785c2371e13050c0c54f078aee1a943334f05841208440fb4f038e9a1d140d183889e031d343a58eff80ae016c10f4efd8e961d140d7850a9df70d640a181889df300e40954419880a106277bc2a9054a363a77ac23507dd) (ReplayFast.packedGroup 6 0x14401251158f8e209c1f951138b0619ca888c23520ed443e2af856b0ce5236e14d82970bea236a87ec28d21f9443601b910b8b16092a884c86310f9441e0d18279071544163e9882aa207034407351018c36432e0688fb6a193432c14383ff040a0824864509b8ea2426a87fc20907fd43f617680249feb0a1c7fa50fb833e068401247db9e3e1f6a87cc8af0c6143de0d18ff4a1eb163433950e38c3a033c42d88530f6a200c45790e2a1e71874067887910fe3e7478f88b321c73efc87180e6a1e31d1c3a7873091571eb445550ef8d1a1d8a876c621092919463288762a1d7188416450e9a1ca1cca873c2391fe5439601e8feaa1c70a9c31850e1807a092a86fc74905b5437641590db9102151a86cc7930fb9435e01880b8a1ab031c16150d38c3a21e443f8f9d11663efc31882790bf20b0a868c6470ce5433e1d7876d14bd433628c876b0a8916c63be85b0a1970a1c3a287490716084484d50c9a136431e3a8838aa18b3dd41c44e1b8a76386a861c121023e0092860c82111211e9e05c85bf0f121e9a831d0630c6140ee2fc848c82d7151c81d816aa09f1dd4827903ea17f1e2445150bb816242ea84cc777213142f616a82db0c460a7285dc0cf04f6039c7df90b99f3a1eba85bc217030542d614585f6a1673c6c19c50b181b2125a857c519215142b637b850ea15708ec1af8f8aa15308a4058903f20f621fc1008f1f01cd429e0a18336a0e7186c83950a5802a0be2851c56105f1428652f907f01cd427e37881a705e60e3284ec61d2131426e14382d8a133420c84bd0690c6142563e3816891b706bc28647d58faa236a849c19d0dca0dda848c209042e0612847c1430671423614d838ca117413c2a25089a0fe297a843c1a50a1941ee114907aa0c31b74470861d04f622bc7ce881520c20b2239dc1af0dee143231ac27905b118be31a873b0c5d42161148544a107089c840c77714bd41fe3d9882a855f297c15787f7105141f63bc8a5ea0f740fc7cc81d0a0f3220440050778ef2297c83acf830a8941ce0688494a0e3418c319506f916618ca836c8bd082d41ae375850ca0d320b445c5067809a41963c188308f8b3e5c3e25063a0ba151a3e5c7cb105541861008376a0bf151482ec881116d416e42987aea0b3188416550579f5a18ca3e8c0eb1e3e1f4282ac78f106d414e10b818aa0a3150c827c70f209b22ec43d504ba07e412679080e8a08f20e43ee50459c92380c71d841f1b25410e4468878a0831e5443c500984723e2a028c04f00a2087a7fbc7910fb93f9611d8f8a9f73080c4484fb781ce18c47d6c7b511713ea606880e89f4b1dac28c85429f4335546bc82a71ac13e6e6d18e9d054e38427c2c8b30c613dbe087865705f53d8e6bc857d1ad53d7e008801b02553d3e386857b0e1d04e61f1813885a70f9c1694f4780723d8a79dc4111fb93cce1f28fa09e2f14c47a74ef5880a3d7a474c5771e750c7e11f831e91cf0f9c7f248e584523e6a471c4051f5123863b48fb891bf15ec7b748d387b23e1220ec02d083923460488f32919b0f7c7fb48cb87ce4022462c3d91f6d22fe2028fa4916b17847d6489584163d1a441c40711290fce1ec83f285930f7c164428384820a0a142c24105090a06120828090ef08c478b45458a621512215c40708550c961ee832484af08fc12b4255847e0952129c23f04a50b2e1ef82ca88bb102422e432187ba0c821b9c3db06e521661ec8ef487df0f641f743ed87b20fb21f5c3d907d520be01984188947102c2514429880e10a224fc40b093d128620584a0892b14dc24a47d9905e1f62416c82f1059207e417881e902720bc4094803905e200a3dac82f0f69080e44182028fa7220c3e94821910621623d9c8830f651f2e44187ca801f208400747ad90421eb23d1c8210f451e4643b87908f5721dc3d548b3916a22ca42bc8b510ad1ffe45a87fe8fef22d43fb4809918a2022431c8c510c522ee46988d0902f234c40b480791a6201a3fac8d30fe9223646f888c8f2b237c3ca485391be214a40ac8df1029202e46f880a915b22b445d4873915a21ca436c8ad10d921c645f8870909722fc42547a9917e1ea2435c8cd10d5221e46588868f07232c3c1485d919621723a1c8e50e8523764748742913f23843a1489191ce1d0a447c8e30e85223646e87428bc7227c2f1455b911a156a445c88b0ab52226444855a910f221c2ad47df9122156a3eec88f0ab5080e3ee82028fb71f6c10147d98fbe080a3ebc7d904051e563eb8202801f1e5400747918f22003a3c6c78d001d1e2e3c5800e8f0f1e1c00747838f06003a3e7c2290a62151443d88d30f9e06540e788d10dba1c3443c88df102a0c241ba437187b60dc21bac3db06e90dde1ed8376898b14d426244c78a6a131a249c5370925125e29b849688bf102422f44a5881612922a1c5310a8514fe298853e8a8314c42a05029846a40a2096c53902593ffe1f08ffe9f9f14ec7e7500387c6400a81fc2331f693dfe3bc8f7e9f8f17847e34fab8cae3eaa7a9c4051ea53de61ed8f789ee7101c7b94f198a523c6216bc3e705ad141e29c850688cf1044233433587ca0cd219cc3e506710cee1f2833a895f104c257438d87c60e321c3c3e3070d0e161f18384896f104c25b44b1882612c226cc53b09b1135e29d84d689ab14ec26a433387ca)) (q (ReplayFast.packedGroup 6 0x2fc41878c151f8a0c346254bf1a47e310c1f183e505ea0bdc2b0856b07ce007c14f86371aa234745f88c271f8a0c4467e4bf197e23f146004bf1880a313c11f8c21183209c413985db17e2492c61a4c01880a313c11f831119c6320413882730bb63004684924b883a49262cd90469aa3331c9018c1c9a3b35442bf857b1a3a309a6a8c3e307ca334c2be92051872480c6a852479ed23d74302524590723d4a921c0491a4149061f183e52409334e16e8cd2a47f0f8c1f29154a47b012403648df8bb6237a90ac0890bc2485290cc089242b13dc22f4cf58172145c7a24c618d5616fa627cc6104ce33d46278bf90052307268ec4851a39313e627847f194933d6627921519ea33046638c6104ca099c91f889b0f4248646528bf91932012c0368165247948666309219195148fe63082652432329465485990aea16fc64c86ab247b110465a523b8b3216f267acc4f08fa329241fc83f08b9313e630826717f248f46308415242a313c45f9219195233d491d523da42a330291dcc6104ca326290ac26918c1476e3258ffc9a9b192c2b84d21805a3da47d3806a9a3700b441d88330f461e2403683491fcd33d62cc802d07ca0f8441d88330f461e2491a8fe702a21a645244ce78d4a479a66fc3e307ca0f9c14c9215052d313e1328c4f1a3615f46a6857f1a9e0f8c1f08cf51a42337c17f8d09057e476a627c5730aea15e42bb8d1d04ca339c91d824b19a600f41808c4ea4770afc67e82ff19a548e640787d6a46f03fc3c14f499e9205a23fcd1d90ff2233291ac04b00d948ce2b5866ea3db05448f65231a24e4802917c011003604a2916c04b02b601b2690c3e307ca0f9c17b82f50ace006c1314cd387c60f94690920519a548ae04380b4910700b42cc804b080e090c2ec8f69106220ec4198785110e1e8c44152298bea028c14f48838f12220c21586450c8618fc03685bd0b7e186c8d5876f244f21944485225a25e16fa911c5db110d48862f0845ca1b7436c408521f8946210e3c78842a43b15dc3518ffaa43714dc06c8202a4330f941f392178b66017c13152158aca0064131521382ca01b2908c0910bc2117a907c089017119b6325866ca41b043c32b82fca41722943045209900623728f7c3e307ce47ba903c07f1491481632682f6a407162c16087eea403021c05c51ff82fa1b4a8fec6f90ce947ee1f283e102fe1b1c1b351f98e4a19c28fbc64b222547d641c8f68a3e707ac77c51f18e4619c28f7c097052d47b634c8366a3d716648f4c04b0855479e2cc8fe68993132480251e580fe062a8f1c64501fe128a8f0c1070251477e22486d2a3bb06c41e851db8e4a0f3a8ecc61d0c6146ae27091aa918b0ea446251d787b61b7444651d5872e04f434182df067e0c8c462880b1045474e3bb90a1846242828e8c4ab09b1194632a8650a39f1b743875131804a40b489851cd85b20b6c145825d0ae1472e06c90eca39305140c25161846603448b08546a38f08ec1fc51c5809200b40368fa70831470e11791c182d21f1c43e8546a37f06bc37b850aa29f1dac8a7507fa0fe0fca8dec19523771b741ba51b98d260cea8dbc76b0a2615128dac3c507fd3c063a48f0105b5440e1199102a3671a0c09e8324a3630d848d351af85b642f43a48b36a35b14640e851ab826e19f426251a9901e2062388d04d0e21469e3bf8f8a9efb025c7be51a58a2e2efa8d1c349026a19fc19251a189c22eaa540ca81160614545434a818a261464540519f8c021c428cec14f09b105ae117816a945f144c517519b8db6422a8ccc67d0d5d2b3e09a8137159d465e0fb8ff303420a728cac22d07521db41a583eea3270f8c0d1821ea323068c1c5518f834a1184286518d80fa092a45ec57f1ed222f43335147827a451a8c5c0972315447e88f8f68a31717ac14d50f7878643da83ec23520f946262958730a30f068c8015185867e27d28c1c64d0ce546061188fbf0eee3e7441183f2a2ff42540d788db071543e644690f8a2fb0344112917ba19a45e679080e69feb068c7fa51779b8e07a46d051018eea08cc8805175827a1a0c1018811064545ce3c784a49dfb1d1477e47db8fb6039a3e8c7d10395410629884df026e41042a35167a2ce06a417a51718092095a8b3cf7522ce0bda8b7c5611f8945b62f9829ca2d7046411181cea2d31b6c3874817902e073a8b3c6550a15459615881f6a2c7051c1995161892a457e42b887ea2bb031c8adc3bf1fe5456616f8f78a2af0b7c1ba5155820a0bd28a9c14f09ad45460a284d6a29f150c826870ca1171dac845514da05a0b6a8a5c413082214228a4c27b1f7e1fec1bb51478d060c8a8a2c3031ef1425623181ad0a191f163e281ca90ab04dc84a8854a2871f6442d5141827a1a0c7dc4b698dba1b6c5b4513f86a63e2c3a38749225944f63ea81d0902f1f4c40e47fb902e1fea89dc809063144e60bf8126a09f18043b5903f209e21fc39f8f84a26f15e47b451358092166c7fb5133807203223e7c5190f9d44c614482d8a25f1e2444450c584b20b5c16a87572189436624b84950b32436422f512d84b20b6c862c21706713bf60d790c51df944ae0cc8374a1930ee48645129816a449e3d6883aa24b20ec7b45123850601243c887f0a243212c3c5511f8b7e44763c48832a23709342db8276a2331d543985117806a) (ReplayFast.packedGroup 6 0x262e3e485f91f0912f625e8031005234642228c0e897b352c9428d3d0c76330c27c85771a6a022420480a70e9614ec3ac8539131612346a485d908821b2c6a186a3175e2edc4cd849b09761f7c25e800e9317262c23e8d1893172e649428d3d0c7613e42bb8d3508123da441888870bc2262a5ccc2411317322c320c58b056a438227cc53b0b36166463a902f1a5512f666c8d2a893b029c6618c45097a13e43208d19091a00c42bc80891ed220c441e849d08be17844c5449d97ca16246618579250234f4204853b19ea26245cc8459207603fc24e8cdd110e19342c986750c1a15c281dc85d250234f43a587590f06128c66c86451a563374025804d1e22460c6078c75089e0c9c3694cf589361e0c66c8d2b0976012c6a1844f181d336629d902f18ea10f40248c0e97cb09044c5d2e91915215e01880b90f5a4492320c0a7091a13e404492810c8213dc68a857900623da441d87ad25d602e40d881c90a2e340c39292c2908317ac30b4641814e123427c80892502190468a857900623da4418883d08be17849748c888c83029c246820d042a14e4320927d03ee33fc0e48aa88c8314e45cd8bb3014e12342c485f909f2022432d820d042a14bc2bc80311ed220c441d8837107a21743d6887324324bbc2ab85df094a03e407e86411552148405981f70df21dac0688233071e1c2c33a88d90c9a2f941014641814e123497592f089f34a046988d130af200c47b4883110ba190469b858909f2347466c864d108219d227ccd35250234c469b80310af23da4418840b0a7613ec27c885717562e744c78499093603544c58d33087234942cc8427110e1e0c30f80870bc7125441085e293172e7429d8bab17d214bc25f84bb1a4a124c21e885b1416302407187d890af34d4053820d042a144c28a8841156249f40fb48418c2a4392320c0a7207512f69408cc30ea61d2c29d853908fa11042228433097a34c46998d3525d6349425d8bab17522bcc2898515252a4a4455344bda50232f425e8d3f1a76302c69385750052012c2cc86411082215c21546419096190242bc79d112e01b427085be8c831ea467a44bd811214ec297853909ee2ecc5cd898b175228245da823301a2186c3ba92f317ce34b469484970bb212fc25e885b10ae48643ec8743109a03f43209172a5e7102429784bb09822fb46a285470aea176443c8853111a190486c52f18a722ecc57a85190c2a2ee2977c4f71a3933d64528cf4a5db041417d4cf58112176422f8cf525d70a848724cf5811233d2974c2b521c94b9e2c7918c9eb319347ac52e5854e449e90091271f654b8e461888ea5c31c242ed857d0c11468627191a0a5bf01342d084288f1b1e3c3c6500d8a7614e4258900d0036159c7d752dda03a1ac296dc10525b300f409452d783da049a96ac1b1024d4b4e43187d6a5a304dc11784df0ed640f42a152cf857a4aaa02ac0551f5d4b362be8416a59722a441c8fb2a5931c0c5dc52c7814e083410a8539022607140f984f715514b1615f824a91bf0a9c46f52c38a722ac45dc8515177d4b0606387eea57f15f477a51ff843a4aec3ae82d90b1e00f43b0821b0e961d6429c812b003e006c08284670aca15ac7ed867306ca47fc13b52bd915220e420d52bb8a724ae605185f508cd4ade08292b58c9a0bea959c7270a594ac603f818489871be429640d789861304248848f1f71035606a80d70f054abe4568666a55b083410a927d240607ca955c58f0fdd4a8629c92a0a55314ec29c90caa54f0cec1b352a5807e04a2951c105025129ce1ff8366945328a49518a710a3229ca951c5150a2e29da950ca6514ce1454512529f8c9a19d294ecf8b149143ae06c90eaa53713c43385299a512151294bcb7b22222eaa94ac53b17611f063e0811c90d721ac41952938f521e72948c3cb0e614a3e3bb861b04624a3683783f2a5171dd481f9289a0ba18ca837d06f105130ae41d87a3185648d2943c107096d4a1629d853924fd4a0e0828fd4a503192c806527f820e12c2865c4131f5530ae419878910761e8c41887850b32495402585bd00d6186c11590ca982f30ac8178c16a4fb0afc93dc58b21c149e655892778a262aa293ac6f7035e0e2a923c57d248d49ce1c883091ef128be11d83631f1528ae80e86ae945328a45178a2aa4e30d6419c526f882e49b688e85bca4d7013412a52698aae1292933c6410c8a0dd2932c4a3001210aa931c6eb0a0d498604480b4a4bf102c07e925d810a1e0a92dc18102e6087a92cc1a50a1d495e2cd804904a9494e0449252a4ab16640258428a4a7176422e52518bb60a9c7ef524f8dda1cb2926c59b22e11e5e3cb87dea49716642df52458bb23fda8cec695233948f614681ab0709353e1f183e103da353a8fac7790a89354636387e49a3b03fc68e4d4f8e4e0f4268ec6450949343690d88909a13162433a4cfd81020a7a67cc15d00d9338e3d0923c99a7176c3044c8f8d8e19ca640c6c70ce1316e41688c898973f9c44d8839082d30e63b983f2986b157c9194c2789ee1292610cfa700d930663cb883a982b47d43f34c11906e3da2600d245115218225f8cd1d189e08fc1f183e507ce48fc9208d5105ea0bdc00f86370ad6158414f8bf119a6316c61c8c8f080a3f142ed8d0d061633e413882731822492c6a74bf1a47e0f941f182f70ac2))) (q (q (ReplayFast.packedGroup 6 0x176c120857518e6101446f84f91a7a18ec63bd047083531ce2ed82a7048215d468a8c6b18ee346262cc469198615d495d8699250a31cc62c8c851a2a31ac68c8d2304820a9c2ed8c7788161c0c31d8f6c98b34aec22b8c5918f931ce629867098b300c41538c7718e6176c1538087006215d429785391dea31647b487010dfa19ec418883b106a21243d688a524a20a04900922b0c0a0f6c28b8519019e18a45d290c121d931ce6398d4a98ef0a9c018928511be34f431d8c5891bf101495e88de98e7176c34c85751dea316437c86371f8131662ed82410aea10147b48831106a221c45285b90c092e660068cc30436083429c8c59007a2e642b985790aee347c6a9847118a619d4338856b08ce007c094836500fe13c40c54c53a1ca1d4c3a58731079647fc0934b99801a2e640188c529733330c0068b991ed2314e2348d1e973311a4419878910761eb462c803d17d24aec64685391a3e16fc34c8b991aa6163c8728673054215ac900846703622fae00f812a97331a645cc86a51a8a09ac67b4be98a76166c2cc888297ab20ec3d6922a96072f5428a8bda8bc72c1c28a8b02801b00342f1847b0062329a5ccc53b0d463f9c8f3859b110529c6150927a8bc700342f184811991178e622800d1986178c2ba8cad199e4394150847b14e22e622f1c00d0bc632b4661857514e211ec661857517333da46534a718bb202244c5c539107620d43d6898a8bc7196c622800d0eba087415082a9054e32b46508c7d007a07b4095824b003e157c2c8829b05b6099413382590bc5262e45280b90c1206c426148839a5a40bc63b464183da14e495945e38e961d6436685d90112330c2ba800d188a4a14288821b0a7608342978127025605440c581050872178c320925308be140c28084bd110619f44c58aad13a22aac54686290c5640fc1ee9042931714bc0588a0d13da282c1a1862b07ba08a406b8cea91072a9c0588a068c83214441e87a310623da468892351809178e2ba852f17d634546938c0b1106336a25ecaaf0162283a24ec5eb0539126e11a877907e63e0c814400d801a3112215c53b0b36166461e902f18a503e607c8bb681fb29c407ccbbd0a2a2aba006c49d097a003407c84410e961d6436587530e9614e45db8bbd0a262f1423e872a81f312f424e800d01f24a14220853b0a7203f467a8d4681fb330c3a9874b0a721a8c69d84f708fa1cac9648d4481f3330c69c80fd01f21a943518ced1a6609ae0bf900e81fb1d2c3ac84410d9503e607c84411a6503e69428d310a7610cc69284bb175d003625e849d014e330c1359285001a10142bc803101f203f46988d390c763da441881c1110e090464386410919070629d859b0b3231bc8178d2481fb00c46618579080a4a1429d852f01122e645f58d410bc6107407e8831107620cc3c28f29107a1e8c3d6878908be11740e084fd0856349c8178c710b3601249268255238a16fc2de867f0c3a04d4350898a88571664025848f093610aa5ccc0312432211c7b445e3a50a2e6207cc0f90bc52e662278c0a8bc74a14658449b8b7e01b434d86a1244e46aa07ec579008a31ca07cc557097a1274135800d0062330c2bc852f1ed220c441d878510ba1eb45cc8be91a72344c604849b094a002c00480f901fa178c30f81c10dc231ce0708d208dc3450c24a41c18062070407180b28bc74954694449b97d200c42bc8f6910661e244188f290f0a153c29d852f0dc213ec24d92551a4a40bc6378049249a09548e285bf1a4216f433f861d026a1a8407080e31f71126e37080310af23da4418885d0f0a20ec2ac840519ba126c63980d5010e178a66eccdd1a5310e46924c738a76126c639800f1a4a01248178c6e8bc7029c2f14d13889e09aa2f1c61f091a17e42f14cdd8aae153c9324c738936109c3c14b99893a17642f08b991aa619046484b99893a12f4135800d0062330c2bc8f691062217441987890a9e16fc2f085d919861a945cc817f19ee190463f4b998aae13dc25280ed014e083410a8fd503ee49f4246400da50a330c6898d231a2a15dc31d8c6b173213dc2049219109a1e4c3c787dd001a1292635c53b0b3616645f7cc6b205e34425ccc5d90bc2347c3208c848f1b102497780ff0f1909ae25e849d19861d2c3ac86cb04d6344c6918d170d4629c427b92851a2929c629c8bb6931713fc27e8fb88bbb40bc22a426b8eb212743a586cb097a330c2bc80311ed220c441d88331e521e8c3c485dd14e21a9435186a119e609ac2cd8271181a01249268255181a00c46618579014e16f40368d21026a08ac0b4848d0c3a262a135c53b18e640bc1354a71806215e47b488330f1233747f345df8a7631cc8178d288bbb330c2ee859b0b3233622eeccc31a8e00c42bc8f69106220f469c8b9910661e2441d87a30f0a101429d85391fce1aa434e86ab19f634d45f285670bba104c7d5842519c2090c44385df18f209ae13584548bbf109429c8f7325be1374270845914e205ec22a45dd97de3ca4661852f19b234bc11f88870bc217742ef88dd10063ebc21e8043182616f40358fbf04a934d66a3853b0a7233d66a084f7176613745d44cdd806215e429c85510b36166466c8f69176e2ef441b8513255d336629d8c79205e34ba5f2c53b0a724a1a5ccc53b0a72155c31b9219250e350225ec49d0979) (ReplayFast.packedGroup 6 0x30a40e2826b1a3112de93c8aaa8933318c13280d50af216dc2f180331ed220ec3d18c9b245a113c5fd448b83d6049a239c58f0ce511c6150824a88b313dc934921884d709ac2ba84811a3d10762c78c8e84d730140158113202233a4807815b0d323fea0e0c2431fed035606a85790a0a15dc66c857510ce16dc2f1848b0866121c60b84731a56349494092c718e1035606a85b704d6070422085e302262fdc10d820d042a177c0c2815d08f611fc0f992a11a55070606a85b704d6141422a840504d62fdc20e88330f12015429d81c108b213ca0e0c26b01aa31b42db85e30226099480840d58b6e178c0e08cd90b1e4034638840b04d62fdc01580550866141420e8831107620cc3d887a30f120354238900f02a219cc2b38c0688e3015422cc6991fcd035620584b717ee00ac0898be1043614ec106852f0a72177c0c2815d14c6299c5308a651206047424c84bf01aa221c0cb822908b2187c37041c1a01a31c420781c10b6e178c25b826b17ee00ac5f0852f081611c434c86a30d36177c8078151086a1414683841c88e3103c0e0865b0a7640bc1358bf700aa1d2c3ac85b708e21b2c2df889b1072107421a850488e301542df8ba1177a14e45db899b04d62fdc02a8893113622644438839115a116420e866718de1414289847118e9219e29d88828aab11fc22a455387861cba282c53b17dd140e082812a896f03d407984b718e2195c2a9426b887a09aa25bc53b0a7203b407a84b718e113e608985e2885707a489941c18a7614e431d863d18e23eac2a940558b26166c2cc81c117ee01542cd859903822fdc135c26718d907060e084db00c616642cd821b0e9608343ac85b704d6336c0c586d302ca1aac535426b8b36099463141c18b6e178c2cc859b04d633642ef844118d600b45f085970a92154429783091ed220c441d885d0f621e8c2a992a918e2070407a8cf48383166c2cc826b19b20c242a992a918e2177c2208c6b005a15247b4883110ba154408a84a502b216642cd85df088231ac1358cd9022a10ac5f081530a5e165c2a8802d0a923da4418885d0612154c9548c710946131c43387d910c620cc3c4859509f6140c28284f90382223c23b86a117d218ac2e145538a76335a215c02d0a923da441885530aaa01143c180cd1a4109ae2cc859b0bbe2f9c135842b0d8e1104635802d17c2165c2a485510a7614bc94084f318e2054407a8f691a0f20c441d885d0f621e8c67ac4a3094a04740cb807100da0894023804525a6131a5f3c5b70bc616642cd8cdb00c6044c808815b0b32166c5f38cd90bbe1104635802d17c215242a985550a724a048078c710d3203d47b48a6714c22994418883b106603543d887a30f12047403685c3032e145402387751e2d2f9e2db830f0bc52f8629d8be7205e2f82676c79b0f71337641a88a50c05335e66b902f18c931c629d8c71205e349a603cfaf008601b25fbc53b180e40bc5fb4cdb8a7633ac8178c66982f14ec60b4c8d9e521e62643c0390251262e04b829a84d71b1c13548458f4621122f1c5e30906262a61bc645186716647b6498b801a307a3b0c2410aea488a2f1c00d0ea61d2c4c585e30e561cc42c78fc5183d178e622898b001a178c3b08c1f1866332465e8709194130ce3ae8753043a1d2c10a82bd03d23f1413282db07aa0f4c2af856121560d4c7ea8a51003e42323b0cc1f0eb21d2c61b8c330da61d840be8c5d818e049a61bc03d0e9608347f58c870e96083462e4c338e96083415e8f8b186619c461b4c8787fa30cc61bcd53186e352a3b0c76104ed30de3848d0e8ec330dc338874b21ca163c3ac86d30cea159c32684f1007a1d843ae821d0436083410a8759024e04a400d8fdb05b20acc8b24c37986e1d2c1068c3b1aa6352c3848d0f057a31760f48f8b07a930de3a5820d1f1630ce61987030e0e30dc62e8d0a986730cc6a487051a0e317615e81e907a9315e08290a321c12f9617c838c8bc731144c5800d19862f942f14c53869630fe0b487cb07dd2f961508c1f199232f415e82b30aea328463e8be508de32b25f2c5db1e8a02444508849107a3f1c22f836b09ee32549548cb08bc71d2c01e8cc30eb23fac2f186cd199e326c3528bc48bc700f47f5826521c215cc2af85610b222f9465e8ccf187e178c6648ca718c632c42028417047e166c31d88311066221c3c485fd0b7930fe10e875d05b6307c6648ca718c632c40f480bf080a166c31d8ca10536400463e4b999a6e13dc69f4b0396062b022f1c5390bc62a1a4c5c00d2406307a006c00d08da00346618b9918a6262c629800d257630fc5cc8c57190e317446f846918a1322e3818bc493174aec61f857508e23144018898a990f2e64629858f001a4aec61f85db054e330c215857508d231440188c871dea18dc8fe4c898a2e321628c8bb28b7717ec2dd4c53973200342358c5293173da42ed82a7010e00c44c54c59a23a3f9a629c469198615d495d8c5918a6322c6428405250a322420d8837106622b43c48c8d0c7631ca646ccc3191a3f9a639c7030ccd314e2348ca7198611a49428c73191a15d4643863718a63504322841f19c20da49764c538b1e314c33a4c8da576330c3b0875d043a086c3ac85390b26166c2cc8cd90b1e314c33a856b0c9a119c00c8faf18da0b647ed4c87880a176c1208c7698e7)) (q (ReplayFast.packedGroup 6 0x205e78c83a3032a205a9acc01504954d4e0a7935323394d5e1a58c3ea6ab0ed453e4c3f845a30fa9a9c65706754d4612d8060987f04641d38c3ea69f00e4092534186ca1d243ab85d126814d361a08acaa697104c20784d0a693104c32b8570a27f0d4c89f934784b22252984d309147124f649e857081770d1c05d531fa63e28e29a2cf1d09ad4d0e3258672a68313c4369533f834a07ca697c1051a5d4cf606f821ea66f198c3b89336a67708a44e753398a4a143299bc53f266b21f443d88c311761abc39e8feea6670f0c396531789ae4c5c268533181360a6a3eac6db032e1c343ea81cea65f198c592532d8dba0dca8e6c35123994cae4078322a6530694293850ca64f14a48434f499e921aba8e0c119151140f63b885468a8340f42a048e582320d3c271877111ca4702992c14f06751c463b886630e214c8e4438798898b04f426247118a32351c1da8710a6430464556531f823229fa810d0210a894c761ab86cca6372aac95e8a8c8f8b06543e2531982322aba98bc14909694c5609a816a91cb07fc4725313841e0cea988c1351a493ff6286850703523ff2987c3a521b941d63bc907510b1436e3b890da8f8b04643e250db845e436a8d1c7750a8d1f1611187c502d10c964078324a1b7468c27190daa61b48b410f530b89be2eb2984c4e315f54c1e16282629db31c243828ed8a60b1bec4465303874e46f2980c14f06714bfe7de8670a5fb0b7c4ec52c98ea21d24963c3c30e6149ae2d0926aa27b042c96341fd832e44f48b441d5a59214320e9c1d303fa075297dc1ff039d4be64078d24a5ef1dac3e749eb868627aa97acbc117020d1c59f49f583de0f524dfc9f5069e0d0c4df49f593ea0d044e352f3a5e60d3c1a18a4ea5e72d341a08a78972729741a78b929eaf02547ab52f197de0eec30552ef845e4302974c5250e554b8e0d7838c901b3e9c0384807900e20328fec0db23f91cd62cd92570e6a16f296fcb8121ba2eea96ecbc114d2138c5dd4a2b8cc628ac2a352d38cc62f0a916c211245a0b52964c1af034a0f4a963c37b05f54af611784e30cfe04d43b8854710fa4ace3e3880f118634940b483090d5d4abe16f8d24a52b196c18a52918ece198c35752878cfe04d47dc52798ee208bc2718546a27744ec413521ba4362b4c19f8aeaa4e30d3c1a68a34a4db1e843f85269805a4afa86ec23521b94996413880f236548b61bf809f2179489e1bf829ca39b08b48e652238bb64afa90dc343069a2b2a8ffc02d009230866108f68a3fb025c16a51d1877a0bea8e6c4e321b946f68148f8310b143763bc90dd10b146d601891ad8b36447a8d5cafd0cc62bea8d2c01f0191467e96e8546a33709647d5518f86c219c205dc67f0d6102de05d8003016d462e80e8546a2ff4b8c3584b95972a198c5c95175859e189a56bcad707520e445704ad795ae0e745765173806245969368f68a2bf34f460c9256a2a7166c2de5143801602e2892c8c10d5d1e36121878ca23f15e488f50ed9fc64732867c53522e9410611790409e6715bc7994d2d8d1a34b2638c23118e131ce2bd8c72a19b144496350c18a26466a3fcc61d0ff142be3b4919ea14708a48d6509d8dee45fa846c777213941861d090608f9f0e743e74cf58b4633d2607c233181d223e28a888ea0ef15e481b504380623da281dc57d1e8940ce1ef921aa01b14548d24f0181ba3c027fac3b7215d34de1199076991f0a9c69b414b8296323a7d7c3ab21053eae0a192709f0b1a348e84f19874646f277ac3c11fe9352e293918e9a93089c8674d478452433220dc405083522d612088b490b31de442c4d458576462a6a1c5391e3134fe1e783d503460e3269ec579117d34e62c88fc49a6f021c2ed82809a6b15fc7b44d31a17a0a5a697c03d03da04aa696c56f1e3a009421784d69a571fa40954d298d2a454a2d2c5a30b4a1d8a693c2392369349633f83229a3f161c13b44978a8a457c24b4d19834a142a688c6ef1a21344e107820703e534460d284a70a4e142a683c5ed08cd33d62f285810ae133663af87570a76053426b8cd780b2087a647c25f067131d6068849298e30fac7cf88cc98df166c12a4c6d8ca20bea635c22d02d130be2629033228d242648485709853089c118822d13751e7e26e879e90bf13dc977852110e2217a613ca990232296260bc2df062d303e0679179207d234e3bc88d2980f18043b4863097ef034430d849697df025c14e4be98e921d443954be78ef61b2a517c77f145d2f8611c83fc9337186c945488f832e219a441c229039d219e11481d08f3f1dc48cc45df910a20b47bf426b84d6177c940879f10ce30c469d847b0b6e00346a192c708d234ca433c5df2502219c441847b1a79220e2db84f901aa177c25d847b0b6e178c135886718c6099c10d853b041a0614607815d14c5219e06a879f0bbe16dc44184bb0a2214ec1068215111e2a9c0f98113001a219c27b84691859223e25d853b10ce14545d548838a221e7c2ef928104d6083410a85b7185e003408981f3088a044c10d820d030a302c0ae92a090cf14ec29c84bb17511e7e23f85de8c3f03d461345df84d6035421285b708aa099c63145058c9a19ba24cc4f10ce509ae22085b70bc6163c24c928118c6035468a80f504ce3014015826519d2056c916879f0f7a04741858cff1f8a) (q (ReplayFast.packedGroup 6 0x51fe324864b1a3151f60d786f707110d8e1b1823b07f951ee0d48024a8f314dc2988b9ca15b06bc85654778a4a141aa3ac6ef0de615c29c0c013270151ce150945ca8e300ec064546f8a6e14cc2988ba48a371c0c28d486990ba21a2a36c1070049405e2068421202d51ae3c291eaa8d32124046828303321e0aa33c6ab0b855076295941ca8cb1df41fd54638036097c17a54618bb2117aa2fc02900d5346e2cd80491062346c7949170a8bb01042c8824aa8b709d42c390e104e60622a2cc4ef00dd44268d19109098d41d628c83af1a6d1f5e11a907481e303c407780f30fad515e1f2868b0ec551563ba853110023e743ff8881115e1d0c81f86fd0c613bfe77f8262a2db1a4426b4381870245b2a29c65105ed194e4cf86631339193e329864f0ec5514632486470ec54f06118877327820fcaa27c225076e02c40e8544d8b1e19d282cc6ed071933ce06c905899e333cc678821ea8971a1c3428570a893186c3185447856a431283fc23120fd51161ae908ea0ff41fc07454438d16466a3e5c7cb27c9172e2e285ca8dcf1bac373874f09d62f9c3359317085a3e3aa20c77526d1172e2e58f8ea87f1dec39547418ede4da443e887f118622cc35687410c6550f61a88f7e8e531ca40f9543b9e2a327a038c66917cd01be34484d6800301c4000806ea87317a423354378b5e1d8aa1ace95060e38baa19cfcb03e550c67228e490e06392aa17c121023e0f9c816821f0342430a9a8c07326a150b6208840d091950ae1ac8f0aa8530e741d48b50a84f08c452f52098a6e0f7c31092090595509630b848ca84741fc07354218286060a919c5892466185a844c64b095d03ae84480eaa83f15742b28616a83b0f2c30a873283fb08941db80b103f9506e2f38616a79f209c411880f102a4f3c1915419818e07e2a0bc1130631505687591cb28272084400509784d6330a1f6c777212e0fb2756c0f501e63ab2a08c1c5039236ea55ccbcf17b6145c55c540f80563da28bac5ef22e92e463b88b90a7631dbc9d8531186924c429a9c69526a542c631090b0a81b00b469a53278dd64c9a980c69526013e160a48f849a971bcc6a551878786461a06bc53701ad1b8629b86e09fbb4f6c7ee53a1a7b64e82a05c7710a85180e30194099eba105a5eac03117aa3da2a03d3e10d4e1aac74f53dda7ba2ef2a02cdcb1c6a500e1848ea0a6174c2c5dd540196fe2a6428a8b7ca7ff3a6c71883091b8d4ff64388834a7f7089c9f8530ba61629a29fccdb506d636da82fc77520be18c29f8d3f127c94fde8ce84f2a2eb16b48ba5071846a41c29fac5ab0c4d15061178540a7e742049f8d06927c548860489220a7df03cc83253ed809a3fda9c8c15d1b8d4a663ba9298859f0b3c9c853eb8bb2382a9f4c13f0315203645f802d1019461602580491bd9195e32b9184a7cf38141538e5a9def0a8c77b8e12a0df1ddc8379082a5f70d2497d537f97064dfc52c4883832e145444153e58eee0fca9f1c7770c614f867218e910d4a3a52831c77520c54f7e11a87790a8e3e0c83e53dd975e137c5355385a0d242028d0d1a1270a299a9edc40f081a11529ecc1070cb14f5e1c88b74a7ab202460b4a2b8ee228aa8c5c6630f3f1dc426e918b0f3d4f4e03f8276a7a3083c10b80a5027d204e1ed867f06860b7c46e8813103e349669293cf83fe0dd29e6cc5b25214f2e7b7919ca793013412b53c787961d443a4852b277530fe2708c3e900f201c9885017a02e15c2551c39b073a2a8a9e2c3a7072227325abc3a9073a2d5a5c8c77317212c6e06880cf16354f0e331876704620d3446293c198b646629dfc11927354ef611a8546a7730f1c9dc53bb8c2a1cc29dcc6150d01467e3b8867d09ba467a8c2c10f0969271e4e38a03069e27024e3c34b069a271a4f5d18513d6280a8c2c34d23094ede1e386809f031d443a48f8093df19f44f753b59f16081c19c53b38c963f029cbc3dd272d4e6e16f881697231d9c5c84a6f87362d5a52ac77707dd289e138826706711f3e26e8a6f14aa1f3c5134b558b5610c254fd39b16aa0e6c54f53b18ee21dcc5c653af8afa490a9d6c5ef053d4eae00f82faa7530064008825f1e3601826e9cebf1ba60c2475153a79fb609da9d2d31914d54e8e3318a6c8297052c7995345a6964d1254bc391074e0ea454b4c3f826e30fa9d0cfdd0b5611529cfc2c307120a7a9cec57d1a41441611383a726da44140e5539b874e0e4454a5399871a0f429cbc195219d4e56683848ca72719347e05377812a024c10f533188fa1152986c75f0eba0b3c168930c9ec31d7c3ae937726623d829c8c5ef05354e3e16f9146a71b027c10f515189da45429c5c4ed1f254e26008824aa70f137409e937aa70b13745315383820e048a9c0c01f02494dfe2718b7ea6fb201418a537b8a2a065c78b5379919e45629bbc5ef053142f600c80dd21794dd608c8a8ca6e7198c50853718076182a959c1350cfe4aca9b7c82110554db611383a707dd4dae2768fcea6d308cc2a35303869a4c0a9b3c5670ad6189a97dc1350cfe3d2297cc76b0232146497d47d7a5f21f5a9b2c6630f3d4d8e1d38ae2a6c308141ff535f88721362984d30915ed4cd63b3822926694d763a8874923114d6e2f28616a66b0ed499a52fb8446150c43e887b0f8e3e5c97d8168a66b146433193350a85) (ReplayFast.packedGroup 6 0x5434a878615133d543e2b190e0aa1b08d41cb9500aa1708d41cb90c08727375c0d189651326542c4bb88ef0ef2029ca8480c7126a0e4c850550b9bae23bca848993034625941ed81a5131a063c4cc87750466029c2998413090a1f6c07395071e3e0dc443f8363236e151c4ce899f09b613748788fcf13115426068897caa0b138c26f9505133a1a244c45507881e104c09a81372581541626d84df26962622a81cf030da954062068411091a17e486052c192aa46744c44dd78046005c96081f91bae07da960c5632581376e90181f89baf08dc0944dd59baa376c27b8dd6a9ff4ad47b7810b025910061ab868b066e081c20054fd846e464aa7dc3551f154cfe11b933e8c9f193c25a5031877e40c256ecadd28aa2b42845c2290a2a40826a6c5190452422a216c40f085a3534a6a45e58bca179c3b1533da6ee4cf2a7cc39d218153de2c492c4a9eb184c3078570a9e71d1c7c554f19fc615c42f582d8a9df1a2ca76c77b0da553ae104874905b153a6292812ca9cf007c09454e582925352a71c6d30ef619d2a70c7570e921b4aa58c6690cd615c2927c3c51fd929763bf94b0949f293c1a0833f14b92d1e5ec8b4717b651545b54b0d86822c3259ac77d249d293e527834b1669537e1588feaa9bb0a6c14b85f30711536e2d78689086149be2bc859b24dd536687286d08b630f1c2d84b939726535e1a5834d14d5535634484d4a99b17aca6654c18ad65302255c40f085a052426a84ab0ae1534e01894d18af2166c8b254cf8566262a52cc37114b1533624e829901360b6aa65cf6f1eb553260a2868909de1352992c2290a2a151215dc5eb05762fba81ec23320793bde1c78ef71fd11a5634a932498b3316469e54c79d42369c1538e14a98b08eca1054c3851e1bd41c654c18516239a8d4c39d05be45648d49146a97f166c63054bd82ca48d2a5dc049242552e62c68674a96f13c4a5154458d165112075c231075602c40755239826a48e498854b586be471a1cac395210507460ca83a303a10d8e3bf8362a7974f2c7ad546d8abe15ac33a53bb8df20f3a9c3c0c703ed1ca61f1820b04260f8415f83cd0e520f3a962c64b0ce9441e1398cf0a1df0f1c1ff43738a7643ba190c2df10fa21e4407881506ea0dcc0ff82790642093416b50398fd204a40958171207144068c383890de219d2869ce031c4a0dac71c50bb8b124b1284ec03528d9240e1ee81350fb1235e10582190309219e06891d286e329a41b88a668d3f1cf41ba4371a13a28e434f8a25138608943ba90bb1206219c7da80a721a629148648a530d3e289497b8a6d0736427451c90bb11ae29ac3bf83fb06e20d5c16f8a4aa1771a7c51283c7077229b497b8a5290cf270c84e8a390d3e289411289031f6a303c43d8a451f2e432452981950736219a481c8d714d61dfc34f8a250a32240c536509d93861a7c51282a1016244045228a671fea303c53690bb213944064e1869f144a44045368ff514cd440653388d714d61dfc34f8a2507c2241c88385110a2a299429c86eb22021cac33586691fc61d8c344944b08c23ff2880c69f144a270c05885f92201441e4e1869f144a0ec485448d7a20e270c53488d714721a7c5128a671fea29b40588a452176303c84eca530a2214541de909d14c9441e88385f9138629a446b8a390d3e28945338ff514da1df4058913f14960ec485485110a2a2994375872b0e620ef4529916705be4aac6c85107938629a446b8a390d3e289453380b12203440453049058ee24e1a481c5110a2a299437593ba91af52d41a98a4b12060e3c1e383b911ae29b2481c90514a6299c34f8127144a270c1128a691206351c7da941114da144424286818dda1a02482d4b506a6292c34f8a250736441c16f8a6d14d20dc634f8a2514ce270c30a83710a22145434086eb14c90dc60ca903f20f621e40538815058609e41b849038542270c4828903219204e452254b5a96629b434c869f144a19c49d183b5220e294c1dc8e5ca9670f1ca3251078d3e289497b8a6691af3494529469f84721a7c8d88a6a913f15742b386748d3f441c51c86991f7a29b4338866307661a7c525945514a60eec72e469f86a6441c51c8fbd14da0ecc33186990ce21d9c11c83f90776299c5298a690a620f6c36e86010e16235c45d88b3227e291430e889f0c5a1a7c725510793863ef453691072192294c89f8a4b28ab0e74692510794ce349c3a28239078a0fe453486991f7a29b452283df0c3a0d4c33886631496397433f839d28aa294c8838fbea71b0a5c04d938ca9630d5c34586d2a95f1874a56c77525125102879c77521e6510285dc225217552ae32b919ca22b08b488a54a98b8e17342b84ef38afa15e42bf8ef2862f0d341d48663062d529e3458336a94b43ec0f854a380fe0622a50c02f038602e2a4fc7e9006a34ac09481db1ea95276116823113895046a088d87038e3652a4dc031083152661209497810e1e0a9f6c23f27d944a689488bea92b12ec8f5537d8c761292692c34305be1b743318d2526f93d9e1af8f669a4b202c40a8d24a7ab4f5440c514f8a3208a48a75493a8823e0c9f25491a30e068c7f981f500724a8aa47c2071f15523634484d0a9170f9c3128762a91300d4095547b8a4a42520d6c1ad28f5521e0a29485846e0612a41c71d0ce152067ad86571ea1))))) (q (q (q (ReplayFast.packedGroup 6 0x8d48314741930626c430d90708adb14042078e731ae6012c2068e6508aa16dc3a0897f0ada0d1c9474741846200b4a49874106a215fc610456d92fe25344ad928f04b20cf41a888951e122432280c40f1ce635cc025840d1cca11542e889590b6e187431988b1118615b4a57850112fe26c44bb834d251d15b647b8d2111e215fc35645018b6e187431988af1f3a104473e84131d0e32dc659856f0ac615b42b494af1f7e26c4480893d04f625ac85689a90a023d0c33c867d2696268a480c9b10ade09cca5989b31f82198c74a48f18cf219f49a588f091ff1d3c3a286ce91f7510430d928891f316849e448e58d9a0c863a7872c83a308cc82f41cf85fa0a72010c97703a200840e7891b063623bc28884110826247486483c5249e3ef4693833d0e8a1d243bf9259064252d44724321864252d447c4321936a26c44b78b69207e0e7419048f9a8aa23fc95e896a85fb0eeca8141cf804225dc0e888ef0a22158c00b81cf05fa23e447d8901078a092a480c563002e092c11c90c907fe1dfc4878233121224044ae490f92b60d544864909846640fc43d88bb120225844a8895f0dba0e747f74901867a15bc2b1856d0ad2103c209919d06aa2424488918b121d23ee927891c91f344fc489481185f6207a17ec1cf0efa3ef447c8913047653ea0e7c1cf1f7a246a0e7c563002e073c12542b9847246c20e7d0c90a2244fc489896112a208e469383c5073a0fe44ad877f067a257c2719336804325dc0e888ef0a22103c209822505720084864881105fa23ec89f895312a214dc068839d02320f6c0ca86dd039e1f343e9879511b204bc09b8fef12ae257c34484d891f744fc4b042fd9022008486488ef004615bc18d82fd02a206c447d937912e123ee47d896491fb17449ed48fb844a14449df481180424324477881101a2261c4b18901145e23eca2a89829023008486488ef102223ec89f88fc91f715bc01182fb12aa207e11d8355028653cc19b4811903e432420884131022063c0cb819512d223fc28787452155207e298853712fd20468648225103e2214464892d145e2044097813d124623ec51783a31a4a351c4d84923881e104c4b8896f12ce0d0c33f929109b6134a408c3dd0406204440e8965124626e41a192ae925b0f74112891111fe0e8c4968203103a248a496c56f0ac615b42b4840f082604bc09e890909b21a24692890e903f0f7486482250fb204bc09e881e924f1d5c16b48fb922254344d3481f903e249c47d892d124623fa496c40f082642ac49d89a2924f103c2098911134e24ec85548fb91f64bdc47f48fb881e104c855874709b24bdc4b3402191de08942b785630ada15a42078413004224cc4a1853701a244fc49383dd127a351c43c8885125a240c3ca88fb025e04f4855893712771d1c26c492d8822104c0cb8195127642b4496402191de02c40d88021002e032411285110ac615b430b896d1b4a18044c380d101ce3c7c43f903f136525b60588981136e45f44d742b9923a25dc2d890c903a223bc288897d1326259406883db032a266452c95070eea541478b41d191de25dc15c81d092b325644d88775136925663b78771135d249678282da923f3c8488149158472469a485c23907923ffa472c9b712e2261c4d689b91222258430d876f07b6067429b80d10dca08ac94342b9857223942b187ee91cb3ef42b1856d081a1044a1242b98046005c1e294b5025250620e8c9770042005c15c80c9122a44fc11290c9014e0744485896312a2034448f897126c2239428a8968923f14c46a3887b110a3e5c48f838f296a452c47f8969032e240a48fd0a3111e25b2472c5b1296623fc1b088e512dd242e86480230ade44fc17e819525ee0e6c4858515111e41ec3e6881522b22572485c4110826242c4b09379135a42ac3a2850692174d842d894b312b2242c19e8361257a26aa0e8d13f044a4324053896b12b6247c4d9951703a21f3440a892385be3c6248fc0230822104c9b085b1078e4d3c4d4890d02320e6c6ea49158042005c15c80c92192008c2b7913f05fa244c48a891f29f2248c1b08a2f296623e4492834105be545c75354f9a85a23e42d89455124950b61a492bca2971044209914b0a0e08143a283fea6c31044209926292db25a40c7914a9243186c83142b9923a0ae48649361124225b44db92f7135d4d8630a942c857344fc206841105722474864848d123a18544c3892512e2258429b80d1044a06541ed82bf26c14de616f89250046005c4888123023236da9b0d4b5122226cc4818775208222144d3944124f2136ca8789b8a1831df41de9361200524762b1801704950ae62b1856d081a104437c9425081a1044209848d0bf2545c48e914b0a0e081410887450ea20ffc15c82d8923b43243b4913f123a089486089a912d6256c1d193792a0143062a2887b117654044b483b52181247648f8915123a08cca7c5517a19244fca8b891f122a244c2899455123a248c8a582052361545e28b8519135225ac4ad914b28aa08148d889b0aa2b246c28c8992aa271e0c3cc806caa230514269550f8d124d2aa86c40f0826051427684d2aa030e8c8e754778822104c37594769baf06948a543939236264c1c98dd7034a26340d1896511de08cca8689771f7a267c1ce9500aa1b375c1c9942d03f206944c681a312ca) (ReplayFast.packedGroup 6 0x1c24c1c01720591f3e3b887ce93030d3c98d497f845240823eac5170fa925f61a192b292ef0cf4a03497186a230fa4b7c5ef1ec1052e347814a92db0ed497c496b856e4bc24b4c3dd219d259e3478f3292cb0e445514325864a209a4b1cf9d1199258683e8f9f0595257e28b916a92b30dd44ac837692bb45e42a2495b86c222524acc27f063d25563a490fe92a70514a2c495185aa1d241048f8a92971dd430d9057220524de9fe8416926b41641e6492381a241fa48ec519222123ce11888f292370e5ca13470b866a0ccc3a3948e8d3f1da4300870a86471a7c191481b8ee641fa3fbc3bb24e90ab60ce86e506ee0ab43fb881a920f068c49b838b0caa1d1417c835317c11f2e26f89228d6b1ad435f87628f8316f420b870f8a9e33722ddc23f0b3616ec4434471806611c22efc7570e921b2a2b4c6870b69158e01980f508e31f047b4440f8b424fb2206d411204d08b61148227044a28020b5c5190e1d035e1d483a7156102ee0ad815f1ae5008e61483ea80431ddc946401d845a1f2c63540178ac6005c23889930176018c49a85df004225dc06b801d0ad20d840118263080102ee20680bb01ae13c448389990eea103c206950702d5244e227840091fb0d84a5945df881e10342b7c7790bbd008e06b877f07f60ee40114411890607c2207c0d7081e13c447e440f881e241a200c5d104ed008e06b856f00460bec200440f81ae103c19e856f00460d2c4bb877f1f16081c17d94a70821241643b90b9119923be3a8872e881f0d2c20748d58d160ce2299c7950f9a072a209c76b0a8510461a08954881f0cf448e80d712ee0e4e3bf83b907f5035e06b891b1226035c29983c30a560e4a06bc40f12ca104c20890ad01ae267446a83d913261dc4206898d2a0e4deca8488ee81af104c20890ad133a264c3b888d5081a008406b898d2a0e252c9bd80d912f9235629988d50a5606c4299840f12ca0f0c1c948d58a6651dc46a898d123614544c948d58a6651dc4ce840d1226235406b898d11de246c48389932a1224144aa8951260625da4a8c23b06aa1df41de83fc91ab23544834913881e2592487c3bd28c92356a8689888a7f00b4610453392fa035c4cf84130822103c4b290ad131a1b6c299899d0ece254c20689930a2614fc43c8885105a2234310894b125a008206bc3d907be035a29fc7710a7d194e33f83470d5d14de3a7872e881f14dc48d89930ca6375c46a899d131a144c207945512a9194e288899d11aa1d9c36e83db081a149c207895313262554298897d121e20ac4488621129600841cb8652881f267446a87670dba0f6c206840f082646744898953132626340ce897d121e207441588910c42252c010839710b20ddc19e82792189243e440853e91ab25444cf4653868e216229bc951133e06c4a8a83a3133a1d9c36e895106d210342b7802312a614dc483865305f61c3469288d512aa230c357834d103e25da29bc953074626743b386dd032a0f6c111950712b2252c4be8537121d25664ce840d00420d448de899292a351dc4a84953933a103c209895292a326644a8898c92af223436f86e31ed925464c9895912a223ba4a9c67d0cfe4b024a8c6e50a660f6c4ce840d288221e44a9867d12a1254e206944110f214cc4ce840f082626248ce89550cfe2546446861b12f9253e79f924a929b1dac1d69029209a45a24a2c1191105250e3be90aa8bbf177c9de493d8af241dc2cc9046927708ec3be83c707f924de1dd88f0926708cc879492d87520d3442c4847908e34f2491c13718d5247e1199048922714d429989a092230e8c811490f8c423432486d32b103124263be90ee91e7186c9f948699fc212ec07f864510d2128a206c99309b623cc4848989081a5414483490989ba2672479c4db2a1e242447989889213136c47ec07f11f92406274886b90d6106247dc365296d23de3bb863291eb1dfc36a48f39326137c48348eb8db61db4386440d881e104ca8844038d160cd206bc021129502ee2068e650176104473e40bb880623cc05d80d711d615bc0118563002e103c125827504e20afc15a8e55208620c441988490f1223d47e3836906d60bec71748f59c3a388470b8ce71c45100e20180bb11e623ac04480310046410c41d87ad017206c4a44440381ae005c05d8267217623cc475803108063da4044883b0f5a52846e24403811200c4201840f08263b947718dd91bfa40dc07a823f20cd23ce05d857904ea3a4206bc0bb01ae15f42bc82751de1035e74985d911d602240188f69257e20c441d88350f0a20f43d688a508ba518405a80b91ed61b6c0cb82250ed202ec207841304ce39cc7438cb31be6035c7b948f183460e12476c91f288123ae20884131d0e39f46cf84831d1e13dc4c693611bae54544cf48958efe0fea423d46b10611d0628992d08a0315f445f40bb881e103422a85d10b6e104c4ac8501135e23d44da9369046621f44618741017625748ce89a5069a467a3a0c40f081a115447a85d112b226044d7936910fe3c7c43c88531f3a00844a791cb081a104c6b98e651d0e440c875802d0bc215b474984811d1e486442384188adb15f415386051eba22fa280c40f081a11542e889590b6e14042b6802111d6251447d894c8adb103c7398d730096103473284550ba225642db87410ada23b4479939d0c36)) (q (ReplayFast.packedGroup 6 0x2ea427e88b71102151c26f84dd14ca28bc5db44fd8a722e6c30d87750c610ab63a9874b0a22003461692c30e5e0e3c2fc8539173a2ecc5dd84fd09fe186c156909916fd0ab6505800d185a4b0c3a9874b0a221cbc1de8b5d0c2a2bdc5dd853917660e3c2fc875d043a02c48a482ad0c6a2c825ccc00d185a2e649614c2d801a14e46169277155530b629c8c88973300349018c2d0c2a2e645558af717a702c45054b998bf214e45cc851517362ed457a8a08973317e40068aad154a274457ac61b0eea41cc7c88630801b003457a8cac862f157c125400d8a220854106831703e62f4c9678511042a083418b81f317a63eac5cc8511042a083418b81f3014e00345e987530e9614e4956872b196213dc5cd8a09177208cc3b58c5317692e6622b8511042a083418b81f317a61d4c3a58539176613dc7718fab1a824ab45cc872b0e062efa7d5c53b0a7245bc2574ee38a220854106831703e64b3c5e94cdb808e544a629c0d10c3618047db4af5862e144410a820d08de07ca4b0c56104951fee10d820d0d86403c2298182862f0034150907a801b2f4c1c785110a76083410a8539001a2ecc57a8ba9018e45741e283cb03e62d6c5be8bb9022608d48ea831716751b9611a84dd0cfa3b8a18bc53917661de411a853b17522e6c10d8759062e0ce47d5835b14ca335c6294317849a096458f80d90c422582006cbd3071e144410d874b0a76083410a8759001a0c5c3fd8afd1762031c8ae83c503e62d8c5c286e5046a1de48428b4319b60cf41a68337178a4adc36784db27bd336e5c2853b17621de43728235210a2d0c10d875910b2208c40a8f7905ba427419b481989ba2f123fdcbd3071e1444106821507960f245778ae30ff607cc05389dd01a2474c57c47fb97a60f2c1c783c915c614ec579800d062e1de41e18ad90dca08d48428acd04361d6408987fb066e0b747bc88151046297a3fdc53b15e61de43728235210a2b3419e8859104e1f1c3e5835914710c5e57b83cb177d00365e9838f0a2214ec10682150a262bdc5d580c722ba0f140f98b5d16fe044c3fd91a9167a0c5c1269285022614ec5d5909d19de003425d8cda862f086c3ac833b05ba3de440c88151012208c18b9195177a5114533509d84e613e2006c21d0436083410a8c2319e2113400647fb973a086c3ac833d06960cfc5338b3d066e0ce48cd82dd049a2c847bc87fb19e52f4e288820d042a14e40fb80c721462f4c84e8afd0a262bd284ec2150a2208340fb81f5018e428c5e9909d0e9642cc28983a507fe2e12859c53907662ee284ed2850a72340c23784851a02342c27b8bb915ea18045da4bd3842a144410681f7018e14e45e98af7216611bc84e8d00a167428c1d98bbe97a7428c288820d042a07d494281f7018e340c5e9846f090a2e643848bbe97a714e458083b317a5428e288820d042a07d40fb80c70ea61d2c872872ea13b13dc5d950858d060cfc16f93cf07dd41ee870858709f141c609b91c29a2b08d49f940d58092012c06a4cd59a2a4aa466a416b8ed20edc300816a898b1a0c26250678c1a184467a5057948a138c592504da306041478894450251412e2c890e0929f253c8f5504981ea128a799cf330292134a816c6a3082e40a641b8833115a1e2447441af835e1bdc93a83890bea3dd4856469d905222cc3b4861d20ea476434e8632a04f02c48bd50238dd64ba27fbc7a524010b9e0248029010e176c173924d05c20b8c7fb42e78fce1f8c3c882e7111140863c4924d1fff0c6c7f14c53826e314a4afc19712bd3fbe34a83669e5f1ddc83f48af8466039a42dc7750c651ed611980cf0eea14c430e885b10a6438c40187b5115e3efc16580e901ce476431980490052176c2ba8609114222a44248f290f421eac928924d00da48040ca89028f4f334c79792108d3b17fc300861d0466033c3ba853107be20ac41188810f663e74a20854501d2039c7df82cb0dfa00a4043859b111a1a743d34fe38b7e47b40364fe19f2e513a7d8c13f03091bbe37784ad1a313e3e2c1867499af46849ee405d80ba335a0fec51703f93df63ba908480430d3411880209ec302c485045f5814617d414d4f5da7aa456279fc23320953cf62c1864b0d8a19ca799c4d11a521a3417c4f1d81ea129278dc47921593c5e3ab87490d993c261e581f88b8700fc8f045c18b8615242e04ef18562517267cc02b19f13b962d5943699fb3ca46378783058a33f2771c34d279a231200bc01729e1388e00b94b09c43005ca7a4e1d802e453270bc017298137f600b909c9baf005ca544dd5802e51d20d6c0170359349600b94a49a1b005c87d45cb802e172a373c0170dcd33d600b944a99cf005ca174cb7802e42ca659c01727d130fe00b93d09853005c87e4c21802e4ea25b4c01719e92a8e00b91309373005c87649b7802e430a4dac0171ef926ce00b8fe29363005c88b48e7802e239a4d7c0171f6107ee00b81fa935b005c7c749ab802e3cf24d4c0171e3504fe00b813e934f005c78e4025802e00922b8c0170ae126961ce91588647209c411880f102a0c8a4d1c61d18e1268611883f292371db448d48f78c3a23da394d2030e51267e11a9492933b03749a849718ee625c24b7d30d12dd26663bc93bc93271bac99c498d8afe410a1aac3552989262611a949c930f08c49f240718d0a) (q (ReplayFast.packedGroup 6 0xbdc1ad9182864f0b9c2f18311064e309410e8c83048211d210ec03b04d61d7410e82b30496157c13282db299d11d629c853b04d6427427c90cb05ce178c1888327184a480c6858d0301ea18ec2058cc30aee01543ac87610fbe20c43a58c030056035469e800f19fe024423a8d008e9709c413543278a7214ec135909d09f2432c17385e30622340c07a863b0816330c2bb8055005e0c9c6418241010e1d643ee879101aa1d2a3acc00d197a176c2f08d0b08ee3402193c5390a7609ac84e84f921960b9c2f1802f0622340c07a863b0816330c2bb805525763404044832719fe517413282b504e2318c6858c03047e0124922432784d60b9c2f1831125763404044802f198615dc81b83270e9709c4601432785ce330c06a88330f1220ec3d188310a7214ec135909d09f2432c17385e30622340c07a840b198615dc02a874b041a1e0c11f8c63064e0ffc7f144f981fa33441888c4685cf09cc135c183193503f60c1821d043614ec106821501fa0c1432085e304ea09ac678818b0ba2335a135c0fd060a11342f140fd85ba090c0c187530436083410a84f9022603cc184826b19ca0e24687928104e2340c6018645005609cc661909700aa012417380fd030a01b43cc8f2922e20b7c52942e784e2300c0248055001a32f49408d0308161b1c807841d23e205442b58d0b00da1e643b08cfd190509ae27c83090226060c10e821b041a08541738cfb04d6330c3fd8cf10eb209a4633475983064a04677843b0c6a33aa135c183061233ec9408cef043a086c106821504d61d6467588650c6a33c2432c26b03064b3c611802f001a32f42c787270a7214b40d8911b006e112412590bb19d20a841588cf7224e31fa3acc0550306003465e87590fca10fc34c8bff086a316467447598b6e003465e874b0eb21b4c3f242e784e213e4139800d197a21946a884f9212e330c1738cc317f6329c65c80490af22306a078fa719f10b9e967800d197a4a0402a824328ba121c1588cb1183e332463e840b0aea0b9c5fd48658612333a27cc18309f23124320c2730bc513e60c1909d1935060e0068cbd03064a0427c827517f632c42058641192a19344608c45061600ac07a88651942307c39393930d8632e4134833d04361d6419c8c6305ee08fc024921306f21e64a4b8c7c9183161c01e8269209919060c1800d197a0c0417f8c450c823282432c18309f20cf43a9821b042a1d6496792ab056631341c5826906020ce49028cd08307060c6678303061a328464a800d1a5e32f20c1c20d043613e413a833d03061d64432824d06721d2c7c585d11491219627c800d197a21941878303061a23041348c651a5e31a2460c2691879219627c826918f113e62f1830f09f2425c66744f98bc60c3c667833d0eb2086c12683390bc60c0418584f90e96083443281870da64a72432c58f049a0cf44328c95001a32f42c7875904360ce43ae8753042a1934a2682f905ee1c9c00a838b04960a3c7118277087e15a2432c00d197a1f94339864d19a1210e355911e88b320f442e84588ca7194c019802d17e9194e628802b1809169e2d384308c6b12ec262884323c514be1a08b3289f733b408e44c589763dca156d46100164df207ecc0302ba3412006c2ad0c6a425c12687590436230429786c70b1e460c19d8bb7201e03f419e84db0cb600343ae821d0a7614e41af940105b61dcc32988c711922194416936d15562a9c5528aa9151208d409e84c509f640ca460c63509f2230403f9010976f003429c8a8d1676145459e48c191820ab431a9097049a1d6410d8339001a3eac1a093750bc5230631a852f198601545f9853b19d215e446084f30d32312a460c1510c6a330c5f98ce90af20ab49408cef0bc6158c0e381c519ca4b3c611452f855a18d45f98c090a5e230461682ad17e618d4604852f1182086c10e820d042a33c45db807f1f552ede604834f01f9230610e821b0a76083410a818b19ae345c6788bb7181914be60480fd055a18d484b823f198601545f9865b0a5e0cf41388c311a2e2fb460684051a7a15e4024802d238a20c44198d211e521e24115924d24ae16f409a867f019e1dbc7a486af01e2231c460878304063e740468fbe986309c46048635043614ec10684f9030a335a616c53b00fe335a604c6350e961d6436982710c6a1d2c3ac86d30d32330c02a8bf3001a14ec1b28fab0bc604645558aa709be345c62c8c0c8c6b113429c800d0e9608341398f8b2802174431a9113055918d613982ad0c6a087410d853b041a085433480fd069a33c48f28cd681fb003407e4bf398122fcc6614c09843611041068c2d088a06147d582ad043a08546048c0d18aa056c8834c098a76335c3628c09189205945fa4c0982ba057c5ff4bf3843611041068c2d088a06147d582ad250216dc2f1846908fe30c40ae8c0b181243345f94c31855a4a0469d8d33219a30c27d5c00d25413b8e08c8aaa9a372aac644caa709ba2aba616c44309f12ede66190971733346c69e42ad8e961d4c28886350e5611b41564635801a30b496142ad8bf2003428887530e96083429c8c2d25861cbc1c78b99055a2aac5528aad0c363454a008f8b215646c41a98a5909fb260455742ad8ea61d2c288800d185a4b0c397838f0bf214e4156851504522e6c5da861b27e650043ba85390a76) (ReplayFast.packedGroup 6 0x43360b78539007e087c030809f00493fa66c98e49055238e277bcef727ce3fa2865c0611a19431e6d182a91d39430e72e90bb861236ea85cd455149942de7038d97054e39aa859c5790aea39aa852ce031c920a9c6c950a3a72235d284ec22b13a510ae3fd842aa12f345c19b508b9a2e429a842c09f244d41ee87081889f8b4b5c2464b0d9a3e3f12523c3411691290e521834f1619290e5218a469f0b17dc2b84d2d9a5a12ac7c250658b0240a26ebc03903112f6e3b8876717b534ce1c686f11a652c0e2c390e095172a841a18a8a956b2c0c28c851315691b3e3ab87490d9d1bd637886f51bad41262e78fc4a0732fa42f150338de20e32808c74f20210dfe1bf89aaa053179430b45a98b521b34345826294870d0c52150118bee345a37bc6f725c5403e3bf805ca01700ac90e4fe3830205fc0f9432b8cc62e3a18bc32b11150a5e14b829900260c5a7ecd32114d13ede95a80151fd53eae21c902f1f4f532c7a84f8385de51325ffc77f17fd3d9600f80de86631fa4339855d0d2d0cae198832b04ed3d5668b84f886fb1d3c1be83369e9713b4a434f478ef61e1a799cf751e6514be2978a5a8d2327fc4e1834513d9179e2f386f10ae10dce1b986910ae12cce5998b8e945719fc1a18a2a929b144c4a64f258ad60a7278eca5916f6137c5bf4eff9422283c4f6945513ed3b9650485131421270611789c09aa742947f54d418aee1a944a74d3ba13e0e34699c6f50ae1343e6878fc48c1707bc3054d2f88821232695c23703e5348e5de8bc50a322aba68bc6930d1e15c20d6c1ad0a1917c62f884f89a1f157c5f74d0b8d6e1b0427c4d05a99a0b5a681c5eb0ae13406088898286ff0dfc10f4cff8e321c8427c4cfb8136037a67bc23703e133c667a86cc99df05c40bc821e99db0fe41fd820921bd33ae2da89ac812b025406448418b162102674c8fb09e25362673c4f10da1332666486168ca309346278651066217942b84ce58a322ab2670c77b0e593356108820903e930ae3a787450d99079e01685791a7a16646158c590ede32c20efc1e703be087a3a9c753075a0eac5584753970a0edc54c465382ba503c238883b00121e8c67c405b812e44cc04b865303c2016c3a94cd1820a222a667d40d0d46312441942f385e615c2664ccf50bc5330e38d87e8997b1a8c814940c99731fa42b84cb18af24592656c57922e532ae686821e994f04140124ca18e061c2472e4c9b8b1a4b1264ac9c302322742648cfd92455320e0d181f298ff04fc7b24b3386862cca63ec1ad0a1531e66ea850698db1d542864c699c8a07146c94005800a155c2e984a509ea119a250c83d10ba518400584a098cf101c2058e708143028404e875c98cb3a3c3818e9498c748aca4c87a49117194417c484b8be2119a2adcdd50a190ab62bd85d9081213dc31d888b0ab6212c3c782ac98ab06ac0124c518356069c0124c4d8d9e1a1417c4c498f121702623c209216d31161f28143043d30f693c8f83287930ee1ae868b09e21744a764c31a4ea195a617c2930356431c16c4c2d80b6015c10f4c258aee3da2611c2b32555307e31d9048982715dc7924c0d8ec6302e0eb821e981313547e7814902511cbe37683bd0e5d301690b835b1eb5300e04f821e97ff1a2c98e4bfd8dba0e8c8a74bfb8472068c1dd81f097eb0d940c4405d8d1213ac369400d801a01725f9c00d1dc91ad600686b497db0034a294bb7801a4cf22f2c00d0bc9193e006864e936b0034a7e49b1801a40e24d7c00d24b526ae006938c927b0034a4548c9801a527a432c00d18d921160068ce68ff700349bb47e9801a51423efc00d1dfd1e1e00694568ec70034695475d801a3d522d2c00d0b49194600686508eb300348c94753801a26d23a5c00d13610146006805085a700341694653801a3d1a320c00d2015178e00689ae8b4300347a5453b801a26aa29cc00d0fd113e60068762843f003410f4475846e344c0c3445b8972432a002c00b000a02d2193c3af0fad0b9e2d0888684d7065c845421b8566262c106c55f0fdd060e07a949881fb18ec3b040d580363f7202ac5670ce50036135800d04e22fea006c0d5197209ac02a838f213a1904006821b041a018c0ae818514b2444453340d581aa10e465540d581aa0b9c66140d581fa035466740fd864e136c135909d0c8203f4220844f0ca6335483b883110761e1479487a308b609ac07e818304ca318c7b988f9246a04dc3418c2e88b714ec29c8bfd2196302a193c26b213a190431d8441089e194c1328c63047e013407a84070a72329c83b893d1062174c42e87831e3a020422d84671959087642284c481ab01540068cbd0e4e035410ac64d2899015607e832700aa4a049548ce080ab015406ac0fd1929015613582730ea6085410e838b064e003465e8055014e035427c945c81ab178c017874b198611d46a08c911826348c20580f50482021c06a90651a79015613582710ea6085410e838b064e003465e805528ba122427cc48705850156661805504d611d46a08c3b1922304c691840b240634f41328d53106231e4794876122e218dc18d82f688eb09ac326858f08e908766508327043a0b9c6678c1f04d609c45fd9097198601542f192bb01aa32b40448409005e08fc3268cb101ea1e1c3c187e30f4a45c418d82f9002a3fac15094a088eb)))) (q (q (ReplayFast.packedGroup 6 0x2a92a44c9a9067551f65c28bc3174623cc508547797da4d9c17b54759676144c5a15429a8522e141c88b62a87350e49f2544b846e512aa29cb7f28a60e4487b8b5ca8d7051426a94518e8e5142913d22716fd51a67a88cd6a8b318749f85457834a1422a29cb7f074e2aaaa28c74f0eae0dcaa27c1f7034226daa1ed43d0cad512e0fc8ff325d950f693a8f6ea87341a431754378c2a19c2918c0312461492612185e1249148363a787570eb60dca618cc3124192ec65f9857090332ec440c8bbea86726dc8034a3394660d041a78ad297a72f4c555542f9baa143aa12c1ed2035503ea07834d067e2d02a08c09d136d4f0e9e18baaa81f2cc41a18b828b7b01242cd85bca04f08cc8135407812633ba865d0cb03ed3aae6a58d110ae109ae3bc826a9bbb28041a68a169b9f377418783031b9d37766ee83011d554ff604d8ceea7db37ac47c8e5ea7d32b9c582834715a14f9e4d6872ca7c3003410f809b00492cce599833f069a2d229eec13f00c1423e68b908ea5974b2c30353db827e401a601c09b1805469600a91a4a7ab031405f813ea26705c43fd9132a7a329ac1a68a58a79f2c9c13d8b62a1973c1486553cda4520b0a526d3df14993b7600d80df0215104620881f49db32bb42b78b069daf3b6476e87071dad4f2672e8e5b0e06395a519ca33068628fa9dfcdcb1b6a0a9c6c342a39b26380c1518e38a77b276c2b789e2a76b176c92350e3842e438a772cee514151fae3f58fc6a7634ed49d88a5aa76b0d3c1a58b8ea1d343a40fc53b1869a29d29a8c74f0b691c3e7b4870f1961271611289c4937708cc11489ba97a3145c5e84cdd8afa33747d945bd9ff216f298ec0c3017a32da7ebd31d0b4102ee7eb935101754eae0588d94a753042c17c539d807e1d8a77cd133003e3be29ccc20b0432062a829c20920a54e4621780608177390c05d8dc4a33f13dc8cf538d9a2e0ce234bc4f917e61a5a9bdc0530b663f729bccd17066921ae43584e6a6ef39ac72682a91b2d4dc673693619b7a4d561848e28a6a305940af8d5c9db715e42be8edaa69718342b8533d8c0229ea99cc61b17393e46a248f9117ed07f6300876903f94cde3308886a657166c62c531d8c921c547c74c078766301c39f869ea6371874831488f8162223a986c10b05f5453e8df8f7528f92f669f283f327622f6206bc0d7229d2b963cf8ae4a44f0ea45df4a978ad6489a4b2c965152e2d42981c135167133ae5f48ceaa5f313ac69444e196f62e0c2708a58a5e313ac037437b8b021714664432986520dec10f52e98eea1da45df4cdf841e337a69dc6d10d125234a768c9a834f069c69d52e59baa142a971c1e503ba087a968c2b305a940463ab9010a58b0c14712486585f64d9c43252c3934e135421f84d88217042408552c189be2c7295ec75b0e9a1b3295dc5890bca1c4c30b52b38a7204a2957cdb91c960c2471252ada41e3702954d19b1c0549e62c4927899db0ac467652a18ef61b3294ec72528c943f63be90fca5234d9c3f445f18bda17c2946c4a929a90bc6178833aa513212c6838786a50f36fc73d83111c9d482690480330062361a942c7170d954a063bf8d269ec31dfc3458f608bdf17cc2f78d0aa4f351b430b527787ca1a2c2f24cf18ef633c27aac3e51ea93cbe0678f2ea4b714a40fc5259861e3722922cdcb061238d2365c74f0e8a1b2a91cce550552367a915caab154e137c51252278ac2185a4bbc97727c2391c3518e4aa42726cc16d52099b2e00bc6de51e58e9e1d442da51d59bca36cc1848dfaa37b345c65b50c3a186389a8d3ce9f1b920c2471951a19caa3a541888dc4a33f22d47989210a0e3480405c80891c153d861ab93b499bf081c0f8405b99be016a543c4df20e121161d58f608ea708dc422460b8ea62a1a15bc2b70c15343e15b8d0e984b00cc6124e178abe385a373c5cb0dcd466e01892e49f4b0acc9b84bdb8ede2f6a617c2291f49210615a8840933b036c617472f8efa1cba394d27d0e5105060a0899ca2830de42b082b10abe4eac14e407d80fa01dc0124641849a19022ddc5750b751f3e27187ce8a6b14d48a0442d885a01ba894c02d225115b62ed856ca3270f7491c5101834644028c5c24128d145ee1e1949081e30f7407849078776241a8bcc23728650bce0d382f2a2e7390c6e2830f1d2904463268110a2d706548b5516f97221dac5cb516993520cda8b2c6f707a1453e5c283b5153142e61a78b8297cb0b7c0ca832296a70ac49cc4a5794ea295c85c8a768a5f14bc526c34b067e2932179c2f30715042e085821e8357007c0d58be495272a4c1d3839b16a52a4e54e839115250e5e5df8b5d072e2dfa179c28f05e60e228a6c9a709a9452e04f829ea2931a24a765131a4e228fc1a58aeaa24f443413b437386e613e2543ca8726aa2bb288bc4790a1504463258110a20f0f5471c50ff8fd2444a87ec6eb09f143ee2b78b04a1e71d4439850ef9f3a33ca543c3a9074e2a1a579cafb15e62bda49ac93507a943b68df84b30ded1906627864095e713745794c6d842631b2871c20f014a26a21c3c38b034e222c1c340d981b2482223bc4770dde50e2828c76b20a11d065bd8b7f14b22e143a08b7ca1bf0be469f44ad895a04b2867ce230e5940d62ae90349baf375c65950a3a1463a3a301c57d0e06180a207c407081d) (ReplayFast.packedGroup 6 0x2e6c5dc917d17650fb699c83ec8a2f2c1c5808517150517a623e802287f3183c9c6814b04c23882011c481150a524c011858b1d72335c1fc835324064384a8643f98b1651941fc83fb152e185ca0d8205040e1d1c2f484d50a1a4d6425a4eb98b1643848d040239d72008aa75c5dd04ed524e5428eb90046162c2fc90e12342374c19e8ee68047008c0938dd29d7312049018eb903f200f41f08239274d3ae6240920303f249ec30a878129aa0ad4307803d1e1a162c542812923c2067c08294a1070a425c66b8a4928523ae2773d37f25ba3b9c30d8c3ca74f3c1495981f895ab2b545204c3d94c22e7461e8ba097a32ddc5c0892116fd2ade5e88abb1586144c55b530f87f653ac1fc5249841e085ca49506189b612042068aab0ade2a625b0cbbd141e2f045b58ba095932c945b08bc520c22f02562cac50ade2b2200bd41f152e005a5ebcdbd1b6e36cc6da8dc11b9210142bf92491a792d6668681f6950b2a1493d930e95ab2c2456a942d160d0e661d2839907662d625e8cbd10a3214545eb530fa61e4e9c2408353090a54360fc8371081a13f29d3d30f07c22a14a3283fb07f21d1c3a28205040e082454b941f0b16092c8868841002e004400a838b05f611349d3530f8902374c19e8a8509b6480c4e4c1f9081a2724555930f15312a1623e8a84aa0b040426c52d5a5aa02e2542ca85004654147f68126aa0b18543c08a850046184c307844f089a11b42428277056a00f4a8282b5004654349419500aa1b008c15081b12461541652495051a2e098453e86270ca12a160118dd294fb438c19b49c994fa2a0c542899f139140b62bb902caa1728d42b78a3caa132e0c2b78bbc937708bc4dd50db95ee2b3486d8afaa8430d64a105507a5da29440a189b4aa0b511c524520d8e8e4832918ce031b26392c71d9231131953f63b287f8a67708cc99d54fb819e464a6e9d4fd29f50d1e5468aaf068e2a626e7cdcf1ba5540e01e8762aa0338e472583071c49527ea4f8f5aa9fb53f46e6830b1cb953f6186830f1b7553ee71c8e4b062236e2a7cc10b05e953d64079310a8fb06840524a15a9162854a3e54f3890e008aa78cd9f02ba3552a73cdf31d2249346b94f37886611046944a179e6e368a030ca171e0a0182a6ac47d00452a8e12d8aa2a8eb1a34604544f9c9e37a472986351c4d1e3674b8e891c661e3474045698bbe15a28f2d1e50ae140ce47382d5042240caa1ec59b189715e462554378b32447a98cc11913024c629f8c3e305e923261448ea8804709c401141f1919207c2773d2dd1dce4dfa9eec8e7213e3aa20c6c18d1ad5255616a895505ad4d4e10384d8a62713cc9a98366804709cc0114ee793124fc2759cd1705de4c4c8014dd9a7ba0092011c2bf0582008ca5a8dd89bc30c146b24dd980460d846ec49f993f23b9c6f083051d65376601183531bb21204a0c861506e250dc69193191b8d50de1b8840d13013aa64c182d49a4b08e46924dd98902008c1f0803d024e08e478292b297a32f445ee4dd186e237646e88bbe9bb3436ca3a4dd1967a51545ae4a17a89e45e24fcc9f906220c2475449f99ba20c1c6ec49f1942e28644f8945513f150d6a1a8e549ecb3d7c3b18f6502553e8e7d182daa29707dc7f9914a80470ad41608022a3734a443394c2587222c3a0c1cb5107362a62011c18300461b1ca1b4183857e060a2add00524fe159c2ad4b11807a09949ec418380462c448dc943d0c2a17e421c8c67090207e406b8e4f241239746dd884f1cb235a47028e4d1ca630940258182a3732c4430a84811fdf07e406b90c29623162c01184db067a044c89c817f007a099409493d902060414083838519ee1a642758615183217e4240846d03ee515c1108b110e8133de7f784f2983339646b48e4d265637a2312cc192499008e31282bf19ee18548dc8927004553366ae8d6529970c246bd4023867a035c6dd8e551ad23254613815d004629a45368a670d3a29128dcc2bf19ee18542fc803d04ca04a4093810511e246e434c9429299546e6094810502020d9c8dc8ba4a99737a44278e591ad239342cd94ca97172e2c64f54cb8052447a8dcd1b90d1e3882312ccf70c2a1892493c48103f1189631289271a1253dc326824504ca340616a8211042e3402493c58b124e177c13282d6a98b084410481f0924f0d9c122826505e3249c17846258b1600f413282d705aa4f643ab8625042e0374a7b84d51fb952c60298262a5df51f4a6092ef16fe0fb45dd52efa5de52c2a60cb9b14122df44798bb4a963294c52c950b14c933de30a815129623f2c15f8cf704ca035c5e754b18c2a054415f803d04ca0d64a58865511e252dea148bcea96305440958103020a0e14a5853d985ae239c16a87570ea2260c08293d8a96325945e7cde91ad247147264ba5a93a04a44d4810506750bc647382d5042e0bc44c14b8b87c20f8c4b24a158a32145c5e78b8b174a23cc50a54a98c3a22420c1c1831061525e5ed876b0eea2f7aa2cd49709f12dae119892091df1d244774b11872215bc588945916d552963a485b48a6f1d1c29b54a1a41a135210fc16f043d527ea1e8f50a93b004ca7354978c82189a9e2d3c513fd524e05289a6a92315bc9134655a2aa294432a91908707087c1c1930ca91f51f43318b831782283c4798ba0a9172ab454c89d111e6)) (q (ReplayFast.packedGroup 6 0xbdc00a896086630cc427c4a0182e214e46778c55135501562ae805493df1bac7fe488b95ee4f7c571410b8216222a4e4cef313923bb42bd8eea939315d42bb8eee938b1d3488c49c18af63002445d3a926ce222a489c74f0e8a4aea379c5771225141e8df8ff1053a1bcc28349138d46199a46bc3892986479228bca810a2d210631493048bbb26242ee822b14011e3633f89ee8e23088c4e246799cae3a6c1838e308bbb26244e08a5a89b31dac2a3449d8e5a4d449f343ff9dbe3bb41838eae84db37948f18df083ab34a4799402384e2008a038d49d08cd008e06b80230b120754038849d0ce6192c2b587250bf20cf41ff835306b23d44773826d1caa3acc78a449d8e261c6c392858901ae17441b086b70cd211545d883e328750ffe03881d50046035c1ff8367093a49ec46b449d80e2008c2c486730c8e192c0ea83ff06ce3f3c661827301ae4e249d043ff8b1219cc325856b23061c6c392835f1f7a0ffc093820729420fb666b82b4865b18341b9407183aa008c391871b0e4a162406b833d09b610e436386730c8e192c2428071065a05fc4e4432da62613cc1b3832d09b101c61af83ff26a613ca011c1d500461744038802306ca0d8406b833d090249ec26d80d70bf2162c3f78913071e4b7c1f68b7f17a208bc52c402381ae49ec0ea848101ae008c1ac835f0bba1274a4388d71f9617e419e858b08da264c306920d28d63dd433c838f19fe522ca608619150a4ffa33cd0c320063c5224ec0d724f6075424080d700460d7c2ee88d7067a162c3f78711093a07e452745dd80460d7c19e84db02fe127624080d70bf2162c3f789c9071e4b7c1f68b7f13fe08cc5e8402383aa0cf401181271f7a19e2011c33d0cf20754240872f1f7a0d4c1f085dd00461c6439080d70b1609cc132824b08aa004c00a8bf308da183424e82f50ae218dc1b893191aba2f5c6e647118e321c842c58273049611540088bf30861177622681d50902035c19e858b04ca49ec1258013002a11b433c837106a63ef439782f5093a4c646ae8db71b9a18f45eb426d84da17720eac0d7152e3424240848503aa1c421f6d0dd07d91c4606b8a970b16210493d824b28364d6c00a871106b6437c17c8fee8e23035c54b833d0f0219e41ac90df11163fba33cc5f929263b9c1c78dce881f2b7458241d586be0d842f483f706a60f8406b848108da121454b85f90b1609cc132884124f6092c30b941b26b640a44738015004e174c0ea8679062e193c1b8871115062cdc9ff94cd1dfe08ac75c80ab081e2b246e880650f1a11540c68bdb0b361094a37840519623e4477484e31739103e77f80ab06e208ac26d843928de2d846338bdb1ba246143c68ee91cda397c6de8ead0aee197c2074ee98b3608fc20c915f196215e441883df0c3a4c6c44390f90db22efa75ccd871b4e0c246c84a8395064ffa6e7cdcf1c4326244e08b7e9b9f4b7c5e890dd187a23cc50549c184662702445d3f1111531e686d8a388e232b6459b871098a73a1474d84f71d192ec62f28bb080e301c45f386870c224d2a56ccacd15f62bf4a2a8ad88e232bec53f8af70e222bf2618c9ff0ade282a561c0b115852a16a00851527f62eea527c40d1a3524f66bd91c51bf5249e57190dd15ed244e0fc90608c1f10142038ee888ef492403740d7857e185406b442d9c4633d449e42b5856a39521f3d44f1ca90ad66e283051c5d035e06b94d507ce01fc216867109e24d0482982b505b110b603f8a850ce213c42e884011fa63f0c15a838b256e40ac90b933087cf11f462985d129aa30c4a2380d70b120ad416082450c1e342449381270252006c080810308ee10b41f382d7122653821f3c89f0b1253dca178d091f9219242e8889507ce17e41338fdd0902136c35a81f70c320884a1492ef149e4fcc5e84c3188fa30c2629c67101ad30c606b892729aa0ad401e86711a12227ca4e81290d3222542e88fc90296006c13194291861234671f8e0321a62342618ce591c9a50f46f4492781ae19c4a6a8d090c9a225415a82c11f92249c4b28e391b760c047134a7d8d1629f25c5c01f05e60a7a542d29b0311285671c92c51b711a463a394a48cdb40d4336942e81af185406b46139eb6422c27943f982524784a8240d78d2217a4a5a94d500fe035c7e1905303120b0415a82450c2612042368c53187e02947af83f9194e0e144b2940f1c71035e34882c1090217a415a8245296a535403f86130bf2113413b8eb917162a14a23825d1c4231e406b8dcf291e30c450a8e9a98f353542fc812b213e2594a47940f1d7d1a46a6a8690949b02ec2068a248d23374c56b84f1024e06c426d85d11e2e30ac95e8481112a0a842fc84411226093412282b505824e9c09491911e1a3c14110801b020a529c16c85a90eca48c4527869117a21fe46128a4c942b17e42368c791429314e11b81211e1a2d6403a818a95af174436844ad8ed2314a1ccc39915ad06a60d484aca1cf0eec87350cf87c243f259ac3bd166905260a4928c99fb08fc67e49598e7a2562866c17b21990c5e3a383168f8315e43e043318e8e0cc2696c5611a59303601c8c0c8a6b0f7429a442d89d610b2772c77b219d11de00f8476950b2a14a6a8dd29d7301fc13b8245296a08dc8ae8b5904be518c580d40f2a012a160bc8f6495073b9425b900d0162) (q (ReplayFast.packedGroup 6 0x47c437c8e49257e176423c8e3e8d9f114c2238e3b1ace00b420c8835114a0a8496782b3058238e470192e11c9107560ea84b28d8b37e46f18d89233637aa0c3c5751ff5013e11b84f1009e061c362827503090bce1df82f28d8b13c40c3804f0d9e516a137c187009e13c436284510311061e11b804f09e20d940c3826f0d9f08dc1df90312032030c09f426f89e2013c1b286d125ce0622050ca0b222227fa027c3650242047c27881a307c608dc02781f1188a1d7405080930d9e5114815868b05de09bc5e886d10b1a162424646cf87c6068c622875d009e08dc278811f024207c40498f05077e439c05088ff21ee2ec422586f507c606ac69f85670ad6158432686cf19921232622c8ff046e0f8c0d184f1023e04840f88f0b0ba22ec63688fd31f9a06aa47fc23707c6068c278811f024207c4146945b29b107c63a58cb2809f13c40d181ed188a195447f83891e221b4402781eb03da048408f81a307c608dc4c1829303e232ca027c1ed0caa048411b804f0eb204fc146945a809f414c04d804e91ff0f8c3a88fd311fe1bc45d84655834619541c24c458242047c27881a307c608dca228f0b188a30b44c18cfb04de3f4c8c846c99e22313235cc6c90d724192769c2dd20553b465938bbf178624cc5084ecd8d4a23a2765cc5107112b2e1ee83d91595345630d8d149197426c46549578aea16e44ab4ec7a8a21342760c209042e061a70fd0e320220ce270cc2c50be936be0bc91329a070da48ee4add8d164a823d4c11f23491b364de834113ad19460d886528bcf021c79387a9114a494405c83a319a5147e2ed85d91c3d13567708add1d8113267b786948853179c681865107190a2e27c86b521a1009e30a802705163922013c027051636b471d4027818e0a2c78486151db61354a0e83cb05421be40d880271b5e00c43668ecd0c9e386429581f9208620c441d8837106a1e143d68873114a02e405b8609000e153c2ea92b91e123b5426d83cb0df206c427a8d431f1251fc28f84c90eca45842148ec6804f18541e582c305163c2430a8edb09aa0a8437c81b11d96182445488391a7a009c366844f1aad3b2e2ec8027804e14ac14583cb03f23b2c95c86e91a85009e1458f090c2a3b6c6d683cb0a2207e40138ec9a5721232013c6f9036213d46a18521004e478226ac28b09aa390a455d10f0ce607ec325914c89ab031c30a8f09079614ac8788f0d03f253b466b84d50dd300f48f046cd811240ec45590d68963136ca408cd6895f10e49e5428b9216185478483cb095e29243bd88e50c2a242c2578a4905160f2c6d684b10dda1c5406393cd091912c648584af09622922145c6690cd61dec1e589b9018e3c141618715051610b2294c6e9216912be2958529095e13cc98082611eb618541e58733221e19342c785708a533c241e5877b0d161b3433584b10e2a26b4130868b263a3c3446a44b18ef618541e59188895f3c24a7780c7095e3d441228dad1e123b9c09492a322c60984133922f1fb912be122861523c2091c7648529095e12c400f814a8a5314a47c3947f0ce53b261e5949f1eb60acc92d86569d8741e47df4ea5a7a2535c85c4dad8c2a031c0e08ee69afb26cc9d641c1a83a00fc1e580c70a563c149188f0d138a43c42c693c71e1211a422284410866135c8658129274e03b411c9249066e53b4524867319ae3b4c7688ec31d9235f431b8ea51b5a15d42ec84070b32012c04480290381492613285b50676178c1b350cb9e1a08dc0c58265219548c63269507254547963bd85c70b9a4f9a784d41d018e0f2c2958f0d1e0a3c2430a8fcf21e20b0c2e8826904e60b6c19c8f11230e443c8f245dd81ce22bc2ee498993120fca190c74706413b9e1e58ee6a3cb452c14f82372939459e37692c6997301542c78cb8a2332fbc88c4c2198420d9a8a7c72b0b96304288cd08503e543f67248d93255238ea608cc2b0e55217e7138e511ca6217c72b402790e6009c60850fb8d8e460a327d2011156334a269c4d709a61d1c3a7850d0c9d1f4611280b10fa143e622a8fab296143ce03989b6a1bf3dd48df916681fb102c07e50db936e335a869c885105a24b24abc62912ad0cc633887170661427e14d89349e4b4bfc09342ad8b360ab217ac2f505ee007c792507d866a19342b850698bb60a0a47bd38511ed418647b906920f93fbe5248c989f9f1d248794fc993261cec1e94f8f8776453a799c45720e53bce0398fc280b70b3402d4eeb827e3baa777c121023e009468693fc940305c4090811f046e3bac00c809b0ea62802776c1510ae614fc0be8d7a9dd70a7414d898313693ba6a2e80229dcf14ac0fc404f809e037a758ceb11aed3b7e23e80229d674d7c2794eb182ba3722757c52b0e6537c60358f41249517ce2f9829a93573c347f989aa9ba326a41b34dcf9b9e1cea196c7210e320cb26e7c5ab1f19342687d8aea8e0f1c1c6508ea099d73a643828e9a99870e243a786cb254d32c6014802f1ab931562bd85751d3d3006395901b19d52d4e5a983d497e7166c12b4bd791f235b2425c5db27d51cb6811884b0e551276396849c843f076410f472d8e921d443964bd1a9c61b425d8cf8f0e2a16825b0c26525a12cde04494609383176c4e04add861a0bfc7584a858e4a48ca541d4ab1eb52a064528cd294b74a4420e496185ea) (ReplayFast.packedGroup 6 0x25c28384db067a07a40eb8bef020a0e2417e874f1d7a1a6421c811307f21ccc60c94910e8104060f081e903ae2fbc04b88ff00720cbc08281010f520bf4661432f93063bac0128e1d235e00342ef8c2080b3014405e90e10abe533c02d8fa503d22fbc58190e500b20cbc64386d1020a458c7818be116010cbe05e90e10abe0144a67805b089e347a02cc1e103ae025c47f80390f5228040f84051817a43842b08b032406517487288ff0072016424481eb03d207843998051065e0ecc1c186790b4e1ea41af817106c6241c5f087fb28664bb43a38cb700861d2c56c86c315920ffc3318eec87ff0ffc35284d48e9712240f088ff017a07a419785a706be01440b887fb070600e45f08747196e1ea448383630766439490181eb0e6601643f086c39da22b6233cc2711fd9178e1a78a468b4f12240f4832f0766078447f8039293a143e959922f01bd0ece4aa838384ca3fb2197c051017a4394901848903d607a439990e10ae62c0ca2e8039065e09940bf91e10706041447883991dc10e0e028832f02fe321a197c3b300a212240f081d7017a438447f8d1f185a0cbca0389b6865f02f48729203160643842b0848903d607a41d98d1f065e143c97681b10abe00e48f08ea5185634641c184670cf23c5472d8ca110bd0e0e05f8488865f23fc0eb81e1185a07a401c88f10caa4644653832f01260e0a287d2ed2a010ece2278051891207840f481d700b202f458190e511fe00e41d9827104ce01447f686d11c8602fc879874b194e458c52443b3817a439424481e903c201645818039017e0ecc3688e4319663fb475243b3891202fc05e81e103ae2c0ca2e88ff076626dc0068454876702f4132848921ca480c0f581e90e66016458180390a1e169c1d991e121c215cc581945d21ca3c5477043b386a6255456c8ed107663952244c0bd1df1016605e803900b24694095405989b602f4581920321ca07ac0f4873300b2143c24485a7a8ba1a64368826504e20d841cc8c188a1f07a401c92a311e1122605e90e5240607a40f5873303c2136c01c80a723c2335c7a88c091dfe1d1c96e8a7317c24dfca1488671879016605f81e109b602f4581945d11fe26dc9ea90f3181a016422a40bd857a02f4a5a8c5c817b02f462e436b9cae38c41b58e0e817b031c47f80bd02ee122401c8f64891737a46b480490b4d122605e827104ca09cc12382b305820af401c8b611622239c16b91fd01ba192c2b3850f03d6122489c848b17623f72287cfcf0ce20d9462e414b906220ec4198f290f46408205ec0c7024e031c28780bd048e0acc16082bd054200e42f186f90a0604ac7af801f020e01fc0a588d1116a13c402a826304ee503c36148d191a210041349217186d234672d8e050bb635a402a826304ee234422392691c99052e0a5902b0ce523464688e38916b11fc45a48d198c2503a45ac07f0072031c09582bd0566140c76b8a9f017a0a8466485b704d217448b18a930072140c053846f278a503c4a588d08bc7031c28780bd007219c42818f5f113e40ac131807f0801169e6b48e5b1c9a14a62be853e8a1f0af42878ebb1fdd143e01c8cfb057a3afa12ec1eb0e6502f615982c5048e0af41508039017a4f6470b88e7209a0b5c75491fd0c9607ec2b3801b0206143c233825d1c72389c7028e511bd222d418e87ed0fc649ac1298e4f00922d549618d6884bb02f415982470072239c2b393dd05820af412e85291db5097601c93d91f0e0b5a05ec2b3048e0b0415e826904ce317412e8039017a04ac2818107034e169c34c94c9205e319c29489651c4e396c7028e591ca6393c12185db0aea19142cc912f249514a647f89ad0bc63b9423c86230a51169e05e80390256040c12e81070a1e140c0d3825b054240442d390531e120b622d3c0390a06404437c812b020e007c0a881790b4e30dc7058e351c6635947158575009614fc23f8e289c17319c121904320f2426c8328e0aa1370bfc723507985fe3922705c5751c1541962cc82ff1c79410e31b863d0c8a19cc7464e0b9eda40042e985d908ce382a61bcc671c4e396c7028e591ca6393c12185db0aea30da808c9650ce23fbe71c8e27060639727c3c6711e13120c7e7450f9baa445c28745a780fe4e2c81785a704ed02f647f81d703c202f44db800d02813b8672c8e5b1cba38147268e531bd2105c2cd80fd10613b6e06389649daf1bd41c24ebfaa020bfc1868e369d7b0d9c1328ba49d7700e467dc0c70a05332613b84550b6643e22f1d0f11f9e178a630c07f0ba2100490b8554989b1d1c3a7875705152ec6a6488aa91ff029c23f8bf1176223fc6668c93060e327a47fc0a708fe2fc415e88fe97632ec413982750432082c626818b0ba20f941f08fee989b11345d8cbb104e24b3c1f28f11193e3264622c2ff19252ec6627824d21ca09dc1608c2307ca3c4411f83e1007233046498c7b198e2ec42cd85750bb605448f08367195e1a64205864524492ec687282c1189e33045fc8cc7009215d423f853f1949000e449889b10921e84141800300d923fe8f7821307c207a449a47e19dae3afc75d87031d7915362a8854d18c11d763f0924c85d71b7c175912a8deb0f8c10282110346540a137c03d256e163c951850304de460a367c70520591b0e2298d67088e38ec01686c305421b3c7228e3b0ce2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94c64743d799220b9463142c7989e0b1c11f83e307ae0f941f088f716560db41728f430f061c0479a4331a43e47a209fc77726d9027e352924a81371644132804128ba11ec2a585670ad6193432386490c9614ec6d6866908fe026c89c812702563d7c6048359027e0ac45c58fcf1f46027a09fc2c3198e1c7c1988b55013f3a4c6fc8e8b1c6a18d473c409b8a9614eca2e866908f619249db864d04ca026c1b3869519ee335c749409b88fe152c29d945d0c96193423d843504e20994020809b05621c7c6808cc72521026e32589c51f9e0b0c09f809f013626bc27d413f8ad604fc14f8e1d05b60844088453b9902152c32586470cb610d4020833d231e19c41b2853b022630247108e9326163c74a1485e1a276295229dcc810a9619c4360918f08fe192c323864d0ad6159c23d84350b2209c4132804128ba17841588d01198e14ea2f0c1f907a213ea2a5c591083a19d423d945d0a964edc2c880410ce611fc234843306ca1b047108731071e0ac466384771d26342c78e930b0c324fca2a5c75104ca09cc3a78591297226b421985b4886b11ec23f85e1086a0d7c8738126886b178421a91390f1510d623f945d0a960ac42f08287051a0a3c132827303463c1478689b50f161644a2e92a5020a4e7c21a86f111ad1e2ea2e854b0562178423f859104ca0104139878b06ca049c0d18f0d25464404661478ba8ba152c15885e10f160a3c2c88781190e1d3c3ab8d1714e61bd637a8388990f17842a5847f28ba0a1c14782b107c6010475e817722963d923c5c04128ba070428186f520051786a2e854b05620f8c2c8827104ca17843768fcf0e66342c9a1844109f51786a2e854b056209c413285e11936320427d45e19b96396c1888ea08a97517423f82c3077e0da413882a10f161c1c23d854b1b0a358c6ad8d830bc211a46c0454ba8ba11fc161878b07820efc1328369054209cc74e8da51c2637e42cd80290482021c64387f111363f7c2a5812702fe0d9474985bf0d4619c47504c878e0e3a2c20582651bf201243d0879101da3dc47ea45e18bc23f1c79892188f1709cc74e8dcb04e235e4709945d08fe0b0c1e083b904ca0da46d28df90f163a2c64d8ea118c3308462ec4411d2530860248cf90d4630823c5c2651bf201242cd8087048200aca2e82a1081603d43c587910f063c9c3f3889b0f323f7c926854b1ffd13ee6bc8dcb1cb637e474c8e931d1600ac02481c702ba33e407a84fa987b00f40bf86c71e4a313475e4c3780921a8ca2f8c219e82304a60fd143023930361838dcc98171374a054bef8972307a5f0c5950baa3db25eccd3d10761e8c4188f290b36012492b924d18964714a7d806a96c300bc5b04bb1881a01645584b61805600cc6ac4b01826e4c0a56cc6a31bed2b260258df08b77502466942e7880e0b9a267cdbb054a36d2266c61d059512c619f82df0625058e6b38e3b1c7a211c7234109884236f42b9906d1b8a162c6e586a30cb604246db863d0de631cc18192af1b8e058c2418d8682c7162c6e58dc50d4610846de8405083620c441987890b7609946d941098b16372c6e284211b7a1a8c9668c4b106e16646df878f15920c6c2c58dcb1b8a1a8c32d8573021236d48a08dbb1ba61c1413286671b6615443ae82711ab904263c78ac90636162c6e58dc50d46196c2b981091b76374c38282650cce36cc2a8875d087a3572084c58b1b96176c16e8dc50d4610846de810905420af46c39209083e237c8cd843d257e4bdc40b8d5d02c62402084c78f159237142b084cd1ede0bec6e180ed021218ec9be86f309ea1be41e783d306a60ae47b384b0899b1e3c564886d0b16372c6e286a3084236f4621836905da107c6c38ad9096600ec25c84cf099a10bc2738a27004a054405d80930ff60d4c971823c95b337143518dc30c761bcc63986f91b8e07bc78d852c9593162c6e58dc50d4610846de85611eea0be417b8dc301da0da431d937d0de631cc27a86f90e0a371c6dd91411b6a107c6c381ef0a5906ee2b889ad0bca1cc20d9c0870afa10142ed81bb036600a495f9247117e44a43b4883101c22124647861d0c6622dc10180ef008e5262129cf2b04a52ae6a728f5105f12ad66d6945c953f15ac6964a73a47e334205ec40b017923c647f8dae91b700b4a5d48d18ba223c2388cd4f11a117ce2f988da8d030ef4340460f84521c420f0c4090c1d00e601c80c903c223fc6054a47846a4cea030c23700c11c3e2ba870e94033dfc5ec49a782ee433218bc757062d241ea299226870f0f8c1c3442b91fe10aa478c36519d123467eb87e4916b1444a0c485f87ba1d9c33f87428fc3300c14d47b186ca1b423a5cf4119f11c1e01f8f228d871dec2168cf08cf302ac3c143738c2226b41b945a794fe2bf428c8af689ab03a47d6885a89a7162406b8616891300bc7b4883b0f62215c005811c87ff0124016857d1a7a166c41894d11a4214fc62c8f290c5608ac97d924c87670d3c29f43638d5605947fd432f8db6144c82842fd842208240f941eb8ea234646834101956a2ae205ec243246d025e817833480b7009400689a719b2134a02cd3c90e0e33aa028c0bd21ca23fc58190e10abe01447d294cf00b6016413881011402321c90180bd28ba01447d281eb21c2157ca67805b00b223fc8728b0304e20404500803923c2) (ReplayFast.packedGroup 6 0x840a889579642415c4cf4021804229121f2c9e916460d5458a928f163100865918355162a27a44238987105222cc41188151056220454480d705420f94592876f128e25246038359161619fc1d38a2b164e2c84298903f264a144458f8caf161e065416f83750e7e00844ab93e2995f0f043768efd0e6128ae1aa8a2b1629301e03f8b1513d2261c415882111022a245158b271642267c81f932509b6144458f8fc320d63ccc58c4a2b93d241d4590484786aa2c541a68b2486ab2c941aa8a45069e2c8482b8a45164a32bc7218441089a10e4279844f1c76391c71e84b9108e359a1aacb23164227a4592835f047601fc9c58b1d09ba510443f88b310f622ec11990ab0efa2c9c9978a2b180e2c2c563881f06aa493c1228502995f0d4ca168b0a99573b8c5334ca9964e2c641d686011a29329601284a918f932861a5833f14950d16566834514712bf61d283a915f9327e1d383a514fd32669698bc099270e6c8b54c918c02417a09fc4cd1f3e04fa2dad30922a22bca0ddd0f10b6a06ea2d6cf55181a16b48ba89b305de34ca643cf7906ea06545544c859e5a334a63dca7f044e08944ed45339b9a1a946e4415582aa056c2994c6d824e36ea1b9c1191b75082e1058372987b082c61e41bb841606ea626c20b18991ae610586b880b7082c02d41f1841607c2601c20b180531ae1058cb88517082c1454c6384163b1a196c20b065926ae10589aa8653082c1944c4f84163bba622c20b2371296e1058a5a843f082c10f4c4384164e72085c20b021530b61059038983b082ca7c4c0d841651625fcc20b28d52fc61058f6497db082ca3b4beb841643fa0efc20b03bd2f8e10593e08d2f082c34b4bb984164c325dbc20b2051244e10589128bdf082c2f74b8b84164b8a2f8c20b0be12cae105929086f7082c1bd4abf841633fa4d3c20b134d0c5e10583169547082c6774a738416342a52ac20b18590036105800c8d6b082c35a4a5184162fb24e2c20b176d26c610589b08ff7082c3fd47e984161fa23efc20b0fbd1d8e1058762936b082c70d49af84163f6a2d0c20b0b4114e6105853889f3082c27c44b7896e40346428bb891ff012c29f41a9803e443c33981a908cd21961058865003e3b7246bc01317d5232e61d88d720563edc46588d786ba339c134944491973e0c815450f8416143a464c30518191e2e009878a886b0994123824508691f86105823719551e2e00f88c88ebf2a8c70e43278a320c9a3add4991fed1d5609b877909be4d5a320c01505da45a22d2c20b0b4a190413b41c18df21c6c38e871f1af235a40e08d5d0eaa1d6c3af82a5055235846118d548ebf35d46ae8d69038e29fc95581f88eb735e46ba8d6b038e3d8c0198f69106e21cc29084f5106a2294150875a8eab163438f8d69038235743bd86730c9a37820e0c71f1ad21c746ba871b0ef61d1c97587550b1a4d0ca2e81c1024e01449b58d550392110468d8d728eab1dec2c793430ea91d7675290a7281d1d5638e871b0df235ac6bc8f63082e20c441a885d114a1d543adcf4519a618246b78d610ba6028c23347559ae213d48df8d1d256e35923a6d0b31a410cc64b283310c150a6e887829a86ff082c4b782db06fd04260848dc88e5339b41888e4c8e2327247238de71c9638ec6c98e251c92380c11f859b080a00c47b4863d0bb6411a380c4ed096504260848dcc8de30c6c7ba46bd8eb242f2359d455157d12260e28488883b192c20e469582fe47822f2c025051a092a2c0c20b0b021af435985c70bca388c8144647a42e3d44817456da2d2429ca4e454b8a06512c951453b8d46373227dc571053e1bc45c5444784161f8221ac28727b90f961ec83df16290f8e147828d23790f8683b90550c3d0f5e01e8a5122aa041409592a30ac208dc8ad90e0870b0f7ca544331850e0e1410888ca863f166c3ae431d9d7e3fba163c0cf115d094e04485d92269086688a8c6a842712ec198420b84a611ec129945d01ae08643aa83e30e9a0f84395820b12ca0f4464f420b8432333412982c71932517406b8cc719761c0c1398cc10aee0a841388bf90416084c0d880c703ee307415880290c9e31ea10cc31d0432327c129945d07c6082c10983e101ae27149c38964863b11ec129421984a611ec6278253063a32d49208c9304321d6c21984691952135c63690890c6a32ba18ec2c7193209cc1388bf9259e30740148cc10e52331c2ba825328ba0ac463d82a123f632046a88c430df232ec0e2864e858f0b1c660831d04a60cf4627824d0896100218ec2c719820cf412983e507c2112c223939914910b1e62785b7067a094c126874d0eb60b1c8ef8276858f16dc19e8c4f049a0f941f0920704ed094e1638c9904a62fc460e8c9311fe0c72129c253189e0b1c64c8ca5063e2e645fc431f994a00c41298c4f058e32642cd83e507c201fc5248699223d0c761808c42858f09c462782530b3632942bc83e507c22fe40248c5923da14fa129c253198209cc64f82c7193248fc62242c7993e310c139830b1931094e1298c4319820b1c9208ccd061e09cc64c42c79926310c13983011931094e62788ff1982307493e8cc70b0e48fc649827319320c7487082b118f609d45fc804904a632942be84050bb60c7c150808700622f8c1c7875f06060f5c66680e30e2215b41638cba84a7)) (q (ReplayFast.packedGroup 6 0x350c23345419f7a29240c783c30046009c298ce4b1b720c244b08e248963063c0118fbd09622924308832d09ff13cc66b8e428963063c8338abe831f008c29587330a6e17a42e892a081ab344c11b818503e6084403c40239dbe3abc1e1838f0a56406ca0e8ab504ca09cc13884b100460cf47de81b101aa12346898ff10d8a13fc26d853102a20d647f18961031e51e490489c9124e3e6c7d094c7277e3ae49b883090092238c0718bd88a630d9c19d8f6f1d6513fea0e8fbd1dbe14ac1328eaf07862ad42468ff10046344c80d8271096245e41b3833b1ede3d4466b8e931c1a3a547328d9f11be3a3a06acedf1d5e0f0c2958be9203650741398ab51392099413884b100463ef401d8d0f08de1fbc7ab82d7264e15742b08531171613fc84883670676195c17d8f5101a914c605f93d51ba113fe0f28271138a010c00d84b505f63acca66937102a214fa0a5c0490b36052a258c4b10c2a3ba2258c4b10b9a171c35d852b185912c655a941d0ef612c41ad869900461be4138826512c253349b891a7189600b42a8859b117a37ea258c6ed2665008e01184ff0a6215042588be68a835074825854100463abc0f1821f02f614c40ec852b04ba123404e89b7001a09cc22a4541804613fc7de85408a63008c0bf8fbd0a6213fc2a0c03d1d7914c6011852b02fe507412e904b091a1deca4e872c89ff509419044b1a3ca17342e386bb03da30b2011c0231b5a412a256c1430fc109760f4825c890f16646f643498ee226f4271822f026a0d2433f8487095a21f4a0585110962279c7de8a7f023205a47a487c30cb6202c39792fd262112c6a058511063630bc2898a7f13c23e3ca2a89d8895b1dc4271822f12f9121e4ed877109c608bc4be887d13310fce95b864d0a06152c95183c3009e19c21f2c91326b61ad491943c99e9a483a1cfc1c910ad0dee0258e3c82af261c9b78bf6829f08dc80c8fb0815f08c4a11407980f201cc3f0406f970a2dec5be8b5123522cc202ec9f713da284450585192735008602e83e5148a01bc59180af0042053c47e8ac6829f0f94522805d067a02bc4858a890232049c4f4822b01620ec46dd83bd161e06543e881cb02ca3e5c43d9441164102be010877f00ba0cf48048a89164e2c8c59083e5148a00844f48ff50a32351c563887b12b63e5c1dc8c93161d01be1a58b1480bb2c84010806f162a0f94522805d09b613ac58e8137029e150405791c0829f136c010814f05722a220a7c51107ca291458e813713d2146428a8b27163e1bac9dc9095158e17cc05890ed161e0e7c3e2405d964200840378b150efe0f94522814f02ae2a2408c85d1150e2c741b0805c82af00840378b150efe1b540ab851100de2c5411c80211642053c4f483e5148a08ac1e283c9158e2c9c2898b1f1a9606945918601163212b457a8f91014e115c21281f30a1a515c917949d1bfa170c3a8848d06f611520abcb2100de2c544f48157071e0f141e48ac7164e413c5914157804201bc47a8b14829f1dd459140af85720082037cb2107e6053c03785f916323454591406f87ca29144f4822b07e60fac415888113324b044f483e5148a08ac1f983eb105622044cc88d3158e20843d98823015e008427585110ef214c41ec89e907ca29141158b1901a2440c7d48845014e055c5448795090e1f2c0378b1f084a13fc63a448793d21de458c80d1108a2a241f2820722f632a459140af93d20f94522822b07e60fac41588811332234c2888ac70a6220843d987d3104e202441183d907d2251c4a48b0f0eaa06c458c80d122063ea405380ab015e01940ab8795033206740078b1f10ea1f2c29093bb1e19053e1f28a4513d22c8411583f307d620ac41087d3104e202401080d7090e2c3c3aa8847163a1a240a78b270ef61b9c9e384f8829f0f9452289e9108e2c7406b822b07e60fac4158821104e20240638d370a22144c58f87cb029e344c58581130961211e1f28a4509be15ba3e5cd4b004227a42758d1100de405c2128b19091a115c63a4755961e0fa41f28a45004227a454481270eaa04644a28c93163a36ec58f851107a21baca1f865b182e2c645858b2317ee109497c448796420f9452283f3090e2a2409381191b760f041938b26890f0f9452289e9164208ac1f983eb1056208441387c7077e031c243851111a5121e1f28a45004227a40fc8f0d02261f2c58e84eb00de2c8c2128bf716310fce4f483e5148a08ac010838f07e620ac4408c25074a0e9c1d48ac715122c9c30a877b230e1bb40138ce11f12459c590864d0cae1b1c2888779157240fc985854287e73dfc59043e580420d945918021145e2c543bb83e509e201fc47d82450802121c126921716160cfc4a98b1d13d200845178b1504620fcc71e8e43104e12ec4078e41236612cc8158b0a890f50ac281902a87cb23440104355890e008a010cb2506aa2c541a68b23004227a41aa8957162900865918355162a00845638b21164a27a44cf84dd163a136c4c3882710121dbc1f286a314560e944234a2b93d208dc544884501a22c62423c07f282e4722010cb1913d22c8c5908021108e291411b8355162a2c9403f834d130e267c469928f104e136c28886a31012031ca15915d22f22c2c5878113184a305a423c9e916460d5458a8151164a0d444ab402186aa2c5459189e9108e) (q (ReplayFast.packedGroup 6 0x136026821d19f10ca61948bb88caf01fc7e1462386be049a2f9c7ab0f7e071460f44d5846613521d7c3af12390ab611f82ac88b300bc0e284588be320fc92a45ef824e37322f5c33d048a099c65b8a488b5f3a843528e9c812f3d6c21885af012d16b601186708b2723341268f6089cf1374a2042138b32084a021c30f184205740158043243a10cc6d582651b19010e6108063061e1a8c2db84db08aa16b4a06883b106e20cc3d1886d0f12139c25c8cf91fce010c2c984308b5b36a41328d8a8b5700f4a268023025516a606b90e4825b142c096889f1ba900e606380388b47523432593168b071dcc05744739c2e46f21a4c9e513ae0d244f1445988b21e9490743179a1a2712145c25b0ea500e60b881790ff623c401c8057136d0756335866913663d1a0d5c119074e36ea087c64d08e6037e0ea871f0e2e193406f87871aa5037e326913d0e4e037c392866b0e2e16ac18b89b3021e04b4a70828b06b64b3c90281ab27290c5e32685a883ab16ac2c7864d07820bec00f872729fe0bdc39286730b464b3c246410f821e3dbc0ea8dcf09690a2e32683791eb2007c6be40df8e4a193406f83c105f6005414540df8c9a1c94145801523a2004c0088727259e16ac24680230b06163c8c685eb047a113495a864d227a1c7c38b831703d617c42d689b304ee037c19445eb919619ca2c1d2050c9a0be400a85ea8997132c34b428b8b1e1c9c96785ab091a193438f87170b060be486f801f1a0e0a2a2c1c5ab259e1c9c246864d0ce6193489e87270e3e13ac259812d0b064ad42f5c3c11fd516ae220871f0c9a16ac17b87170b1a17ac3c386728bd7110c32685ab05ee163438f8023136621943398a5d187608f22e3ca2d069a288a2d5c3c128b916a62e891128b471c7c9444583803e119c944855f035115b626d94688aa73c84a2041a18022006400d81f1245d036e6508f1c8047036c01181a10e461c948728dda8a9705bc3a94155a8f205521c2d479070914dea3c885e8a6351e48bf452ba8f22f620d9d47903651346a3c884087c351e47dc43cba8f2464a1e1d4791e850ceea3c890281e351e40784337a8f2204a169d47923ad0aeea3c87da840751e4101429fa8f21e52149d4790fb10976a3c8742849351e446e420da8f222420f9d479111907ae38f871709f1068629581a101b6008c955858f156a463412590e900221c7c38b87e903ba0a2c27c86730d0e1a247ee41a183d6168c011858301b61d243ab81a1036214ac96481f3088610ec22685d1091a17c47f885710c96134466b8e931b3e39948cd8e0c83d7008c0f592cf26b907ae0f5852b0046163c06d90e50ea21d243ab81a11f7a06c49648d1325ce3fac55a85a504ee00440098015059e4ad419b89af0c461b0c52490fc83d7036c0118feb0a5608349648023002a4ad400987490eae068406d8fbd21ca2ad41328d13091a0cec2f881eb06ce388c8ed841d0b5645b2106c52b00464b3c7e741f38046036c95541a18046036c955852b046e036c01190e5156a43a403c81f3267e1c7c1b281a1221e4e5463541dd8b422faa0c7cf0500a233520a3d0770056052a06dc0db004e008c7de8147031e00f42c7910f03f63af20c7c0db004e099406d81470046009ca4e86690cd618541e5826f00a2461c1618d7d0bde29cc14f87151249051e0638ee681b7185411b8dad079614ac0639419278e4574161848d023e04843af922880475074295818f01b6008c7de8147041a1ccc2a083c312c24abc524807914921fbc0f281dd0aba1f7c03f8d1e841b036c0c78249028e008c7de820d0e421c64901910b221a258403c80110b4a4abc1318401149108360c7858b0fde07e20a3c18f01b6051ca2e820d049343dc1e18d4503f108360c781470b16036c0118fbd2406442c886807903f2344c00880150e42092417d856b271a09a42d48ea504190926a538ea5255d08360118079036238ec7258d931b724abc6b3857f131a3dbc32988311c82390c42e8bef09e5051e0c780db00463ef4399901b0a822ad41e18297041a1fbc8248561028e38ec7228e4b1b72391c1848e251ede3904237863b07c238fa0a3c147214e3a920a3c2fb028e3a945139006841b06c403c819f9d4a43f20c7c0db00463ef493d87332036150412e83c3156a438412482970ac24bb42b690e10aba161c0f181d90fbe347c03f8a490e21036e06d818f046e14ac1e5824511de1d7c0cf811f03e9036e149818f0a56008c15d8be9041a036c16b420d8046063c295829305761ccc7f882d300f208dc1069118896301fc9ed42d383d251742464293831e08dc29581a321ee0f0c149853703ea3c044db42bb857612c415d818f046e14ac3ab87490ea223bc29881e903b2047c0908ea905a611b461f45318a56063c011920300f308dc0f98d13042201e480944b1831e008c68280db85b2096c10b80db00fe50ca15dc18f046e14ac2f582bb232e421493d81f2831f14ac0118027031e1d245f4862311de14dc25890c5268e49ec88c44b18046063c25885d11e2d12c60118027031e3ef4524852b0e9214dc4778be924fa14c20c7c023004e12c40c745378dda154a258c52b004644b412c901b0a6e0f0c682418f8a56008c258818f0a831dec8a7418f8962063c1e1854103d214ac011802728ba12347f882d901b64384124855f23c2) (ReplayFast.packedGroup 6 0x5fc11b94d5018e099416181f700c206942198ec8817300e40b7811f024208dc4c1854b05161af204ec039043e07640bd817f021608dc05c809d136e003438840b980720d94011867104ca07b41ac81e907ae49f40bd817f0216044c0a8848d28ba3bc421982a1004606c405c81f104be06846b98d751af21a8c64541a1a30a068212fcdf71aee01240d041f185420e3c4278d8f22ee36646c882410bb61c0c31e8da3080e15dc61941a1805241c4949806c8173369c6bd8e151cf6021c01480b9252648d202bc93d1cd900e608f8121046e00e49278057130652d47c581ed03d20eec3a482d91fe23bc4885848c80af015c01c924f0216047c090823700a24384a2e855d0abe097c0ec83bb034207c414c807f20a63e4c79d80a484bf471c01c40578072015ca5a41d78d1e0ce202bc057023e00e492783bb21c215844084057807208dc92781d902fa042c870855d03ad00e601c810b00ae13c43d88121023e53843af90e480af08dc085803904be10a402787b1256e40ac02b93d284bf13c401c41d78fbe09da02bc7df1de6098a01cc03901ae49ea01cc1d712be015c0118671088200e47248e5b061a3a8201cc039024208dc0f681d91362123452a941083af255c03f810b024208dc0c5845503ae11a423d8c3f1de23c3202bc95f049a01fc11b825f00ae126ca15818b1f26390c0978f130a3e08cc2568baf16f62ce4496867f064912b626e8b83095a2d0228fcb7f167a2eac11884ada4ca231224dc05700fe136c24d8237177a2dfc505938b2785126e26d805704be01fc11b856f13fe2e0c119866327161e7c5bd405780462e140118bbf00fe008c11b805709b63e4c40c405784be257c72184ad1c8600e4090823700ae147c5ac85110935147e1c790dc895b08dc0b8895f004619c409089b10fc21d64a31831c8657008c5e2425f8046097c5e2834d1709097e4af940f00fe3c2c26d802304be254c1958b8307524f7a195c34d16ee136c12c824d004227fc9b490ef10f1097e1958ddd004601fc4af824d281e3c2c12c825f189e26dc0408121095a02740658671046e4e2c28f8ba7171e2ca467983a90eda3e7441194268a3f2e441a6897b12f22c5c5bc8b870cfa147c2ff8b8c8a3f147c26d8621119a03643fe88010db61b64461882121b21ab2195c32b069a2ef24c3c0290c9d255e03f82372716255a4afc07f021609da4abc07f021640bc13b48db97762e749478b7e8217042c1af924f1605042e13989570242110c2e8807f089a50ac2e481b11f86075c46d8b0301ae042c158940f21f9042e0118781046e414c08581211f86047c0f88151247a52da4abc12100fe113408f823704e63f0c0f88b0304d21e2a4a9c77922dd2526012825b1c390ca619482f8928f049c64a8dbb193e276c1d889ce928b0d9456b442d8ef610b246ec56111b9217e1cd885e924b0ed44af414d829a4e4248ec02d29a1027e2bb809e85cf08fc17349038d1a2a7a10ec777043923d608785048c83007c32048f1965615c2030cf0d00c1082e306820a8c9f0a9c32745e7854a179a268c62b09a123be1f48a0091c71dec608432d8c220cb210fc177043d23762b5864d211507fe8138d4704023f8443d41cda0b6440a0b4c87d10f61f1c7cb816903fe07321dbc3b7045214643008c910e7e353246dc23728561f7a468c2790ded1fe650b8d9e8f8b0d9433842af875a0aba3d4c3cf00460f320ebc0c7017e31fc11b81d70f5207c2390c5790f891a3e80f868f25d91c66516834b15411b867248d671c7638fc2ec92688d731dec38b842d8cd610b233dc023024d185e3bd906709f11606093802328d910a62ae85670d0e2f4217dce3f2442380a151d25f0dc1040633d8886816723446c990a50bf20a841518e031c8a162c87080871b7200bc0e2847d1c76160446d8e4b255e2634418883b106e20cc125910d109220f43d688ad0f12005405986b90e324d6c54b941f0c2e1134236913d05f60be42e991270e760da42148285049a1d943c087f921ce040238cc7190e421694236860d269238fc90a8e408d7338ec2bf86990d721be438c87210cce169431b934a8d731a642fc82a1152e185c35c82fb05f2174c723836924ee0a142e08c1329f9236e2c5891323f21c949ad86b48b0338ec150858b21c236e472188db23f24b9c2c08d671c8e15e432948db9c760a842c590e11b72392c2bf910d0ca6359a468c4812149232e016857d1829224620482528bdf4c7c2f7488d95f62bdc566942d147121d623d845490cb1dcc3b78ae8873b1b7416f839d06e9217e0ca9156908f395471c86ab1cb11f6e3ed940c908300dc01e8188907f19340878674902700a4a89878302a21e9496a4253805215d4129480b8b1a4d0a34ac03d0d2916ae083864b0b551feea5986708fb720ec3d188da8fb3163c61e4129825604a43e8c023253518963128d3c8f97163c8c147c5a97e447489b47c380ea01ec628462d8eea150c82e862c8f7f049c6138db88f2b291c1168a9c8ecf4c7c0938db88eab182c883475391a628d23a1c2c504351cb6031827681e303c43c1467b8cf61b6432e876703e6449231cc6390ec11c8e10b82070ce2008c62147158366466a358c7730d62316c4d0471188d2115236ac2b121c91b169908c6c8d8713c456b46bb8e06371a34bcd13200d08763b9876d17bd)))) (q (q (ReplayFast.packedGroup 6 0x1d4089807d11f629a203ec079264101ee5dd8079155a283402d81ff15f101d602d807500f22ab457c8a0d03fe2eea03acbc317762f043b8805b15f201e455683b1141a02c403a8b810e36428203ac0790efa42ac53481271fb20d3ca1680751b71016e02d8b8100fa2f0403d8bc3296616c45dd835314d250b459f407b80fa1be40d2805b170201e4556807b296901f602d8b8100f22ab447e895b178601ee5dd83b925ee2d7a02dc07b00b60d2c534407b80b6082c19e84f1128a0cfc59f8c3b11ba513202dc05b175a01ec5e0807d105622045dd84dd094d01ee03d836500b62eb45068079155a08941d380e511f613c461d8ad70cae3c4459f8659027a2d7c5f283ea80f7050403d8bc0828329a402d8bad00f225c4556405b80b605040a286f9034b01e464c8671024e3f646e6414582822f0403e88230ee6016c53483d907d20a845068079155a08944ca89971786051476f81271fb20d9c1d3871b0d8a0f045af8195220a0a7c05480ad026204cc3c18831114210643038f371bbd051603c87388283016c03dc07900f62f0c39c8a6900f22ab41ad81271fb22cfc1d382271b760f045af407b8df2039202dc05b00f603965dd8bc300f20c9c556407b86ca13bc2e8914880b7283403c8aad044a2f043b9807d105622043d9882100b608145dd84ed02822ed4193854517861444375850d01ca01ea0a0c1451775016e5e0807d105601e455681411776016c1938bc280b72f043b98881177613b441087b3141a01e45568225028a2ed42a285110c2a039403d803d00b50516440807906a22ab20a0c14509da4ac203ec77300f24db455640798e6e283403e8a69177608cc03c851100721dac2a2887910f621fc40a88bb1e3e06945c0810b15f2149c0a08bb517f62d7c1d091cf21260a9c0d6d103173d069603e8a690072069447d8bc0834b283403e8a69177608cc03c85110ed6434c2a2407d9776054403e802302920ae45e081a5193219c41a78e4a834b0ae45e08a0d0456008c5e184d910fa1dac1a9897d167d052696e854b261501f65c0834b0ef228345cf80d1045605440118bc3075246543eb91cd21ba20ac28885131782136c9858821176a17440a4807d1a96134c0578923014e018c246845508ae109463a41419776008c5e1876b00f2144450680a727aa077c06580c58466257203cc141170200e41af80c500f105065dd8779007208dc506802302822ed45cf81a5267e03440fa80a7071e42820a0cbc307d2283411991b70a2621e443d8885102a22ec41683f115f24574a148b5f118a4514475407586a62cfa02dcbbb091a01d45e18ce5046e02fc0d294570952016a03ac1450dd6264c9319095035a081403a842f1bae155426b8f3d203501ee5068b9f01a2051422b84610926472c212802109ae48340a0807b0b9e11520a0c14509ae1d3c2318141194903965068b9f01a240940a2842308423aac6ea8aad212a329428c830d085e2f0c23080e4894f26645dd420b869a2f02072c52524c6129c8128993041e1bac26b87470eae082c39581dd21ea123422a80a700c60392191ca69141a08cc0b387c91e3e0c8a062c0c5017e12c23a2c19516bd1ce60938fd91b71152e2e88361201d05262a58a69045e01f42c680231786144c5da8d110ce901f656b833d06c22e042e88023178623144158821110228341d486cb236e1f5c5da85112652052484a8b9f08ae01f40688493084a1c4239bc02317850c8e5068fa9173d089e0ca834b044e0e9c09a82df06460fbc39b8739121a217a38dc0d1173d1c4e01c90068e0f1cdc39f86328db30124a8943cd8e76421c1e646bd804644e22e1c5c300721c1a356c6a318250dce1da83728c1f183c4dd909c885b1c4c216468f8ef647944724685824e32546dc46598782400a2a5c07f0a95195601c8f4a8bbb3b7c06b910d01ae17742c5907a8bbb035c2c590e10bb917be8d585ee8bbb02ec1b841a18efe06822d4c74507f5035601c80d48a9700e45fa45438ba2035c9198a8504e64a742d485430eae2da4326875d1429150e2e880d724661c6c5f5400d801a10c223ac03908e907fe28c81fe8a3f080c40e4351844e14548fa41cb86a22dda075c777046202c47d783ab01d6211441593df00c608043e984db0396044c0c444ad8d0a196224dc61b0eea4582239c03d07af140c01c92a2873318ec17343558072521219cc03911f50c96227832504e209d44bb8445087a39b473d859918950c9613a8e9e85134314144847283d31d3c3a281e8861b108c4819016853318749f9428b9416274428a8a0884bf237424c421f9f3224420fbc22f0a863e6464941f181ae51720f4c58b176d076e53c933d147d068667a86d2830b233489182c882f7141c764414f96ae4f5c5cb41219c424ef46848ac5019e177478f887f105240f461c8ae6823f13748cc901d1815042e1af924e81870c446db40b99192430a04ec8c92175018601c8237030a053c0618cde807300e403083550172517401c8365004619c405c811f024205bc03081db23e602741af817b06b205fc085823708aa2f8c32a81e88173047c090803902de01840ed91f3013a05ec0bf810b046e53cc1618be310e9018604e803906be0d9411b802300c202e40d080510ce23fcc4d581e987323bdc8d58e5c83433b7c01c40b98172018601c809d02f6) (ReplayFast.packedGroup 6 0xfc281902b02ea08ec104840104c60b644dc82b10cd212dc4b28e5685cb04cc0bc817715ad04ce1b284f1026611140c44133826600fc19c8762826713c42229052826304c4099879085130914123825905110abe0ca8202850732ac4698c2684f7049c6558db884a32bb41a58a40849f2c1c2718b08844f3eac90b420b86a63c3a0fbc30f1d3507d620d88bf1aad077e9c2862e83ab4c6c4908b1283a71ddc4328aea824b04949c1950509e506b66ea8c7c834b059453d419b8b3e1bfc37d83c2833300f465341939e56323a0b5d39314ba48120b3c0cf1e7d0556957830f00e70c0c6db40198022006400d807320a637620a4c8f528ca14120a2c95105ad05062e3834f0e31046e339910f0c96318a072c4dd126501d62828c3500e9037e375947a813319241c4408595ca2baa03ec09928e101d69bc8a48809f03d422c40038006008c0274003809e0ce4533807500ba2dfc0018397177e013c0d88b5d1416016c03e8af70c0223cc5ce407d8542263c4c8807d1236208c40a882b0f661b7411891d301d200a403280df05ca204c3ad808506ed037e8dd932d03321d6a03ac05d16fe282c0018b5d177e246c411881510561ecc1cb804f036208c44c8805b00ea0f3c15080c701be046c08a80e5061246ec996820123a603a4032875a81cb0d2c48d88251176209c40486dd0eee1c342888d13062a0b7416f8b3d06b6529a06fc34b1236209c4048db906260b7c1ad8b3c80eb246c41288bb1046205436e82311b7601d49398bb30eee149ca0c81f915ee029c30082ae80eb1ddc34f870d116a2bda027c00316ba01745bf805b15560e54411881501be2efc1e8804f00ea299a06fc05b00ba2dfc0018b5d15562a4c1ca88271012208c40a80df17a62bdc0728b3d02820b748158a67024e0d2c08c835b1b7105065558a0b00b601740018b5d1526037c5e98af70c2a1dec5bf8395104e20244158823102a20a445980e5167a02a44108195131e26441ba8f790dae1cfc36f86e31766408c0ea8b9d16364264383857521b103960ca833f073a0b7c8ac8bbf17661dec30a92952045037e5bf8a0b10ce2e72027c1951e320e7416e902b1679000e001815100b601745bf877714160d2c4c488291166037c01080cf009e2bdc072802311c22efa072c77714162114555404f80ba016c5058b7f0eee000c0a8834b1312208c7ce80df00423efc13c890710561f4c0728aab024e04646dc8dbb07822efc4928bb30dee0d6c16e805b00ba2dfc3bb815106962624413880f167a451c02740e581ae016c505805d16fe1ddc0018151069626244118f9d01be00847df8279077e435206fc05d16fe037c1d283a7244e2bdc77a8aaa81bf016c02e8b7f0eee282c0018151069626244158821104608c41ec898f13221a6406f813711b62e7430d88f310ce03444918bf7092a109c2ba808900520a7c9258893107a1e0c0cd946081bf000c027c05b00ba2dfc3bb8a0b02a2262441588210d32236c5ce88f312462fdc2ba894e8007282c02e805b00060084027807d81a22e72027cb7f0462016c533804f15560e9c840882b10421ecc3bb8699214203a4056807d167a0cfc46d8b9d11e6061c5fb407da886299a001ca67009e2aac1b48b7f0eee282c11886990c3a033c42283a7211a420447b882b104615d43d98f9d000621dc03cc31f1199000e11888f70aea033c30e8777067e460483f8c710bb6094412780030b7d017602e83e9145e296415c860f00b6152c03c807d154e48aca2088791f3a21f4407877507d229641b080df151a0d0498a91b300c6039203eca2f05720fa452c860f00ba152c03c8127023201f2072c24d0801037e89f8f610042093430e88cc80fb016c1b08db907d2296434c807d004244fc58080e509be510443e87c702ce019c6e2844d087211046e48dbf286e36f203ecdb90eea0fa452c869907be187406780df100222dc4668fbf00fa18c442d85db0aea166c07284df208224cc0c98195050616fc3c487ec81cb0d0459c40df819e22043d9944102ca03a203ec0e50c3a1dfc466824d11aa100c10383fd01be01f441f40e58ba22ffa03ec4030b9a08545ff4079824e0fa452c805b155604641b08db906822cf489f80210c3a164c0938aab07d2296408c83611b720d0459e913f0042033c1ef868b175604dc3bf8801040606540cb8b5d176619047bb85d117fe476c856890f0bda227c313405d87d228bc52c82b90c1e1a6402d8a0b13a21dd403e8a110a32049c64a80791b7603945038141077227dc02e81f706ae136c7d3414180b60ae450589d100fa28441db89dc81cb14643ba83e914b204dc26f81f7185e27dc43e887b07721f1c4318f97117627740b381d302d642bc30080290e7a1cfc332862d1592131a03ec07d077a0ae44e88a2f024e32546dd83b111fa277203ec2b9145e0394010913f00f9039615c8a2f058a27dc4e88127192a0e6c6dd83c713ba09ec1e382971b6901f61f48a5913da0d041b0868480f704645584079876a274203ac12706e5016e5068bbb00f22ab402d8af9016201d45c087790756509c41587b3035901d603d8bc3177601d403c8aad141a016c57c80b1044a0d8403e894314d2039401083df019e152c0a48bad026e1ce409383b1064636ec0aa83bd0e8903964a1807506c201e439c894314d244fc1a08b3e80fb)) (q (ReplayFast.packedGroup 6 0xcb430c906283ff005c26d85f90452075402d89210c1a3b7c50280b11266364c010844d0852072a0efc77d1fc9075606b89dd01ae2bdc00b802301ae29fc1128af909b617e44908aee83930e3c1974017802e11f406b84851dbe17e402d81d515ae07fc2db843b08a218bc45b8881085a17741a38ae314fe31ec57b81df03923ed21a3c62f117220b445b888117a612f43ba8a470a8e13742178a99154e50e46948346885f3ebc05889fe885b365c6c98d9f1b4e36646aa857f02ca23fa0ffc977141e2abc5de8afb03fe02c46cb8d9f1b4640b46d341d581ae07549198725002e162c24284811dbe10b48c690e5149910b687294a283ab035c4898edf0a86538430b9278802f035c01192791dbe120406b848508ea008c2ee8e2100b6162c2fc8ad70bd20e3c21682fd002e008414c8b7f26fe0752216cedf0902121423a8ad724fa17a2214cedf0c2210b467844278c9230aa210c68925e21b9c275820f287e14342d14419831a1064748943d1be510667588c4b0b36357c0ae8db2880300f45f843fd831200fc22a43f5983a0b445284287850e40ca1f8c78b11ce0914481429387be033c14943eb84760d7c03f8f9287b308c44e941bb9f9e06ea1e7cc27030636ea1c6cdc90a7637121bbcd751aa235ca194ca8f15821acc54a42fba30a01b217cc57d03e9072e5d081cb14c10abe1ed82ae85db00cc08e87bd106e41dc7d98e9c855b02fc6e9423d85620dda0fec4451b7637a472c8e391caa393401987208203106c41880310af2101412082a7276a27042dc810083ef022490781b10bb220c441a883d114a117c81d84f50985079625c8fdc81b3101463b40c99ad205442db8575031214fc0048007101a038c018841b10661e2471c8e55108e153442194670a9e165c06482a10c02439465e8e5c819318ac72a8c9d083620dc43688ad10761eb4418885d0062435c95f80c909d231cc26888791ef903260898e5d0faa16ac2528e5281273b7c94e407da59e00ec15e80510fde158405f82652092480c7ab80c9234a01f47d280930906079449a82f901b20ca20f2cf571f92032404991a506be0fd41b0835306520dc425a93191b86469c9ff91d51b9a372c1568dc081b30d6411e4081857a41243f780bf03ee0d4c2b0920300a24b3c0408e9f1b920a1418481ef1c66469417c4081817e0af40fb835301b21be413282710fde15849019049259e51744e48051007607940d880c9234a01f41e9808105f20da41769361080a105c4188849107a49140fe863d061236cc6da859b0ec107f66b28e2d1c023794921891d1f8e07f490842ed9b9a39b46bd8e151bf638dc0199077080a012412093ee83cb02fc15e826504e20cf49019049259e51744e4805109060adc176823f0b3637347368d7b18b241dc93781e510610bb6132945d24060adc2cd82ed0cc6312a176c2ed1cd507de37c82bd017e0994138920320924b3ca2e89c900a20f544fa81b1050a0adc0fb8e6b05ef39b4176c7031ccd0ade6fc8dfb0e0637d2142ce9d1d3e1c0c74b41f7847e105c41c8831080a0cf42cd926f1896079432e87dd0bf6372c6bc8033029507962028dcd1d4235ec6658653020318a408041a7a99a105c06fc02d0295036615e80bf04ca09c43f7855f24064124967945d1392014401d896b06ee0adca0294cd27fe1c0c6e68e9f1cda051c6fd40bf80a202fc6dc82bd0fde15842af945d2092480c01d92cf1c92392c71d803301b225ac70180df00fa38fc7d98831106e20cc41e88ad0f12484427a81a70df214b4a1841a79c761014723870f205a23a472185b90ec203f422784390c7a39040b1845b1c49037e7018e3b1c9639246dc802303de0eeca1883091c4a270417b90c5279d036605f82bd28ba38ec2028051259e392c9018e492092391c6dc89c90076037c6b388bf061220c441b88331c4a22b43c483771c06176c06c81ef2862391447486030b72042632f876081b3480c05f8e4900760af402892cf28ba41243d4836901be38ec6dc8e4b1ace0c2471283771c06176c4e488bf10661e2441b88ad106220f44248b0d049a00cc2028e4707aa032403e86f901020bec38788e9050a18ac34d85b90c72036206fc0bf057a517471d92cf1c96480c8248e47090650c4816844f1c8502fe96782bd00a202fc3f79049089e04241878324817f0af4824803b1eae014496780df017e01f424183d51f92017425b81f707b102fe05f92cf057a00ec028920301be2c347ab81e514aa4f6c01281a705720eec176896125e628cca0283178c022d0c1a18bc485db09644d48316834f00ec15e80df161a3d5c3d483c304b226a4176821b034e0e3206fc2bd0fde1584a2e9049240600ec02892cf0046032403e8fa50046037c8d289c90906150425a83d9061e0f3c73643d98a6603e46e343cf80663da4418883d061e38547428c5324210f0e6508a5906822cc21d5c23f112104062fd8100874315e41cbc471001214fa027d473009d0e2604480f5224248621bec1650a510dde8a0824a86eb38d46c882a71c010d5e65e8601199d0c9e8878c6a86475274287430d80721a5a172c039267d098e2cc859b1bfd069e1be83ce826700cc8d6403f807e04cc11b82e50256140c2c6817902ee110c7e9842904c61bd436a81a684c743940bb81790852538423d858d040a170c09682371ebe) (q (ReplayFast.packedGroup 6 0x172c94241cd8ae20bbc9bc4197839a2fda0c1ca2514ce299452c85151a6d05d69ef800282db008c0b680351dbe0c848f28be7067a0d841b2877b19c21bb426d826508721274123805b00060d444cf894682db00d400b868e81d335ec1888d5c806b19ac011877b00ba098407480350e4e05b41458a9903060ec4147936282db00d4393851104c21dec07484f900ba1ad434486870b4229cc3c38669004605b40ba94a30f7e1f5c13d41758d0e1a240b68e430d32049c1db90051ebe05447518eb710d2536c75a416d878611ec0b68f5f00fe3f720b6c8fb078500d633582610ef603a427c805d0d6a005c344868714e61e1c33480230e620e3c0b683c311f60f0c08990051ebe00d40ba833f167a2cec1358a8c82eb07a44ff8a9916622dec5be835d07ba04f40cb87cd053e03445bb416d80ba098407486b5002e1dec398810f071e008c33584f90d121a1c53987870cd2196c72182ab070e044c8028f5f006a05b45be8b311eba2d441e090e082db19ac13080e914e61ad43bd84f90d0e008c02e87870d12005c398810f1c860aac1c38669200a3d7c01a85a102da3b547538ecf01fe191403f8d7f0426536c76240358a1606b401a8fc282db008c1c38f5f00ba09843bd80e90f0e29cc27c86890d6a005c398810f1c860aac34385a1066a000c01f8fdd046a05d43e1816d078241642158ec8870f008c02e82610ef603a43c38a7309f21a2435a80170e62043c72194a305550cd65d58ba90a2a2a9a155c38f024e1efc13d8685245636e442c811908a2209c415882514c6203c3e987f5271e0cd41e08a39111e02c453288d105550a2e1c8828f193d04e61e187be81d319ac334801704c21dec09c85110e620e3c02e89b300b6008430c87570046196c37c81e900061dd41c3828b14be0a6447b89d11056208c2ba80cf23a61ecc7ce80e9130e0b22145c38f27be136c2888515210641bc846882b104616dc2ba88211f3a2f441d2828b140a472c87584570f4e0a841e643a5867a420c4138809019e474c0e28318870f19a4335805b000604e4288805d1366008400b80230df227fca008b770f6a41cc5fb8457084a10844f7413980ba19a433589b300b6008430c80230d321be409c838703d2000c88880a10f6a4a2c82f90a916ee41cc5fb85750bb2492c85f8608870f04e402e802313a22a6469b8aaa827319a4335805b1366008402e8023071e0e1c4e8891712322a6411883910eee0e9455581390a890e1e1c7805d0cd219ac4d9805b0042008c1d383b112e6060c4ba89ff07d2000a147c78709f20e1c1478cf487d304e47be42618dda01740118261079f0e440c1435d96fe2df44418a9884c3017401181e904c22054411881d11021bac02d8003210227fca00903e84c31bac376871700ba008c1f486ed0e2e008c1ae826106a3049c1e7426180460d740938a470cd626b437586ed0e2e1b5c3a787790722098419e83ef21ba20ac440845906a206ac532445980461b9c9154261824e36ec19a8c8708b20984228d37514950cd652981191521098616e826106690d7637586ed0dae008c22d835d08a1116e0c18b5116fa11647bc8ed316610fa65bf8bb316ba2a4c55591591ef22cf416e902b024e06ac533435d87d2008c0f486eb0dda1b5c19e835d00b6000c9f2882b1046220440a83e903d20e443ba85450eea116c22c8b3b0a2a2a3222dca91264a2d6a22cc85f22b22aa2228c66b135a1d3c3bd84f10b8a1b4a11ac4df0972114422c8017222214443bd8731046a1de452f882b104219a40118a250a2a29947fe845708c2298435c91cb0041116600b8451222214443bd8731021e12e411a877914be209c40780232056117c28a845916b6116c59d44598cd211647fe445f95222a3422dc33f271d11663bd866b08c233d49a084f888a3008c1c8c391074e2a421a5c391074e0d2c510411f8ee2047a217d20d09550036108800c83ab075459a43eb89da0faa216c6bf2905027632d809c81373b7c04d4429802e3e0220ac4150e99094e11f825287cb01fc2f541a9835219c21ecc57517c1088e016852a82d3088c0b443b7820a1b221d6c02f0be50e8626584f886630e3c1984355803e13ea1a3cd1720f90cbe9ea8354865b00e40c4422f86b60a22116c0872a2507fe2a988ae83d308b452383d90f29079e898942124350756240872e8393247ca2040eb90d63a446e283a11ae5005e00b843900b603ac00b84db01ae17e40ea81e9039107564ee8af716d62bba0e4c0eb03aa12042368017089e1134242805b25d207c426d8edf0bf2079c0e48bbf17a62e745de9329061a186ca248bb309e622cc36d8a830a6e2cf20e4c48100b63b7c2fc81ff039208bc119822914b20c344e841c98bf2016c0ff846d1dbe24845d18b77076e2a949948fed03922e6a0ffc23527be24841d68ba283ab035c075848108da005c226805b03aa2a5c26d8edf0bf213c4275805d000630ac7108ffd12422e6c5d18aef129a2dda0eac58907c903ae07581f103aa008c00b8485089a113c21c8bd303cf17e46cb8da31aaa079c6cc40eb804603ac0ff8a47002e136c2fc805b12422a920ffcedf0902008c00b929d0e5e077c02e8a2509fa12bc27940eb890a08a476f81d5002e136c2fc805b124207fc0ef8a0501d62dda0ffc01700b608a426d8edf0bf207fca32805d09e6) (ReplayFast.packedGroup 6 0x6ae2198e7a82fb048c1c68977002e023462a91a7017205f41c78e951c6e1aa40d58d3904e2517475c8d7b056200a4024815d0b7a385467c86290f3221247949251249a0db419b41ab9d2a4dc41388d7b032f0124460417d86121a8c71741239be62b646fd410d935a3e12061cc211bd102e686180b9018638da073c9a90665030623780c708fe0434160808d01ce0acc01d82bd00a20a8405384830182048c37c816d21e204940be81c71cce383c019922282fb016c55589d1154a065c068842503fe136c14541259b7a36d42be85ba824708540918709096e2ac493a81c727f22d8a091ce671c1e0dac73f8dc700661fac7d9410d88fe0b0404682bd056638142ed80511b760a84726857d00663ecc0638831106a20f445286090df2043472b84b709ea48442378e50821b14b423c84f524223942073c2bd0582048c16082bd01ce120c02c40e780b64ba4063810d05660af40538ab114222efc112812501ce031478f84b7105249d45b18395296a2e12092ca1101a22e8a086c0c705820af4159812300b6029c241805914da2844092805d178a2efc27181ff019e0434010412585820af4091848300b229b4558805103562e12091c4830e6504364aa8265261d041692791c7024902360828d7904ce04146bc8445011a01446d28e6b006209c47248df9021a3a4c0be84531d3a46b434c85af21ca163c6268f25293a0f92086cdf9020a35e4222808d00a23694735803104e2392439082751d3904160f28227020a026c1ae8e48820b0234113858f21ca07940828699021a3a7409182651c921aac7498671189a52cc3ae4227820a043474e8ea10b5e1a8c7248e930882099409141e588e60232091c10d1bf202340288da51d3a39ac859825524850416046810508e638d2082c1051d4207941818e48820b043474e81231cd607947248b991bf234f4419878923ce39e402f808d00a23694014911f0a9e20c4424803d0b1e089c36a8e5b05fe38d408285e5256d089e04690e5054201446d28e13010e0a047ef82c506d2089a0f2c1231cd602340288da50052043474e8265235a37e2091c08d00a236940868e9d03ca3924132809b1bf23a842208e93024630da0f2c08d08e638d40f2835d888202342c890e1067a00f40868e9306a219c488787232966425ca0743518b860cf4098803f28da19d4a4e81fb034251d48b480da83cb0c0c7504159867a1cb4086c4430b6e10ec1a88e78811b043404682731d3902361c3835d21660e447358405021a372c6bc802b206e20c479483a504ca37e411f8049235a493492b8255238a0c6c16280cf1b4a05640f2821b07961e0c0468e12874b372ca01865b06ba42cc1c88e6b1b9640dc41d87a310623ca41c38405021a0cf46bc802b198a0e946fc823f009246b448e924d24ae095467c806d0ede0c6c33f82c5019e36940a9815903ca1abc10d8783118e384c0468202874b09940864387821a09941ae90b3072239ac6bc92431bf10d760868dcb072235e4139809b04ca3a747508c611bf1079607a80f31d163dd471a410d821a3a4c6e583911af239240ad802b08820e1c41d87a3246a10e473c410d8722079413b83911af2372c724802b03ca37e4a5d87a310760d7408684371cf107960868e791c920e941348dcb1cd60e446bc85b300be136c0ad802b1d3a1aac0f2886a874b043473c84371c923a7435583911af2136c0c48dcb02b629ac3688131042a0e92086c10d1d3a0e446bc804b1b9633e43cc8785074e3dcc1348df8874f12e425d8e8b1c92372c25983a5860238d2086c42509b6372c1c88d791c92056c01585b706c648d490e857321661e64750878523d6525425c8e8b0c96476c844847b0e22043428689ef1fa619b21c8c4451b960e447498e6b074a09c472443a5806609d474e872104ce37e21c8c4491cd6372c2298e9d216609c41338e491bf210fc73c83910fce20e41c343918b3600cc47c8f6910661e241a18fe6870f39ac6e58033089a3a748598f6886bb20bc73543519d3a0d442268e9286a339ac01683511d4215fc7b4883b0f4652f41398e4886a3012c0168273089a39247498165297a14fc3cc87a30a921e1441d91e9105e12ec6e585ab1d15048e6fc8da504aa11a4741847b1d3216dc031827701363a8409188930d5a3172091c57728ba0a8402080890812166c0148049047e1e0c07683510b7e226c3d087ab00da483c0a881b1038a048c6e543518d46317212ac59b01c2038c0148049047e33148598e6b080a447c45f94d10a7e1dbc4188f29249a095409a91d9116222dc4078203262203ec92e433fa2e22f5a19dc7e9064e05b4a2643359d2239946b9891d1be50c8e2648f508643166c243408595da198c04242ef86ce292472142eb85624592109c03504250aae31090b128260b2211ac36504690a5e1ea860b1ad1049644a83fb0e8e04920f1c1e306450a3e0f4832d1c4109ee13d8e3a85174d1468d427b888a359a135c37905ea0a5c89f87a884c3346c1cd83a716a104c601a86d080cf187406783df0466468c0e48933263652bc0ff8879110a01940338f9d1f7e23342ed8087026206168c581851fed04c619d829f249a04c43f34185819e06120c8c04904c106160ca8191030909862ed8087005201b4a8987990f3a212444385e705d641a211ac0350d85084e00b816d287e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bca00808b1ae902be89d88ee811f00f4022804f0256049c0bb85390196439432681030cb203b42d585670b1e3d7c0d6815111ae1f64a3a86490ad618dc76f827304ca00340348035054209c419e82c3273e1cc416281a908aa026c3b280350df2319c0e0808b2802023c0148d9f015e3c4a047d18505f61e643ce8f29114a023c73b926b1bed023e2ba8cfd1e8a37ba045cda11cfe3a5c1298df480d30f1c9dc877d0c9206ea006c00d009f1f140228126801b00d42c7803d008a1f6409388d7025622ac02a8177001a14e2022c0230ce2011494090e4808b013c0ec81ed071e008c338805b0072388435b889f0fb2044c32d833d0b1e16ac02292e50bc21d02027c0230ce21adc3608039245e1f64132858f0b56085419d8045220250a45aa83e6808b00f42d58c088003367c6d18d55000236240348c210f46369c41d8d3d1b2e013c0f88d9d011a15d40b28699101500066aa802b29e2367c6d1800104ca07c46c9808d0d5615d47fd8f388003367c6aa94f11836365c00082651b250006015913710661e2441b886d10761e8c2bc86ab28ce13a467c80010ca61dd41148045008e0aec0da80c480d336240248cf8809f11ec23480438882013c6d08d9b183606dc2228041022607c40468d9f29e201a420681b5037a071c0458da70886010c6d1408b89ee306c01580f508163faca6f82a11b1e0904048921110a221343f9800f0f1e3f1c02280470c3e147c933406989ee00ac07a811d0f6e1eec3dc883d094221c43cd9461097e1474003808f011614f415d8068809f0924220804e8493110473f81b7005603d42228113214602242058443049209946fa823f0db109260f8808d1d2e15d47478e4506c610cc73a404f836e00ac07a804f038a39f40ae811d0f6e1e142218e7d1d0252542198e6e836f11146ba8d55009e35ba0b2cd5502fa362205bc1bf01d23b7c0468c551d3e368c6bb8029008202dc6e4847b1d2e071432783091c2238cc11e83111cb102de23d80b708823a4205bce9f01d2170c7448e971dbe02340df8da318aa02dc2348e8081f33a7c3828e5881d306dc23e808d18aa11fc23d8441086611a4368897701d2392ca188e431b26391471f80b7178a39040118aaf038a170c6dc40e9888a16440748da71b3e36646aa8d4102ca12e425d8a6b1b3a06247e1855a81d30234222828101f200a40748e951d1e39cc73e8d41013e3fec2ec84b9112602ec41e8b37243213d493f8e8681d311141408165049239ec73a8e6f016e29ac0748e7081f335d45e2802317d2406c07c906b219e3f0c752428198ca088c124826b9af61c0c6ba424980520d8a111ce7b0e0639d20dbc441036d06fe2c880410182092a0dbce471d3e06dc0289258836f11ec74f8e47088a1b444bb8da308d23a040f8808d18aa35dc7488165050a3a5c05b8e8914d603a622285c3031102de31d85d909ee486442688ad0f1e21cc333849f09ba146a04ec08d071e01346e9857b0e0a0c446c382a9016e111404e8cb101d2182445484690f564ab2074c5d908d2370205bc04d06220e3c6e982731b9209946d9859b047e02346c382a918821c142bd92091b7a09ac2028f69257e534432f86a10d360f6480088311076175c12482711e521eb440180e9013a495c7df80b6813b013404e840d01d20c441328d871b6606fc0db8273044509ae88f8dbc84473724111847b1b79095664f8a7f15d60e6c1da8adf166a2c22113cb091586287a0d5cdd3019a09c41328c18822b369c6ca8311060e361c6c8928306b2315a066c5b704ea033416e82731ba602fc0f28159241201342fc811507b606ac1878dbd1aba4efc6c381c381fa36d20d5d0a5035506ce15387148357359c6dc8e3b1b26380c0d990fc822b41141878dbd1b0e107c6da40fd883620d4452883b0f5a20c4424857b11be2f54928920119a6038c40b40cd809a09cc0aa40838b363ca407e924d0de2398a026c04d1cda06ac74f85791b9a00cc20280cd1ba602e472e8edf04ca0b740468dfb047e020c138846f1af63a140248501082a14fc418822b022a1e0c04782228107023474f8dcd1cda00cc2cd85791b4e106c15481c3195a46b4418883510ae18a479485e7000e002c0418c6f17e60b243fe94f505d903360ac825505ba03341c7804d1cda06ac74f85791b9a00cc11380bf04e2099419e8d7b1bf60c548d68625100e4712113ce150bb617e473680331b4e531c1138087257e491c42b86dd038a3c644678fd084ab38dc6e683011c9609c46bd8edf011a033470a804d1cda06ac74f8579080a09946fd859b206e189441882e30ec1089e736841f1b4d03366e681e51c6e0c0407980cd1c950796158826a819b09e40268e6d03563a7c2bc8dcd0066101476f8271011a35ec1328dfb047e012481b94d1235a490c29f88310c5218ac115815d1e521e0c3129257019a25f43fe82c8835709d46bd804d1cda373413982691c9637ec0ad91c482b3005c046404d9b9a0134020945d04e609a40608dd31c960afc15883011c6e11a42c2844b1af6392c0ac8e150bb637ec024823f1b4e00ac70f8e851eea1024746838908f63a6a026c4411b9a11146bd802b1d3e005c74a804d011a057462a8ffb035505f62cd80490e9616fa026c97704e209946bd81231d3e3a546e6804919f21e64794924d063605f47ba8e8d009a) (ReplayFast.packedGroup 6 0x3a442ba863d04ca37cc055833482b348e40ac417b9b2e369c6cf8d931aaa1f6c6c4415f80e21232055c59b0bfa1f72038c5f902260a840af803d21c243948f0855f1d92119ca63938102f615cc03880aa82f745dc1538e0e82bf118c0bd85f902be1ba4150850721ca531a0bdc2a11b4200f415391e10a0e383a0afc457005e024c381805b14222e8c24d8bbe80e31c0c04982a100e213d48df83d3036224dc2904071854243842af8070815717e41509377216e00f48f092d7091a028c0bd409b9ad637ac23583ab1cc101ce6ae827100e636e2017c09b09b6005c0178275006e099c222827112ee02ac6c98e3b1c8e46d46f340ab8156057c73690b7047a06361818e2882bf02340af8da31b4e3624816860124dd057e04680310836057c74f91ad1bf5057e4198789011a0c0c0af8f9b047a38ca0afc5c10c0240b2055d377012e365472c8de900621c8204bc08d0552431c3678da6805f025c139858704d251cc04d802f0542438405541159aaa0aa46b440ab9b9a35746de8db90fb636ca04bd473002e023404d80971aaa35dc6b58d7b29361a8c81688330c02312204bc02f0136136c00b808d01d600f422a842518aa0a840558e6d1b2e4ddc85b8e690d460a9c11e8e29048618f408a85c1112620f404b8deb186e1cd407082c5055617d49298e60812f1154132805315ae025c71d411589b6005c04682a71cda1a8c04982a10c0217f408a8deb04ca2b5c1958226822b1a8c2cd86ad244a224c20489851e52505492b40ab805e026c26d8017011a03ac01e8093005a02ac74f8f9b218e396411e8e330c7a016c30088bd12ee09946fb91c509c62efa04bc09725e502ae04d84db002e023462a88bf10661e244188357298e369c1548e5d047a38dc05594670b8224747258265024502ae121802d080a005c0468c550c0217f408a82651bf6166c31293af0092036405582e90f05045626d809315ae25dc0d28e4a81d737346ae8dc906ae36f204dc02f09b6024c15090e51b0e005c04692e728e632c46ae8dbd0afa3da441d87a3022a37240af81b10136060c6dc80bb29d61aac25c80ea830709940a58db282bf0a8487282a91b764b9c04d83d4822b09cc1348db9297636ca04dc67106c2152ca75402f802e00bc08a808c805f026c0c1802f0226136c0af815d031a3b7c138808d1f4235ec15483091ad207946b2418d817609ec13a826712ee391c8d68de68137060c017811309b6024c0c881a902ba005c150945d09b6163c04681ab04e209940c68eb11ec6357c04d823f0b3646b42fe80d90d3218dc33741ab85424b9c05d41a982b2045604981148323044c04982730a8609d404680bb0229060e26d80170306364c0af808d01260a840c88da70d4e2b5c0ed419189b6060c6c9809305420c049738d91000217449c9418384e209cc000411594da043e300805a8127005c087809301e3008c241807d0e65024e150945d0046024c150810f022601341878311192a03c43998dd3022a06ac288852501620a0c0c18353130103c60498113021e013418780f102aa04b60f290a481e3008c087809302263f64046804d0af60c4464a86f904e2033413280f103ca3e8485b8f9b197a22fc41b8833115a1e2465588e927be24cc34c8c2714b2008489f931881e3044c904804d06120c3c75c91a71aca3794714841b0156038c070823f009246b4465924d080a03c4418410f81260a84973945d2556163c125801303221c9c38f810f0e2e1c9424681a904ca00d402a87250e4e123401a82a10ce61c7c39387e90c96341c7c6922d025906a615085a5035202cc1808374835340543f4864b0a0e341a0c8c01701260a84973945d255602340c8826526ee10142be8b6103523da441881b51c4e35a46ca8de9048603cc0dbd3af009219e20dac305055236420d4c58f006a460a0c8c2a1255600d404980231fd2519418589c727560502049c023024e064401a81b51b72008c15092ab035247c45428093081a05020d4c2a10322163c125801325564b9c0da8db903524efc6dd83810e3e169438f858f0496004c01a910f064e0a7416783bd039a29220c8c1b5009a374c0aa8191002e07949df41b580461be476f867b011a06d40db807d1f4a133a0dbcedf009a0a8404e8d87277e36ec138827328ba07946ae91a71b7a36dc69e82430c7a20dc41988ad0f12016c6de808d0af617f406c85b911d106d676f808d054219ec19e86f90cb609cc0d48dc9036a361c153827128ba0c646ae8cb11b7a0994402870f1b663e749d78fbf22bd06d633d8edf035206446dd41a9811a0e3c15484cf1846361a0c8c02300f9061e0c884cc82cb00f43748c0881eb113c26d8edf011a003401181130882099407a83612356059207ac0f515c505967368d7b07fe37ea07ac33d09b615bc57b40af805a24743878dfb01021c146f4409b9abe534c6aa408f8cc63204026408b850a02da034cd4710fe22cc78f85190ed2186c068917d1336125c7d49449015a061a027d2f30e7101161418db8801b01440228edf007a163c872804f006a0034393871d024e04ac02a910f05860cec0bb853905a20d52006c04f006a163c3398273001a09c43ec8455009e023c01e838f21ca01140958edf04e609942c7800d00d207a407685ab0ace3d7c0d687d90c6e00d413881130cb60cf404d871118ce)) (q (ReplayFast.packedGroup 6 0x20c42028017011a17f4443865f009900ce00a94730542480c3f7808d0b0e02641388265015601f404081b103de02c420292cd106220dc7948873006635746e48db301d6371c05793af238a495c11f80670a4500ce00a804d016200cc055808100fa07bc0d8803b01320a843f7801504ca09c42c3855f0ae60c24048896b03ca38cc0d38de48123480c04692cd106e21cc418883d04ca0a8413887ef0b0e15cc05380dd1aee37dc74b8e11248611bc29185db1d023374048894b08b9037696688330f1220dc4568831080a1f0447485fd0b72197c3b08887047e378a058c0ab00fa07bc0d8809905421fbc00a94732406020413282710b0e15cc04680a71b7a39b46b58e691bd6399c0158c2100920c247328e29087207942378e5f1c0e2184730808301221e6443788930be201ac29188ed22a502ae00a947301561ca46de40ab8132099415082710fde161c2af9203011a005405880ab1aba37246d984cf0092232c3a18c6e81630a846bd8e9f1bf6397402488cb18de0a94162898b1c2902ae7a988330f1220c4202809904ca0a843f785872406023405583111cb237a4702859b0212304a055cf5310623ca404c8265054209c43f7858704360b141888e591ad2495c6f44099855a00560048093054249e4004809305424aac04b867080130a84a2e8099054201cc00b92ab25ce02340a8800904ca005408a93770afa14fc0248de90552362200ac099054201cc00b81510b1e4aac973800906b2092c00a8f0f06be0994008841d02e606046a887a919060f5438f8717241203740088d51089a025c04682a1015635ac73490b71b2e398c6f58e291cce3ab42ba896f0c8a16f40e2811d0fd20e842fe87b705ce397a055c01109b602342be81a901e611c40558377038a3552055c80d238a02c46c44009812e02346dc8e3b1fd2359c2be853f0fca00246348470813301fca39801702a20264008818904ca0d7c078832f054201f43058bce8133013404c801704e610e405591a7025a4dc40a880331ea60c2441d8d651c561e8c91a412d811a09cc62a8d5d1b7a37346db8dbf048618f42cc840500b622fc2fe9046815702641398439002e023462a815104ca1c0402d85fd00ae02ac06ecd5d1b7a47146d940ab98ce02ac6b58e6904c637ac731802b05f608fc31d932281574b34019883110761e8c17d8d6d1abe0e646b84099802e02340a880731b72392c71d857b061238943808e410ac606c46e9807d025901ce00b833d00e602fc19e8dd300e60a849554073811a01cc055809908720042055c08d00e602ac0c6801101ba056c154844f1aa9056e06e8011089e35a206ec011011a012c0ad819101ba39620c8c15b0096004404690c701bb15d429f844126ed02ae6dd82a91b0d02666cc82a91c9d01ce04c8073015603720c6c44d002105d604c82a11aba3e8487281e51af60c0c6b2415983ca38ca06ec113061e0132064c33d01d242dc73681e5031902ae04b82a10b1e517447a80ab1b7a0c0471440ab815601ce0398d868157025c3f2808d0afa163c47a80c902a2056c05540c9860236446b28e31038a0e5a055c097012602647d081e51aca0c243388d7a8133113c008407385424efc0f280991aba4b9c0398dcc81330234a398dbd0afa4824008841b107620cc3d18789089a026421c8dbe8133372491a834f249501c696b8070812f004404b84f10125025e02e808d0022136c150805b0c022e1457e817480270b342234011854200441398275002643940c4802f03223712009c2a100222c0c008827504e606240179172802302ac01780c906b20324150945d1dbe0564055802f04ca025c872858f1f964244125836506be004400980151e1e02643d480dd1f9a416433740dda1220a8414d921305b60a543258bf9274102661508ef729ba34c404c9212812f0a84064826502b2517476f808d015600bc0a889c901ba48240d29377022a3da441d87a300da012404b8de8834b032476f808d054251740ac80ab034a06ac0f294c71f360d5c7d041ab811a00bc0a881a923aa03ac8e294ca835335948e28de4834b42dc7368dbd02df07949aa40dd82b20a84064945d1dbe02ac0178151007a099401c816f02ee438462b835f0aba157c0d283d501ba365c7368d6b1bd639a401480491ff21ab206ec6f901ba531c7cd8cbd1f4103761c789c9005e05441509085180625bc223837f1292032c06e810700b6105ca748831106e4ae442e886d091a3f7428884b9014209b427291c51e7d069676f802f02a24ddc04b848a81930564055802f0542062487281a501d200bc00b808d26ee025c6ca80c91cb106960ac80ab054200bc0c490e501d20cb47e1827721c215742af81a529623dec23988d7213d06960ac80ab005e062415090e10aba439407490531f8609dc12d81a5136a3f720d2c27704b225dc368802f065a08eca0784bd1b250566055807f005d02ae1508d9f02b2005c04682a71c1a02ac01b827125ce08f47218e95060638ba055cd9f02b2005c04682a71c1a3a446b980ab1c86069407489771d2a399462c841b0aa220dc41988ad0f1217043008f06834b0a8472190e51b8a07941808e2e8157367c6b9802902b2005c04682a71c1a0a84a2e8e6503ca101420d8e2f106220e412180ab1d2a43946e2826501e606dc6f940ab84860a84a2e8e65080a) (q (ReplayFast.packedGroup 6 0x478c251880900160e7c1894089802e113472384411cd201446bb808d0afa0504418883b0f4611cc7198089087239da044c04b080a11340288da3005202240a89234811311340288da3007a478417f83031d12396474f80ff0daa5264708400f88f6014401b8017011a1134004800f1cd2368c2be8141024211ac740400f88f610e423580172166014401b808d03c2003c0448141106204b43c28d6f24aa39ba044ce611ad6365c72f85d9011217c2007c1e1002e42cc2398051006e02340048145194639846b58d971cbe38a42ec802901121664025848f0922090c05e87a5114249849078f6b0c12038c0d8862b0df214b427a8b3710a21e4c00787dd01f603dc321863f07c102f6121804b0b321e1444380bd23d618dc73184b9200905160288037002e02340a08833025a1e246b78e6f0b32012c0a28e850fb238fc1d985be828b11cc716809f1c7e05fc96b83071ca1050620d88bf1aa904b600b808d0bb211cc0288037001220c441a8785114a40ec37c81211aaa36446cc82430b3247ac44384b90c6e18f4322944d200a36c2090c83b0f5a00c40fb411d8ce2392a08acbf716ed043e1ee8683041902ae29380aa81df08cc30d916112420f2459b40e181c20a7c0a980ef19b503ce761944080e7005c004844d01e601cc0b6803515ba14441c787670d9a14bc69b8109a69a28d2079c44d28ba002453f80170df2113c26d9131015e093463c82590242023471d86e1277a02b495f85f50bb6380a075c21923862b9a073d5090cc62efa06ec1e9153a2a843cf8a9a808f544c023804b221103269ef8a98818f016c5c18a0f02ae2e8201dc03b17f50256331866118e500ee01d80bf00760eec1de836106be0024064403b8076068c0288239082100ee0638fa5007602542d4838a818f031c4ce9470818f0d4c0d7835f234a4d3c1b0833d0012039c0538a7f018e0d2428b8373049e0372073c023077a07543be91a52182082c1fd40dd95f204641b98169207e2c1a064c6710bdd031e0538a31147a270c0678af90c3a08cc1638c0f002e1ebc78f85110d023e7443f8a41059246dc6a3827914761fdc53f40b3869a267a058c61d100222dc4668633049a16dc057c03704ed02ae06382e4814b0ee4a5a40998a12170c246409780fe0cb2049c61d04621ddc52f829911ee208c2ba831f12c5021e4668049010e00a40c24091806e359a040c03523ed01f606082c280e700d447140718562380a033c61d0a324a2a01bc03700ce163c0389342806f099c227803700e609c47218e251bce390431a843d1c7901c60388271006e018c13d826704ea030434c80779c8e379c8da8d9280e7019c0488035042900de049807d0d3201c406080670b1e09c401b826700fe01dc0408a49137e52cc927807327663f0461a8a430c92033c04b83b91d95025e34c89bf25e6113c031843d18c6025c3e781c8812f1a641a78a5681030ccc9bc80e7041e085c2b2856b05220204052409380fa1a64048c7cb00cd01f603880c100ce163c1388037089e005c03e826700fe01dc13a809101264e4c52488f5004e0b0c9418141185207f41a58a6e8127113c033827104ea04c410a40918b1e52cc0a4839302d50206232857080fb01f4133807f00ce163c1388081006a292488793788103019c2c7827100ea100c1e1407d80e209d4133807700fe019c2c78271006e113c03194b3249e1c2c039807d28da068203ec58f276640d497989bf1486033c03e8f3f0a2206b455b407d8bc629d2039cced028901c69738067889e09c413a8977089e019c13882750da2002457d406780fe019c0388275089e018c1338271048e2b5c039828907e2335c177407392ee016c752802117063cbc50740678182113c00b8071058609d40338063064a0f1c1e283b900fe099c138814515ae01cc9808cd709fe0c3c6e24073809e25dc77f80211a46059c5de40718562019c1388dd280cf01fc03380c1088a113c00b827115ae049c0d8924f033d019e23982b104e20c72019c155009900be0048af8802b00e469540138ad61bbc2334011970a28440ab8ba280130a84004805100220054017803300ce05fc0b881791fd24294870855f27a642140098aa280cf00cc150800900a2005404b8011007a019c7f48ef704ca44e487092a3293a157c0e78cf680cf0024028801500cd00ce19e80710066077c0494033802a00240288073006651cc046815f001200e4150803300120f4c039803d1e4646fc87284b708e63a6c1818e3080e701c40048051002a00cc19e8097011a4b5c239805b103e077c18b407180660a84004807100720f5437c80510022054401790e5002a044c0648175005a023462a8f69107620dc41987a3115a1e2421c92351cee3b3473d407180120054028803300cf51cc04680711f8900ce19e800905424394239831c805f0024028818c802b29c4004c01528e600cc00b80091b7a39b485b816f26ed002600a8033002e002401782731b923a7c7cd90c70612056472c4009802e0024087808c805f00cc00a8073005d00260048017002a00cc0398265005f36e472580b31fd20c240f28e2480130054a398033241215e47b488330f1220dc4568009005e01cc0338de71b66362462f8dfb1dbe23a4046810105520c246f18de903ca3792033c01528e600cc90494d1235a166c11f85791ed2) (ReplayFast.packedGroup 6 0x29e004807f1df6486c017c02f084a2774571815715dd029601188d70802438423990e5040a05dc2af909f0639025e7488d731cca099445f814b1be5011e00a802f001201fc009802314fe0084023835903a62bdc03589dc808f2774023833d15ee267c5714047819e074c0358ae7160a4fa4568813f0cfe446c3584013802a00bc00480210026011a035c06b2881021e4cf8af6802701fc32a8237067200e40f3801315da279c5838b0915fe13744cf40138caa004c4ed89e313ca1b944ef40138026195404283a9284e1a7457b408596fe2bac1198084808f005403f802f0012008453f8c7b052e182c1ea8087012e24c44ed892f008e2b9a04bc021005e18740048d4910463e7400b808d0bfe025c46680490a7e51747264097875e278a043c0150c16005400489e715da2c1c2d38d3680d722040584015802a250c052806a808f146402383a3014d0056052801500d501e63ba861d03a2059c81f92990bfe21e44408f9d021e01e2023c775019e0f7c28c8d47014e059c0628879032a02b405480e112fd005651780a5005e029407a80a5002a0da41f5835f0042011c004808709b6025c53f8519014e279426e89de814f187406781d102ce303c81f85fb005221e47ce84cd059201247ef926d00d9021e1b48021014a27740678233288207fc07981c9263621e42ed8fdf00523e743f88ce30999011e1f5800906d22bfc58489e709ba033c11994af03fe03cc98d85750bb632147ef4015804218741f580a507be03d43ba8015010e002457f893f161225044f3867d09ba033c11984e703fe03cc0e4887904fa00a40f9804706de04ec14f408796ea2b844fe80e516cd005601080a501ea1dd430e83eb07be0054004892915b624ac4ec8adf09ba139c067823303fe19f443c931b03e61bf407540158042002407b807f07d60d7c07d8a7f00721c4c80980870a224f5400a408795e6021c11989dc810f1c4c09787750c3a104c43c88851f3a0b4c07f80cf03fe03cc0b38293014e090413f8087033a0c34293893881ff1e344f240fb8eea0d7c28c83a3032a03eca51811312fd03ee26d91ab17f903de03f835f0476050ca108f7b0e26044c26d800914fe169c6178229043d03d60048af6814b00841b8823b021628bc05283eb00fe242405e80f513e2033c5a3861d01ee2af45e48b4b17ba2dbc112810481ef08ec4848a2f014a01fc05e89f121561d941f5810b01ee2db45a48abb178e1b740ca82250a6903de51780a50476242403f80bd06be198c07b8b2d0686047207bd455167903d603f80bd047624241f580a5145e042c07a822901ee03ec06780ff17be2dcc5e68b4f020b065416f834312d103fe11480ff16e22f2c5a68195073a04f4157881c81ff1464114866301fe2d945978343023d03fe331945517fa13745a240fb943627cc50e945513f503de0858a2f014a08ec48480f500fe42ac3b2835f01ee08ec4848a2f00fe02f40528efe81ef08a41ef80cf016222043d9903f28820b1c26d81b9031604bc10140f580fe02f419480f5142227544e59455139902f611d80bd284103d6855876507d60d7c058888119125102075c0cf0c3a40fc945816710f215d42dc8f9d102a061c7df40d19c86057404840cd82320d3c05140cb81963b0462384db00c6072205ec0051ef5028e72180051b71027e22180cc8113345ca44406b801228e2025c189017628a46e383011c61010e74380431b8900760028c4680272f6c10e9497171d003e331864e80172be4a858acf01d600743ba8ae6800b003c005803d00a2022400286f9088210e400b804b289a04a494d801f024e004c697404ba166023401b943104d6088c2cc804b00d6316417b406b8d4a0d3c29f8e6c800b1104002803d00d600e4791406b8dd200160448051007a00dc005800f0012005c0468005012235ac6aa803108364afc41b85570bb622b47838d611af60fcca6f8d6505fe35a2002c00f00a2005c0468439011200f40058009000a38f472f8d3d24d220dc2a785570ba6176c4568c591e0e382434c8e7b21ca163c1f994df020a184ca074005802e0234005803700a2022421c90b3017a18a4315844d001201ac64b8d931c76390437081631a7a49a422b84c1106220ec2eb85db0f0a21743d6820d1c06495441080a320e60012035c04b0016166400b90b300d60ecc62c406b8016012c2cc80172166014404680091946365c7318029013e224c44d88970f0a1e84452925523d201b403586091e8a034409b81610ab20a8a04fc00f1cce002c00b90b3011200f4925809f0d3239b4872858f0b5a01543388f5f024e06b449d834d280102f600486071152228c41c8789028248ec72f40898016003c26d8441087202f40068edf011a088c2cc8037001a3b7c046826b0226022474d8e670cc6316205ec0f50d7a003c76f808d02fe0cf4028800b09b6044c05e80f71a5e016c22b80fa81eb10e434a817f007a002c00484eb233a0fe409380f506ce1d1c69340fb81f628645e48a770456215483940fb8936270c5438a1281ef18ac02d40bd8d7a2e8a044cedf006e023413587031cda0ffc13282b68017113c2268d77001e3a5c65f800909b6044c02884411b4639a40148089067a3b7c0068695011a27241428e9f1d123ecc95f92cb0c7620c441b85d70baa21744568c730ede14c4319867d1162)))) (q (q (ReplayFast.packedGroup 6 0x30401b83670636003c06b808d0ce23154026809d019201ec0d8809709b610e4030832101323d4c418809b1e520ac419f8de8813300dc72682b1013101860608037197e39641588060812f013462a9209012e022406386531aee46b46af40c9a41200dc6ae8dc91b0e36f40c1841a80f74e94331807b2745031e3518eb1274502266b58deb1cd230846de400f808e003c0118367024e110405b8f3719ad003e06b808d008e0d9c338831b18aa00dc13285910082110400791e108e652742b68e871c5e02247488df329ce102c32282430ba6166c3cb400f8ce206fc06b808d18aa011c02680c7001e11ec0fc400f836200dc18d82b1077e0c8c66b8e0d1b3e3a446b98df31962003c18f40c78ce2013403b80b781c2371203bc03708f619c4046808b0d464e9435d8bc480bf0014060803701ae03a44bb8e3b08aa01dc02f80ad00fa0c7471c8199051a053a056c0c1015902ce06080e91ba602b615890fd1a064112055c6a307be40b420b8c4b0df61bfc41d88350a9e165c2ca859b04ba1eb445286051abe36243ff802d015902a66b5831f1bd5026e904831b028a0f7c0308321013234d441888331e521e2419f8de31fce36240808db281330c846b58e5f1bd64fb47038407047e0c7c3f185db0cbe2222030ce691b4637246bb81b31c21011e02393d3012209141238037018205446c9802900c2044c002803901463f0c829847311ae3d7c0958e2501da041c1218e410816026437c806f00aa22ac68d8f131fba02a4219837b2a25026601b867101d20c7422a817101c901be7238e4b01d240b471d4061808e02440608d930052035c7248e470aea091c01b8db90312018494d84990df2193450a82b10fca380c634864e80c3136c6dc8c970182364c7238dd301d2392c1588e3b01d6380a023c0610302001427683590182035c023802320624a6c0c580ab00dd011e0308005018200dc22084ed09b60994122824702a2011c04c865b01ba026c206842d02be05ac1e78bce813743ec20e800505621c7c0b0815a8133035c0608061006e011c37c80050882482421c808d09da136c1328359048a091c0a882a1009a02745e7805b05620f0404c81e92a1230c4092830901360324555409b819e045c04d8b7b16a24e5c598409b819e02cc40d91810b0626444c791850459026637c80052412023401b8155020a04740768be908d618dc42592bf1b2e026c734404780c2060400284ed09b60d64060815101ae1e0494d804d0316039c5ca8099008e05ac1e8807d02fe02e204cd3731405018612280370182026411b803901aa01847d89091056211aca3e409981ae02dc0bb8265048e00dc0a88099018e122c0c3816b079d031e12380c7016d02660bb800d0182035c219847b018e01f439989a7042211a404c8473030e12dc0b48e56818f00340bb82b1030e052205bc0371f964244132824702a2035c05b80c70ce2443c33981fb2306192c9b5865901ee122c13082b481ef19c406b838f0e3e058407b40c7806e115421280c12412035c046826502a20a844e4809d012e122c158804d018e198c351838d1cd2270470840f7806e03da05bc247018210cc08780b7014e5444338847b00aa443c0fd846901fe07ac5278042816f00dc06082650866035c046824702a20a840268c55013a063415881910df202dc23d8c0117d211a4348884b021a182431b88a9114e22b43798dc51b3e0eb4747419182a200dc06b8433009a030404e818d04ca0f4423d808b08d21cec25b8e8f1aea371c6108df4831b468472c92871b76402c6b4410f886600dc84882650182035c087811510ea0ac47e786711761062e26d809d009a437407340f7821e0ac424540e585622d4c3a880fa81bb03dc07280dc8237390c2198cd70236392a009c2c50025061e1628400830b0b140f14021850e00820bfc3f5004105e6117802082eb0a240104173858a23c20b8c2c50c8d05be3af802082d710d40104169866200820b3c78b004105861628c4482bf0b1452d415b9a0200820accfa300410556754802082a70b146064149962200820a2c2f1004104fe9ec8020827b0b145f6413b858a2caa09bc2c5180904be70e8020825b385c0104129858a4fd2090c2c5273d047e89f8020823b239c010411585b60082087c2d50041041616b802081ff0b1431340fb85b2008207cc259004101b64f592f51666033ca57861d28824c6c0e481ff10f215d40148f9d119a01242cd806d0f321e8c794889d249a0d0c2df40f78ade0372058c511016103460688db881eb122446940f38ce605b433a40eb82025422069c05b00063ed446980d310f103964e98abb27822aca070ccab192a3f644cf8c2681a7214c08a89fe815b02b426640c5888603e405b408b8886022a05ac37905e902c61e891bf096d02b606780d30169029e4058035193502962fd933680cb4324010401d8746033c30e83df0ed2019400e8801103a23641c282cb1e9e256200ec7d30406054c4884015848a054411d91c72156005415887490cee0b6400e8cb2808f08cc067861d288207fca5780f303924c6c43e88790aea00a44078f9d119a166c024806d0f321e8c4248f29113a494492685bf28aa4e3c5c44013802608d40098015008e029400484db15e601fc00b80a70b6a1d1c3a787570d1a02b480d945b10e902b687a81dd08a9) (ReplayFast.packedGroup 6 0x27c001401d8022000c00785d101ae161c134807d048a007400f940f02860f8c0eb401f889a062200ec003001e035c13481510886024400cc08d1c76379c2be91fe8023007c00182690b0e006400e867b00210076001800f0ba20064221858711ea035c046826902a2407c21d940f0041006600f8003000a0ac406b808d0b0e09a401e80c102260e3c00785d1088616dc150813f02f6006400e8a491726271c980861d276252b483084e0803b024471d8e4b05f2379c7018029080a15f441880492486237c2ed841f01fa466c9da91ff2316038c95f836d00390066060801f000600140078269088605ec01e8587056204fc06b808d071e17442db82a102a20cb421d801900420a3c012908f203e387c2328198804b27ac97a8b3300da033c30e88f709aa2a2c014918500ce0bec1be80570f3a381c2bd8a808043024471d91850a51007e1c78003001e17442db858704d20ac404f844d11ea062405d85c9048a19c4887802301020d1c533815b0272418402740118006003c2e8844301ae01d4056400f84e6000e0018011249e003c0068011007a000c1e28039000a4a04693874702ca527491790db07ae50d2008c037001e00440018015802a049a008c00f0c46000a007c003001e493c01b800300ba003c00887fb00050046001805d0006003c00a94b3009a004403d8db88023035c02f808c801f000c007810b00464a041e282390ce20d4c01b80c1070609145fd94c51a4a30740a684f319ae27e2007c01100060d7c1a98361003e0304123800f221e19c402a877d02e5003e06b800f009a027403d8dba803f000c1b0835306be035c046801107720f1c1fb867118aa013406082b104ca01ec6c38dc91b6636d411f859b0bb604f46db863d01b24dc422080771b890046001806501ae0d7c1a98361006e0994123824502ce00441e38fbb001e08141038209240a03cc0888025029a13cc1f640118006035c1af836104ca030401b808d0ce2013404e807b1b0e36ec6ae8dc91b660ac492b81931b69003e3be83c7166a10a452880b88007003c01380030022001401e801f015e04c4368805323c24b6444f94e5006e3f7200fc011007a00140018027001e035c00686cb048e1ba496c922f024e52741eb94e50206014401b826508aa007c21881850aca048200fc425024e001400685df067a052408a82b1031e144471080d28023009c0088003001e035c00f80350b1e51b494f867519ea109c01086bf007e0f0c057800f02a605e201fc0ad14290086008800f003e000c2c7803528da4a7c44f8037015e1154a7080531fba10bc09b824502dd007e06b808d0022000c01b805f01310046001800f0d3200dc00886c70d8200d410a946d289a163c22a864b0fd204a41328021048a056c158942918310046001803701ae0cf4013800f009a004421c826501ae023400180c1013a018402689c9241200dc007869918320c8415885bf223e224c6b58deb1c0e020c9b84011811a115402d84251c42034c28887030426004200dcd6b02fa37aa001c00f00060104013847b08d2001436892a5007a04c42c6889f024e3f4c17983d7003600fc1a88e2f05fe395200dc0050da24a9400d803d003e04c42c6867512ce227c05793070b860a8415883c31c7e3914720919f1c050106001800d001e170c00286cb007a0f5c2568027024e035c0468c550d320a8422284330b22099423d8569011615c419085d3025a16fc0c2889700b2482a001c4410082003c00186d10b1a029c0988027253e0ad4060807080830e3c0078003004e03041588041006e02ec4e194e10da2108c2c68131253e029c057824d086611ec2348d3b05fa29f40218f1d01f6036c4d1930a8083009c001800f0da21634098929f006e029c05882eb08f6012c02240038882003c001816d04ca16440608037004e035c02080a7253e0ad4038c43308f652340fc840d24550106046809d009a46840628dbb018635a2001c2b104ca01042c8800f00061b0401a80a7253e19d409d815a8007035c158838f04ca030400780270bbe041402686cb011a31540208591006e1a64219847b08d215a40458e21000617dc23b805b064215c42df8637113222b433380950df6028403c9296807f50a471c4027801e13c4013803f00e21b4401b85ab07fa4f4ca64937a80e30d94007402791f6003e007802701360cf4057824d00e2001401b8a491726091c30e89c7119a2004410809701d21c8c1378581212d026e007833d00fe091c038800508e6503c8458f5b221e03a4a754071801e01c4752409788aa109485881ca80e3003c19e807f048e528c26d8151004e035c046805f2536097c01181e900d9017e060833d054203a40268dd324120c3c18182b11aba361c0e18dbc808f03e4a074027801e0cf40ba940e801f011c0078071024e009c338805e80e3035c00780c1011a391c2ba8037008e0a8404b8e3b03ea20d445280990ce2163c33986f90c9a334c0388a14813338ec6dc808d0542392c6e982b10166380c37c89c0812f36e407485910cb619c401180e109b6046a007c047001e0d9c01b8265048a025c00291e1245e2e9422a8f510d2610c204bc047048e09941b380970046026433991830c9633dc2b680b68133025c01180c1008e003c06b808d18aa013404e80c900c2038435193a4812f011c122824704ca)) (q (ReplayFast.packedGroup 6 0x1602d8001000e42ac3be87490eca0d7ca5a84db000a003c03580cb023e03ec039929b0065003e0008009000a001c51780250016198c94d804c800f002400a803d00020024008805b0002002400a800f000e1dd4035811f009e012c0118070800f00240098006801f0004004800f00230d4c1b0805e801f0024000800f0022005c08f804b007a390a00bc05b0012003c00880170ed200f403540178012001c0058663069e03440188e4a8023000400480170572014c8d882210d32003c01b801100b600240348028802f0024003800f006e004601a80ba801f000400486f909b6001400b833d06c20d4c00e802f00a600ec047805b001208cc26c887f1e3e21e440a802f0ed2006c008800f003204d498a9103134a470c01580ee803b016c0048769000e0034005801d0456198c97d401d800200240038059023200ec02940178002001426d8037007e007408f80210466136443e88c3002a005a017c009266a25b400d401780b60024002804b1b72359c0158021002e02342268e3b0bfe391c7b4883308721e240b18e3d26ca492a010c0010012001c00683411b72046402989151fda0eec02c401d8012016c01f803709b61da430e806b089a001c057824d119a1ff446180150016198c1a791990872058a00ac05d0001004e000800b004a03344858052800721040214001800200840208013000200fc010807f08aa0cf40048002802700840008041009200240008021005e0cb40298189002e05449e9803112ee019400a801d001641d49ef8013008e01ba024c001004200bc0c480358ba200c4368402180020024010836509da0cf426d8061009200d4011806700d900d6004805100a500860028009002e00040a8844d27a613c400980f9006a014402987d10041014600484db00ae0142017c07f0001000e001802e80e7000c05a40138006004a038c0030ecd01b6001808480cf000c043403b800600ea032c00304a901860018af880bf000c44640598006103a02bc00326c501560018c5680a7000c53f40518006222a027c00315a9012e0018a328093000c9de404580062bca021c0031fd50106001945a807f000ca2e403d80064c2201ac003243500c600190e4805b000c4ee4029800628da013c00315fd00960018b06803f000c584401d80062baa00dc003147d00660018ade802b000c4f2401180062b4a007c00315e100360018ad08017000c5824007800628f2000c01504e6000c00a800b006e0994a2e800f0002014433d800d00063b7c0468c5508aa109419e80090022048c0038e691aee3a4474f91ff0cc6138c583400782461fe476f808d18aa001c3518d7b1cda00c40a5841a8023000c57c89e515d6055c57840079dbe02347328df31ae6037c0a040018006517400a8265006e002c76f808d003e000c00a8edf011a15d4007836706365174005803704ca0cf40048af90022006c02692ab0192000400c85b9000e37ac6b58049249a323467c4007801205044188f29005200240ae81191abe215c00382568033000c007800b002a002400c8a3e8037000c00a800b006e0994a2e80110d460072008cedf011a15d47328df31b8a051c6b9400f80065174005803708aa00541328edf011a002457c869906b62b2c00d80510cf60034870803d18ae31542ae80251cd235dc6fb8e9f080a00b411f8011001e16740cd402580061a6401286cb0bbe023462a80271cda37ac6cb8d6b1c5202a460983070c7a0b844498c1907563ca469f8e611c32495a013c699011a00240a088330f123f9c2cd8dfb015647840ac94e5025d00967328df3265635ca00dc00328ba0054132803700163b7c046801b003f39a46bb8dc91bee3a442be81968037000c34c945d001600dc00a82651dbe023419e80090aea007c01292ab2412032400d8001003228d407a8900804b1a64026801d8006007c01b945d002a0994044800b1dbe023419e8009003240b4381801c803f000c00a945d04ca002c7328df30266371200cc00328ba00dc13284188017006400a843900160d9c20e93f68033000c002804d002a3b7c0468c550016110426d833d001234243318ed9004603c407080c88017000c00284db002a0cf4004835b0d8e13ac026800b0622249a00ac00300120054221844d002e1744898809104d22c0c00c40158006002400a8017003e024401b8e4728ba42cc71d8025004e4aac8728d931b720344014c4890039009e0018e471c86005c00489771c962bac51f8cbd075202eca1892d71c710096001945d1c76005c72390b31c861b4409890e50eaa19446dc401f800602bc00a824d00122be48989271003e1b44098831b01f2094430e803721ca02ec4e18a35120a0ea40494021800651746e9803303ca02fc87e40158006005426d800911162bf4571401f80060d14084401d80061d4c51e40158006008c0394011a59a003c0528830801f4afc2ab88bc800700dc00a8003001e17443fd8010802b007c008800f249e0052008c0370006003c2e8801d0042161c13485c9002200945248581068d00960108003001e174400891f704d2030408980d70146110c0468e3b1bce39042be81f5106210ec3c284c51c790046010800f0022007496d831c80430074001800f0ba2161c134801f0b920084524910f068d008606b8003001e11341348443012200660688018803f) (q (ReplayFast.packedGroup 2 0x1ca5a90ab000a000c005800d0072014c0898765071e0d7c517851912fe080479f80631f2a0112006c00106be528a005c05b000242ac3b2835f1c86003c03580370606047c0c480551c5d000e0008009000a001c855877d06be28bc012800b0cc6004400683430006392a008c00100fe02f2007c0031d29) (ReplayFast.packedGroup 1 0x2401680090002001c51790ab0efa0014001800b001a007c26e83eb004d003602d80010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34742 : (runProg 6 (evenMask 217) (s34742,get4 s34742 0) p34742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [18, 23] [30] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h82 h84 h88 h90 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34742 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3542,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z732 15),(R (R Z4855 u72 72) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1657 u88 88),Z5986,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2768,(R (R Z7398 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z194,Z3762,Z194,Z194⟩,⟨Z1046,Z5083,Z1046,Z1046⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6306,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z3031 63),(R (R Z7543 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4092 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1291 26),(R Z5408 u112 112),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2312,Z6504,Z2312,Z2312⟩,Z3191⟩,⟨⟨Z610,(R (R Z4640 u103 103) u120 120),Z610,Z610⟩,⟨Z1482,(R (R (R Z5735 u42 42) u106 106) u120 120),Z1482,Z1482⟩,⟨(R u113 Z2568 113),Z6861,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z758,Z4909,Z758,Z758⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6054,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u63 Z2826 63),Z7480,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3810,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1076,Z5146,Z1076,Z1076⟩,⟨(R Z2105 u42 42),(R (R Z6360 u24 24) u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3082,(R (R Z7566 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨Z496,(R Z4180 u120 120),Z496,Z496⟩,⟨Z1362,(R (R (R Z5490 u42 42) u106 106) u112 112),Z1362,Z1362⟩,⟨(R (R Z2373 u38 38) u42 42),Z6566,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3218⟩,⟨⟨(R u79 Z646 79),Z4676,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1509,(R (R (R Z5821 u42 42) u103 103) u106 106),Z1509,Z1509⟩,⟨(R u49 Z2610 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3645,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4951,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z6113 u24 24) u88 88),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u49 Z2929 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3858,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u82 Z1121 82),(R Z5191 u120 120),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2203,(R (R Z6390 u24 24) u88 88),Z2203,Z2203⟩,⟨Z3110,Z7651,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z543 79),Z4311,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u26 Z1397 26),(R (R Z5636 u42 42) u106 106),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2476 u40 40),Z6672,(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u63 Z3241 63)⟩,⟨⟨Z686,(R Z4740 u72 72),Z686,Z686⟩,⟨Z1535,(R (R (R Z5850 u42 42) u106 106) u120 120),Z1535,Z1535⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z7087 u24 24) u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3420⟩⟩,⟨⟨⟨Z139,Z3703,Z139,Z139⟩,⟨(R u84 Z952 84),(R (R (R Z5029 u42 42) u103 103) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1905 102),(R (R Z6238 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u26 Z2972 26),(R (R Z7523 u24 24) u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z354,Z3882,Z354,Z354⟩,⟨(R u26 Z1238 26),Z5362,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2252,Z6448,Z2252,Z2252⟩,⟨(R u63 Z3138 63),Z7696,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z582,Z4468,Z582,Z582⟩,⟨(R u84 Z1438 84),(R (R Z5691 u42 42) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2527 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3262 127)⟩,⟨⟨Z708,(R Z4794 u72 72),Z708,Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5890,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2719 49),Z7166,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z744 79),(R (R (R Z4884 u42 42) u72 72) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6000,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2778 u38 38),(R (R Z7402 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3767,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1052,(R (R Z5095 u42 42) u106 106),Z1052,Z1052⟩,⟨(R u102 Z1968 102),Z6328,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z3050 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4100,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1298 26),Z5417,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2343,Z6522,Z2343,Z2343⟩,Z3197⟩,⟨⟨Z615,(R (R Z4652 u42 42) u106 106),Z615,Z615⟩,⟨Z1496,Z5742,Z1496,Z1496⟩,⟨(R u113 Z2572 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z762 15),Z4916,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),Z6064,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2860,(R (R Z7491 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z249,Z3816,Z249,Z249⟩,⟨Z1096,(R (R Z5173 u42 42) u106 106),Z1096,Z1096⟩,⟨Z2122,(R (R Z6366 u24 24) u88 88),Z2122,Z2122⟩,⟨Z3088,Z7583,Z3088,Z3088⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4265,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1370,(R Z5504 u112 112),Z1370,Z1370⟩,⟨Z2384,Z6584,Z2384,Z2384⟩,Z3223⟩,⟨⟨(R u79 Z657 79),(R Z4696 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1513 26),(R (R Z5838 u42 42) u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2624 113),Z6972,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 (R u82 Z906 82) 84),Z4980,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u100 Z1859 100),Z6124,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2943 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3864,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1153 u24 24),(R Z5323 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2217,(R (R Z6396 u24 24) u88 88),Z2217,Z2217⟩,⟨Z3114,Z7662,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4343 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1404,(R Z5648 u112 112),Z1404,Z1404⟩,⟨(R u49 Z2509 49),Z6696,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3250 127)⟩,⟨⟨Z691,(R Z4752 u72 72),Z691,Z691⟩,⟨Z1542,(R Z5859 u112 112),Z1542,Z1542⟩,⟨(R u100 (R u84 Z2683 84) 100),(R (R Z7092 u24 24) u88 88),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,Z3436⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3725,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R (R Z5039 u42 42) u106 106) u120 120),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6252,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2992,(R (R Z7528 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3886,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1251,(R Z5370 u120 120),Z1251,Z1251⟩,⟨(R (R Z2268 u36 36) u42 42),Z6456,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3152 127),Z7733,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z588,Z4496,Z588,Z588⟩,⟨Z1447,Z5700,Z1447,Z1447⟩,⟨(R u113 Z2532 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 Z3266 63)⟩,⟨⟨Z714,(R (R (R Z4806 u42 42) u72 72) u106 106),Z714,Z714⟩,⟨Z1606,Z5922,Z1606,Z1606⟩,⟨(R u113 Z2732 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z748 79),(R (R (R Z4888 u42 42) u72 72) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6026,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2796 102),(R (R Z7408 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3774,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1059,(R (R Z5131 u42 42) u106 106),Z1059,Z1059⟩,⟨Z1990,Z6348,Z1990,Z1990⟩,⟨(R u127 Z3061 127),(R (R Z7558 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,Z4120,Z455,Z455⟩,⟨(R u26 Z1307 26),(R Z5450 u112 112),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2348,Z6536,Z2348,Z2348⟩,Z3203⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4659 u42 42) u106 106) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u26 Z1501 26),(R Z5749 u112 112),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6946 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z766 15),Z4937,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1817 u103 103),Z6084,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7497 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z261,Z3828,Z261,Z261⟩,⟨(R u82 Z1107 82),(R (R Z5177 u42 42) u106 106),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z2131 u106 106),(R (R Z6380 u24 24) u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3096,Z7596,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z513 15),Z4271,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1382,(R (R Z5601 u42 42) u106 106),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6608,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3227⟩,⟨⟨Z671,(R Z4716 u112 112),Z671,Z671⟩,⟨(R u26 Z1517 26),(R (R Z5842 u42 42) u106 106),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2635 113),Z7026,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z935,Z4989,Z935,Z935⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6132,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2953 113),(R (R Z7514 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3874,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1171,(R Z5348 u112 112),Z1171,Z1171⟩,⟨Z2236,Z6408,Z2236,Z2236⟩,⟨Z3121,Z7679,Z3121,Z3121⟩⟩,⟨⟨Z565,Z4424,Z565,Z565⟩,⟨Z1413,(R (R Z5656 u42 42) u106 106),Z1413,Z1413⟩,⟨(R u49 Z2515 49),Z6710,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3254 127)⟩,⟨⟨Z695,(R (R (R Z4761 u42 42) u72 72) u106 106),Z695,Z695⟩,⟨(R Z1549 u90 90),(R Z5864 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z7102,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,Z3455⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3745,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R Z5047 u112 112),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u102 Z1955 102),Z6272,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z7533 u24 24) u88 88),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4028 u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1277,(R Z5395 u103 103),Z1277,Z1277⟩,⟨(R u100 Z2288 100),Z6474,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3163 127),Z7846,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z595,Z4512,Z595,Z595⟩,⟨Z1468,(R Z5705 u120 120),Z1468,Z1468⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6800 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R u63 Z3270 63)⟩,⟨⟨Z718,(R (R Z4834 u72 72) u112 112),Z718,Z718⟩,⟨(R Z1630 u24 24),Z5954,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2743 113),(R (R Z7314 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z752 79),(R (R Z4900 u72 72) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6042,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2806,Z7431,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z227 65),Z3797,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1071 u81 81),(R (R Z5141 u42 42) u106 106),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2095,(R (R Z6354 u24 24) u88 88),Z2095,Z2095⟩,⟨Z3071,(R (R Z7562 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4163 u42 42) u106 106),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R (R (R Z5481 u42 42) u103 103) u106 106),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2364,Z6556,Z2364,Z2364⟩,Z3212⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u26 Z1505 26),(R (R (R Z5817 u42 42) u103 103) u106 106),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2597 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z787 79),(R (R Z4945 u42 42) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6098,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u49 Z2917 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3832,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1111,(R (R Z5187 u112 112) u120 120),Z1111,Z1111⟩,⟨Z2189,(R (R Z6384 u24 24) u88 88),Z2189,Z2189⟩,⟨Z3105,Z7638,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z524 15),Z4295,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1392,(R (R Z5632 u42 42) u106 106),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6628,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3233 63)⟩,⟨⟨Z680,Z4732,Z680,Z680⟩,⟨Z1528,(R (R Z5846 u42 42) u106 106),Z1528,Z1528⟩,⟨Z2652,(R (R Z7083 u24 24) u88 88),Z2652,Z2652⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z948 84),(R (R Z5005 u42 42) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1885,Z6164,Z1885,Z1885⟩,⟨Z2961,(R (R Z7519 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),Z3878,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),(R (R Z5356 u42 42) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2241,Z6420,Z2241,Z2241⟩,⟨(R u63 Z3125 63),Z7684,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z576,Z4452,Z576,Z576⟩,⟨(R u84 Z1428 84),Z5662,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2520 49),Z6721,(R u49 Z2520 49),(R u49 Z2520 49)⟩,(R u127 Z3258 127)⟩,⟨⟨Z703,(R Z4787 u72 72),Z703,Z703⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5869 u112 112) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),Z7123,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3758,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1023,(R Z5054 u120 120),Z1023,Z1023⟩,⟨(R u102 Z1959 102),Z6292,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3018,(R (R Z7537 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z421 1),Z4052,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5400 u42 42) u106 106) u120 120),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2301,Z6490,Z2301,Z2301⟩,Z3177⟩,⟨⟨Z604,(R Z4537 u112 112),Z604,Z604⟩,⟨Z1478,(R (R Z5728 u103 103) u112 112),Z1478,Z1478⟩,⟨(R u49 Z2544 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3274 63)⟩,⟨⟨Z722,(R (R Z4845 u72 72) u112 112),Z722,Z722⟩,⟨(R Z1653 u88 88),(R (R Z5974 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2753,(R (R Z7318 u24 24) u88 88),Z2753,Z2753⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3543,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z741 15),(R Z4857 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1659,Z5988,Z1659,Z1659⟩,⟨(R Z2774 u38 38),(R (R Z7399 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1048,(R Z5084 u112 112),Z1048,Z1048⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6308,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z3037 63),(R (R Z7544 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4093 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1292 26),Z5411,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2313,Z6512,Z2313,Z2313⟩,Z3194⟩,⟨⟨Z612,(R Z4644 u103 103),Z612,Z612⟩,⟨Z1492,(R (R Z5736 u42 42) u106 106),Z1492,Z1492⟩,⟨(R u113 Z2569 113),Z6872,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z759 15),Z4910,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6056,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u127 Z2847 127),Z7482,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3811,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1084,Z5147,Z1084,Z1084⟩,⟨(R Z2107 u42 42),(R (R Z6361 u24 24) u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3085,Z7567,Z3085,Z3085⟩⟩,⟨⟨(R Z506 u90 90),Z4184,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1364,(R (R (R Z5491 u42 42) u106 106) u120 120),Z1364,Z1364⟩,⟨(R (R Z2374 u38 38) u42 42),Z6568,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3220⟩,⟨⟨(R u79 Z647 79),(R Z4680 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,(R (R (R Z5822 u42 42) u103 103) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2621 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3359⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨(R u49 (R u1 Z831 1) 49),Z4953,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z6114 u24 24) u88 88),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u49 Z2930 49),(R (R Z7507 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z290,Z3860,Z290,Z290⟩,⟨(R Z1126 u88 88),Z5192,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2204,(R (R Z6392 u24 24) u88 88),Z2204,Z2204⟩,⟨Z3111,Z7655,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z544 79),Z4312,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u26 Z1398 26),(R (R Z5637 u42 42) u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2477,Z6676,Z2477,Z2477⟩,(R u63 Z3247 63)⟩,⟨⟨Z688,(R (R (R Z4744 u42 42) u72 72) u106 106),Z688,Z688⟩,⟨Z1536,(R (R (R Z5851 u42 42) u106 106) u120 120),Z1536,Z1536⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z7089 u24 24) u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3432⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨(R Z969 u81 81),(R (R Z5036 u42 42) u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1906 102),(R (R Z6240 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u26 Z2978 26),(R (R Z7525 u24 24) u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z364,Z3883,Z364,Z364⟩,⟨(R u26 Z1239 26),(R (R Z5366 u42 42) u106 106),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2261,Z6450,Z2261,Z2261⟩,⟨(R u63 Z3139 63),Z7700,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z583,(R Z4484 u103 103),Z583,Z583⟩,⟨Z1439,(R (R Z5692 u42 42) u106 106),Z1439,Z1439⟩,⟨(R u113 Z2528 113),Z6791,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3263 127)⟩,⟨⟨Z709,(R (R Z4795 u72 72) u112 112),Z709,Z709⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5899 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2724,(R (R Z7293 u24 24) u88 88),Z2724,Z2724⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z745 79),(R (R (R (R Z4885 u42 42) u72 72) u106 106) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6008,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2779 u38 38),(R (R Z7403 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z207 1),Z3769,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1053,Z5116,Z1053,Z1053⟩,⟨(R u102 Z1969 102),Z6336,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z3051 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4104,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1300 26),(R (R Z5436 u42 42) u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2344,Z6528,Z2344,Z2344⟩,Z3199⟩,⟨⟨Z616,(R (R Z4653 u42 42) u106 106),Z616,Z616⟩,⟨Z1497,(R Z5743 u112 112),Z1497,Z1497⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6922,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z763 15),(R Z4917 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1789 u36 36),Z6068,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2870,(R (R Z7492 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨Z250,Z3817,Z250,Z250⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R (R Z5174 u42 42) u106 106) u112 112),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2125,(R (R Z6368 u24 24) u88 88),Z2125,Z2125⟩,⟨Z3091,Z7587,Z3091,Z3091⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4267,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1371,Z5587,Z1371,Z1371⟩,⟨(R u102 Z2394 102),Z6588,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3224⟩,⟨⟨(R u79 Z658 79),Z4704,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1514,(R (R (R Z5839 u42 42) u106 106) u112 112),Z1514,Z1514⟩,⟨(R u113 Z2632 113),Z6973,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R Z4984 u42 42) u106 106),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u100 Z1860 100),Z6126,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2946 113),(R (R Z7511 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨(R Z1154 u24 24),Z5341,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2223,(R (R Z6397 u24 24) u88 88),Z2223,Z2223⟩,⟨Z3118,Z7663,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4344 u42 42) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1406 26),(R Z5649 u112 112),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2510 49),Z6700,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3251 127)⟩,⟨⟨Z692,(R Z4755 u72 72),Z692,Z692⟩,⟨Z1546,(R Z5860 u120 120),Z1546,Z1546⟩,⟨(R u100 Z2687 100),(R (R Z7093 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3437⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3726,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1004 84),(R (R Z5040 u42 42) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6256,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3002,(R (R Z7529 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z3992 u72 72),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1254,Z5371,Z1254,Z1254⟩,⟨(R u100 Z2276 100),Z6460,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3153 127),Z7766,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z590,(R Z4500 u112 112),Z590,Z590⟩,⟨Z1452,(R (R Z5702 u112 112) u120 120),Z1452,Z1452⟩,⟨(R u113 Z2534 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3267 63)⟩,⟨⟨Z715,(R Z4827 u72 72),Z715,Z715⟩,⟨(R Z1627 u24 24),Z5930,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2733 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z749 79),(R Z4893 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6028,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2798 102),(R (R Z7409 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1063,(R Z5134 u112 112),Z1063,Z1063⟩,⟨(R Z1999 u40 40),(R (R Z6350 u24 24) u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3062 127),(R (R Z7559 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,Z4140,Z459,Z459⟩,⟨(R u26 (R Z1309 u18 18) 26),(R Z5456 u103 103),(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2351,Z6540,Z2351,Z2351⟩,Z3208⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4660 u42 42) u106 106) u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1502,(R Z5750 u120 120),Z1502,Z1502⟩,⟨Z2594,(R (R Z6947 u24 24) u88 88),Z2594,Z2594⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z767 15),Z4939,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6088,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7498 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z269 u38 38),Z3829,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u82 Z1108 82),(R Z5179 u112 112),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2133 u106 106),(R (R Z6381 u24 24) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3099,Z7626,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z517 15),(R Z4284 u103 103),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1388,(R Z5604 u112 112),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6612,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3228⟩,⟨⟨Z676,(R Z4720 u112 112),Z676,Z676⟩,⟨(R u26 Z1518 26),(R (R (R Z5843 u42 42) u106 106) u112 112),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2636 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z938 u20 20),(R (R Z4995 u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1864 100),Z6136,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2955 113),(R (R Z7516 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3875,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1174,Z5350,Z1174,Z1174⟩,⟨Z2237,Z6410,Z2237,Z2237⟩,⟨Z3122,Z7680,Z3122,Z3122⟩⟩,⟨⟨Z567,(R Z4440 u103 103),Z567,Z567⟩,⟨(R u84 Z1425 84),(R Z5659 u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 Z2516 49),Z6712,(R u49 Z2516 49),(R u49 Z2516 49)⟩,(R u127 Z3255 127)⟩,⟨⟨Z696,(R (R Z4764 u72 72) u112 112),Z696,Z696⟩,⟨(R Z1551 u90 90),(R Z5865 u112 112),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2700,Z7107,Z2700,Z2700⟩,Z3456⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3746,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z5050,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u102 Z1956 102),Z6276,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7534 u24 24) u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4036 u72 72) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1280,(R (R Z5397 u42 42) u106 106),Z1280,Z1280⟩,⟨(R (R Z2291 u106 106) u112 112),Z6476,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u127 Z3164 127),Z7852,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z601,(R (R Z4525 u42 42) u106 106),Z601,Z601⟩,⟨Z1469,(R Z5706 u120 120),Z1469,Z1469⟩,⟨Z2541,(R (R Z6801 u24 24) u88 88),Z2541,Z2541⟩,(R u63 Z3271 63)⟩,⟨⟨Z719,(R (R Z4835 u72 72) u120 120),Z719,Z719⟩,⟨(R Z1631 u24 24),Z5956,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2744 113),(R (R Z7315 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z753 79),(R (R Z4901 u72 72) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6045 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),Z7445,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1072 u81 81),Z5142,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2096,(R (R Z6356 u24 24) u88 88),Z2096,Z2096⟩,⟨Z3073,(R (R Z7563 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4164 u42 42) u106 106),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1341,(R (R Z5484 u103 103) u112 112),Z1341,Z1341⟩,⟨(R (R Z2369 u38 38) u42 42),Z6558,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3214⟩,⟨⟨(R u15 Z631 15),(R (R Z4665 u42 42) u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u26 Z1506 26),(R (R (R Z5818 u42 42) u103 103) u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2598 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3641,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z790 79),Z4947,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6100,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2920 49),(R (R Z7502 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3847,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1112,(R Z5188 u112 112),Z1112,Z1112⟩,⟨Z2191,(R (R Z6386 u24 24) u88 88),Z2191,Z2191⟩,⟨Z3106,Z7639,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z525 15),Z4296,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1393,(R (R Z5633 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6656,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3234 63)⟩,⟨⟨Z682,(R Z4733 u72 72),Z682,Z682⟩,⟨Z1529,(R (R (R (R Z5847 u42 42) u106 106) u112 112) u120 120),Z1529,Z1529⟩,⟨(R Z2668 u36 36),(R (R Z7084 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z949 84),(R Z5008 u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1891,Z6166,Z1891,Z1891⟩,⟨Z2965,(R (R Z7520 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),Z3879,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),Z5357,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2242,Z6428,Z2242,Z2242⟩,⟨(R u63 Z3127 63),Z7685,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z579,(R Z4456 u112 112),Z579,Z579⟩,⟨(R u84 Z1429 84),(R (R Z5688 u42 42) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2524 49),Z6729,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3259 127)⟩,⟨⟨Z704,(R Z4788 u72 72),Z704,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5870 u112 112) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),Z7124,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3759,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1025,Z5056,Z1025,Z1025⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z6294 u24 24) u88 88),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z3019 63),(R (R Z7538 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4060,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5401 u42 42) u106 106),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2302,Z6492,Z2302,Z2302⟩,Z3182⟩,⟨⟨Z605,(R Z4539 u112 112),Z605,Z605⟩,⟨Z1479,(R (R Z5732 u42 42) u106 106),Z1479,Z1479⟩,⟨(R u49 Z2546 49),(R (R Z6805 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3291 127)⟩,⟨⟨Z723,(R (R Z4846 u72 72) u120 120),Z723,Z723⟩,⟨(R Z1654 u88 88),(R (R Z5976 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2755,(R (R Z7319 u24 24) u88 88),Z2755,Z2755⟩,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z742 79),(R (R (R (R Z4876 u42 42) u72 72) u103 103) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5992,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2776 u38 38),(R (R Z7400 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z199 1),Z3764,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1049,(R Z5085 u120 120),Z1049,Z1049⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6312,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z3045 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4095 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1294 26),(R Z5413 u112 112),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2314,Z6516,Z2314,Z2314⟩,Z3195⟩,⟨⟨Z613,(R Z4647 u103 103),Z613,Z613⟩,⟨Z1494,(R (R Z5737 u42 42) u106 106),Z1494,Z1494⟩,⟨(R u113 Z2570 113),Z6879,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3318⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3615,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z760 15),(R (R Z4914 u42 42) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,Z6060,Z1765,Z1765⟩,⟨(R u127 Z2850 127),(R (R Z7489 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z3813,Z244,Z244⟩,⟨Z1085,(R (R (R Z5165 u42 42) u103 103) u106 106),Z1085,Z1085⟩,⟨(R Z2108 u42 42),(R (R Z6362 u24 24) u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3086,Z7573,Z3086,Z3086⟩⟩,⟨⟨(R Z507 u106 106),Z4188,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1366,(R (R Z5492 u42 42) u106 106),Z1366,Z1366⟩,⟨(R u102 Z2382 102),Z6572,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3221⟩,⟨⟨(R u79 Z648 79),(R Z4684 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1511 26),(R (R Z5828 u103 103) u112 112),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2622 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 (R u82 Z902 82) 84),(R (R Z4959 u42 42) u106 106),(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z6116 u24 24) u88 88),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u49 Z2932 49),(R (R Z7508 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3861,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1129,Z5316,Z1129,Z1129⟩,⟨Z2212,(R (R Z6393 u24 24) u88 88),Z2212,Z2212⟩,⟨Z3112,Z7656,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z545 79),(R Z4340 u103 103),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1400,(R Z5640 u120 120),Z1400,Z1400⟩,⟨(R Z2478 u40 40),Z6684,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3248 127)⟩,⟨⟨Z689,(R (R Z4747 u72 72) u112 112),Z689,Z689⟩,⟨Z1540,(R (R Z5852 u42 42) u106 106),Z1540,Z1540⟩,⟨(R u100 Z2681 100),(R (R Z7090 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3433⟩⟩,⟨⟨⟨Z146,Z3722,Z146,Z146⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z5037 u42 42) u106 106),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u102 Z1907 102),Z6244,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u26 Z2983 26),(R (R Z7526 u24 24) u88 88),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R Z375 u40 40),Z3884,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1241 26),Z5367,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6452,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3140 63),Z7718,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z585,(R (R Z4488 u42 42) u106 106),Z585,Z585⟩,⟨(R u84 Z1440 84),(R Z5695 u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2530 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3264⟩,⟨⟨Z711,(R Z4797 u72 72),Z711,Z711⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5902,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2727 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z746 79),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6012,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2787 102),(R (R Z7406 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z211 1),Z3771,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1057,(R (R Z5120 u42 42) u106 106),Z1057,Z1057⟩,⟨(R u102 Z1975 102),Z6344,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z3056 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4108 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1301 26),Z5441,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2345,Z6530,Z2345,Z2345⟩,Z3200⟩,⟨⟨Z617,(R (R Z4656 u42 42) u106 106),Z617,Z617⟩,⟨Z1499,(R (R Z5747 u112 112) u120 120),Z1499,Z1499⟩,⟨(R u113 Z2575 113),Z6923,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z764 15),Z4919,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1799 100),Z6072,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2881 u24 24),(R (R Z7493 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z258,Z3823,Z258,Z258⟩,⟨(R Z1100 u24 24),(R (R (R Z5175 u42 42) u106 106) u120 120),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2128,(R (R Z6372 u24 24) u88 88),Z2128,Z2128⟩,⟨Z3092,Z7591,Z3092,Z3092⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4268,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1375,(R Z5594 u112 112),Z1375,Z1375⟩,⟨(R (R Z2397 u106 106) u112 112),Z6596,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3225⟩,⟨⟨(R u79 Z659 79),Z4708,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1515,(R (R (R Z5840 u42 42) u106 106) u120 120),Z1515,Z1515⟩,⟨(R u113 Z2633 113),Z6977,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z917,(R Z4987 u112 112),Z917,Z917⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6128,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2947 113),(R (R Z7512 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3868,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1167,(R (R Z5345 u42 42) u106 106),Z1167,Z1167⟩,⟨Z2229,(R (R Z6398 u24 24) u88 88),Z2229,Z2229⟩,⟨Z3119,Z7664,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z556 79),(R Z4356 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1407 26),(R Z5650 u120 120),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2511 49),Z6702,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3252 127)⟩,⟨⟨Z693,(R Z4756 u72 72),Z693,Z693⟩,⟨(R Z1547 u90 90),(R Z5861 u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u84 Z2688 84),(R (R Z7094 u24 24) u88 88),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3451⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3729,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1005 84),(R (R Z5041 u42 42) u106 106),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6260,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z3012 u106 106),(R (R Z7530 u24 24) u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z406,(R (R Z4020 u72 72) u103 103),Z406,Z406⟩,⟨Z1273,Z5372,Z1273,Z1273⟩,⟨(R u100 Z2277 100),Z6464,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3154 127),Z7767,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z593,(R Z4504 u120 120),Z593,Z593⟩,⟨Z1465,(R Z5703 u112 112),Z1465,Z1465⟩,⟨(R u113 Z2535 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u63 Z3268 63)⟩,⟨⟨Z716,(R (R (R Z4831 u42 42) u72 72) u106 106),Z716,Z716⟩,⟨(R Z1628 u24 24),Z5934,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2738 113),(R (R Z7311 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z750 79),(R (R Z4894 u72 72) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨(R u102 Z2799 102),(R (R Z7410 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3794,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1064,(R Z5135 u120 120),Z1064,Z1064⟩,⟨(R Z2001 u40 40),(R (R Z6352 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3063 127),(R (R Z7560 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u26 Z462 26),Z4144,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 (R Z1310 u18 18) 26),(R (R Z5457 u42 42) u106 106),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2352,Z6548,Z2352,Z2352⟩,Z3209⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4661 u42 42) u106 106) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,(R Z5751 u120 120),Z1503,Z1503⟩,⟨(R u49 Z2595 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z768 15),Z4941,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1846 100),Z6090,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7499 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z270 u38 38),Z3830,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u82 Z1109 82),(R Z5184 u120 120),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z2134 u106 106),(R (R Z6382 u24 24) u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3100,Z7634,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4288 u42 42) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1389,(R Z5605 u120 120),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6616,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3229⟩,⟨⟨Z678,(R Z4724 u120 120),Z678,Z678⟩,⟨(R u26 Z1519 26),(R (R (R Z5844 u42 42) u106 106) u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2645,(R (R Z7068 u24 24) u88 88),Z2645,Z2645⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z940 u20 20),Z4996,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1868 100),Z6152,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2956 113),(R (R Z7517 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3876,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1176 u88 88),Z5351,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2238,Z6412,Z2238,Z2238⟩,⟨Z3123,Z7682,Z3123,Z3123⟩⟩,⟨⟨Z573,(R (R Z4444 u42 42) u106 106),Z573,Z573⟩,⟨Z1426,(R Z5660 u120 120),Z1426,Z1426⟩,⟨(R u49 Z2517 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,(R u127 Z3256 127)⟩,⟨⟨Z697,(R Z4766 u72 72),Z697,Z697⟩,⟨(R Z1552 u90 90),(R Z5867 u120 120),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2701 49),Z7120,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3749,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z5052 u112 112),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R u102 Z1957 102),Z6280,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7535 u24 24) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4040 u72 72) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5398 u42 42) u106 106),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2295,Z6482,Z2295,Z2295⟩,(R u127 Z3165 127)⟩,⟨⟨Z602,(R (R Z4527 u42 42) u106 106),Z602,Z602⟩,⟨Z1470,Z5707,Z1470,Z1470⟩,⟨(R u49 Z2542 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3272 63)⟩,⟨⟨Z720,(R Z4836 u72 72),Z720,Z720⟩,⟨Z1644,Z5960,Z1644,Z1644⟩,⟨(R u113 Z2745 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z755 79),(R (R Z4902 u72 72) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6046 u24 24) u88 88),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z2815 63),Z7456,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1074 u81 81),(R Z5144 u112 112),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2102,(R (R Z6357 u24 24) u88 88),Z2102,Z2102⟩,⟨Z3079,(R (R Z7564 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R Z481 u42 42),Z4172,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1343,(R (R Z5488 u42 42) u106 106),Z1343,Z1343⟩,⟨(R (R Z2370 u38 38) u42 42),Z6562,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3215⟩,⟨⟨(R u15 Z634 15),(R (R Z4668 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1507 26),(R (R (R (R Z5819 u42 42) u103 103) u106 106) u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2607 49),(R (R Z6953 u24 24) u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3642,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z810 u72 72) u112 112),(R Z4948 u112 112),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6108,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2921 49),(R (R Z7503 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z281,Z3848,Z281,Z281⟩,⟨(R u82 Z1119 82),(R Z5189 u112 112),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2192,(R (R Z6388 u24 24) u88 88),Z2192,Z2192⟩,⟨Z3108,Z7641,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z531 15),(R Z4300 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1394,(R (R (R Z5634 u42 42) u106 106) u112 112),Z1394,Z1394⟩,⟨Z2467,Z6660,Z2467,Z2467⟩,(R u63 Z3237 63)⟩,⟨⟨Z684,(R Z4735 u72 72),Z684,Z684⟩,⟨Z1530,(R (R (R Z5848 u42 42) u106 106) u112 112),Z1530,Z1530⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z7085 u24 24) u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3697,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z950 84),(R Z5009 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1894 u38 38),Z6168,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2966,(R (R Z7521 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z343 79),Z3880,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,(R Z5359 u112 112),Z1235,Z1235⟩,⟨Z2248,Z6436,Z2248,Z2248⟩,⟨(R u63 Z3128 63),Z7687,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z580,(R Z4460 u120 120),Z580,Z580⟩,⟨Z1430,(R (R (R Z5689 u42 42) u106 106) u112 112),Z1430,Z1430⟩,⟨(R u113 Z2525 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3260 127)⟩,⟨⟨Z705,(R (R (R Z4792 u42 42) u72 72) u106 106),Z705,Z705⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5871 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2712 49),Z7127,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3760,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1037,Z5077,Z1037,Z1037⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z6296 u24 24) u88 88),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u63 Z3024 63),(R (R Z7541 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4072,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1287 u81 81),(R (R Z5402 u42 42) u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2303,Z6494,Z2303,Z2303⟩,Z3185⟩,⟨⟨Z606,(R (R (R Z4624 u42 42) u103 103) u106 106),Z606,Z606⟩,⟨Z1480,(R (R Z5733 u42 42) u106 106),Z1480,Z1480⟩,⟨(R u49 Z2547 49),Z6824,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z726 15),(R Z4848 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1655,Z5980,Z1655,Z1655⟩,⟨Z2757,Z7348,Z2757,Z2757⟩,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3564,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z743 79),(R (R (R Z4883 u42 42) u72 72) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5996,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2777 u38 38),(R (R Z7401 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3765,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1051,Z5087,Z1051,Z1051⟩,⟨(R u102 Z1967 102),Z6320,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z3049 127),(R (R Z7552 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4096 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1295 26),(R Z5414 u112 112),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2342,Z6520,Z2342,Z2342⟩,Z3196⟩,⟨⟨Z614,(R Z4648 u103 103),Z614,Z614⟩,⟨Z1495,(R Z5739 u112 112),Z1495,Z1495⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z6887 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3319⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨(R u15 Z761 15),Z4915,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1783,Z6062,Z1783,Z1783⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7490 u24 24) u88 88),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z247,Z3814,Z247,Z247⟩,⟨Z1086,(R (R Z5172 u42 42) u106 106),Z1086,Z1086⟩,⟨Z2121,(R (R Z6364 u24 24) u88 88),Z2121,Z2121⟩,⟨Z3087,Z7574,Z3087,Z3087⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4264,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1369,(R (R Z5493 u42 42) u106 106),Z1369,Z1369⟩,⟨(R u102 Z2383 102),Z6580,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3222⟩,⟨⟨(R u79 Z656 79),Z4692,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1512 26),(R (R Z5833 u103 103) u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2623 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 (R u82 Z903 82) 84),Z4964,(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨(R u100 Z1858 100),Z6120,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2940 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3863,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1142,(R (R Z5320 u42 42) u106 106),Z1142,Z1142⟩,⟨Z2214,(R (R Z6394 u24 24) u88 88),Z2214,Z2214⟩,⟨Z3113,Z7657,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4341 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1401,(R (R Z5647 u112 112) u120 120),Z1401,Z1401⟩,⟨(R Z2479 u40 40),Z6688,(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u127 Z3249 127)⟩,⟨⟨Z690,(R Z4749 u72 72),Z690,Z690⟩,⟨Z1541,(R Z5858 u112 112),Z1541,Z1541⟩,⟨(R u84 Z2682 84),(R (R Z7091 u24 24) u88 88),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3434⟩⟩,⟨⟨⟨Z152,Z3724,Z152,Z152⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R (R Z5038 u42 42) u106 106) u112 112),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R Z1923 u103 103),Z6248,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R Z2986 u42 42),(R (R Z7527 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3885,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1245 26),(R Z5369 u112 112),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6454,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3151 127),Z7726,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z587,Z4492,Z587,Z587⟩,⟨(R Z1443 u90 90),Z5697,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2531 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3265 63)⟩,⟨⟨Z712,(R Z4798 u72 72),Z712,Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5918,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2731 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z747 79),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6016,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2789 102),(R (R Z7407 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u1 Z212 1),Z3773,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1058,(R Z5124 u120 120),Z1058,Z1058⟩,⟨Z1989,Z6346,Z1989,Z1989⟩,⟨(R u127 Z3057 127),(R (R Z7557 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4116,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1304 26),(R (R Z5447 u42 42) u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2347,Z6532,Z2347,Z2347⟩,Z3201⟩,⟨⟨Z618,(R (R (R Z4657 u42 42) u106 106) u112 112),Z618,Z618⟩,⟨Z1500,(R Z5748 u112 112),Z1500,Z1500⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6932 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z765 15),Z4920,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1800 100),Z6080,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7496 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z259,Z3826,Z259,Z259⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5176 u42 42) u106 106),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2130 u106 106),(R (R Z6378 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3094,Z7594,Z3094,Z3094⟩⟩,⟨⟨Z512,Z4269,Z512,Z512⟩,⟨Z1381,(R Z5595 u120 120),Z1381,Z1381⟩,⟨Z2401,Z6600,Z2401,Z2401⟩,Z3226⟩,⟨⟨(R u79 Z660 79),(R (R Z4712 u112 112) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1516,(R (R Z5841 u42 42) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2634 113),Z6979,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z934,(R Z4988 u120 120),Z934,Z934⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6130,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2952 113),(R (R Z7513 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3873,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1168,Z5346,Z1168,Z1168⟩,⟨Z2230,(R (R Z6400 u24 24) u88 88),Z2230,Z2230⟩,⟨Z3120,Z7674,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z557 79),(R Z4360 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1410 26),(R Z5651 u120 120),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2514 49),Z6706,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3253 127)⟩,⟨⟨Z694,(R Z4757 u72 72),Z694,Z694⟩,⟨(R Z1548 u90 90),(R (R Z5863 u112 112) u120 120),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z7096,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,Z3452⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3742,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1006 84),Z5046,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6264,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z3013 u90 90),(R (R Z7531 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4024 u42 42) u72 72) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1274,(R (R (R Z5390 u42 42) u103 103) u106 106),Z1274,Z1274⟩,⟨Z2278,Z6472,Z2278,Z2278⟩,⟨(R u127 Z3162 127),Z7768,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z594,Z4508,Z594,Z594⟩,⟨Z1467,(R Z5704 u112 112),Z1467,Z1467⟩,⟨(R u113 Z2537 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3269 63)⟩,⟨⟨Z717,(R Z4832 u72 72),Z717,Z717⟩,⟨Z1629,Z5950,Z1629,Z1629⟩,⟨(R u113 Z2739 113),(R (R Z7312 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z751 79),(R (R Z4899 u72 72) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6040,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2801 u120 120),Z7429,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3795,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1070 u81 81),Z5137,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2002 u40 40),(R (R Z6353 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3068,(R (R Z7561 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4161 u42 42) u106 106),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1311 26),(R Z5460 u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2358,Z6552,Z2358,Z2358⟩,Z3210⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4663 u42 42) u106 106) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,Z5752,Z1504,Z1504⟩,⟨(R u49 Z2596 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3637,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z785 79),(R Z4944 u103 103),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1847 100),Z6096,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2912,(R (R Z7500 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z271 u38 38),Z3831,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1110,Z5185,Z1110,Z1110⟩,⟨Z2135,(R (R Z6383 u24 24) u88 88),Z2135,Z2135⟩,⟨Z3101,Z7637,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z519 15),Z4292,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1390,Z5606,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6624,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3232 63)⟩,⟨⟨Z679,(R Z4728 u120 120),Z679,Z679⟩,⟨Z1520,(R (R Z5845 u42 42) u106 106),Z1520,Z1520⟩,⟨Z2647,(R (R Z7082 u24 24) u88 88),Z2647,Z2647⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z941 u20 20),(R Z4998 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1871,Z6156,Z1871,Z1871⟩,⟨(R u113 Z2958 113),(R (R Z7518 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3877,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1177 u88 88),Z5352,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2240,Z6416,Z2240,Z2240⟩,⟨Z3124,Z7683,Z3124,Z3124⟩⟩,⟨⟨Z574,Z4448,Z574,Z574⟩,⟨Z1427,Z5661,Z1427,Z1427⟩,⟨(R u49 Z2518 49),Z6719,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3257 127)⟩,⟨⟨Z702,(R Z4786 u72 72),Z702,Z702⟩,⟨Z1553,Z5868,Z1553,Z1553⟩,⟨(R u49 Z2705 49),Z7122,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z3756,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z5053 u112 112),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u102 Z1958 102),Z6288,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7536 u24 24) u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4044 u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z5399 u42 42) u106 106) u112 112),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2300,Z6488,Z2300,Z2300⟩,(R u127 Z3166 127)⟩,⟨⟨Z603,(R (R Z4528 u42 42) u106 106),Z603,Z603⟩,⟨Z1471,(R (R (R Z5725 u42 42) u103 103) u106 106),Z1471,Z1471⟩,⟨(R u49 Z2543 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3273 63)⟩,⟨⟨Z721,(R (R (R Z4842 u42 42) u72 72) u106 106),Z721,Z721⟩,⟨Z1645,Z5968,Z1645,Z1645⟩,⟨Z2750,(R (R Z7317 u24 24) u88 88),Z2750,Z2750⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z757 79),(R Z4903 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6048 u24 24) u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2820 63),Z7467,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3808,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1075 u81 81),(R Z5145 u120 120),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2104 u42 42),(R (R Z6358 u24 24) u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3080,(R (R Z7565 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z486,(R Z4176 u112 112),Z486,Z486⟩,⟨Z1356,(R (R Z5489 u42 42) u106 106),Z1356,Z1356⟩,⟨(R Z2372 u38 38),Z6564,(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3216⟩,⟨⟨(R u79 Z645 79),(R (R Z4672 u42 42) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1508,(R (R (R (R Z5820 u42 42) u103 103) u106 106) u120 120),Z1508,Z1508⟩,⟨(R u49 Z2609 49),(R (R Z6954 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4950,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1853 100),Z6112,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2927 49),(R (R Z7504 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3854,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u82 Z1120 82),(R Z5190 u120 120),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2193,(R (R Z6389 u24 24) u88 88),Z2193,Z2193⟩,⟨Z3109,Z7642,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z539 79),Z4309,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u26 Z1395 26),(R (R (R Z5635 u42 42) u106 106) u120 120),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2475 u40 40),Z6668,(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u63 Z3238 63)⟩,⟨⟨Z685,(R Z4738 u72 72),Z685,Z685⟩,⟨Z1534,(R (R (R Z5849 u42 42) u106 106) u112 112),Z1534,Z1534⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z7086 u24 24) u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z951 84),Z5010,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1896 u38 38),(R (R Z6237 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u26 Z2969 26),(R (R Z7522 u24 24) u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3881,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u26 Z1236 26),Z5361,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2249,Z6438,Z2249,Z2249⟩,⟨(R u63 Z3137 63),Z7694,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z581,Z4464,Z581,Z581⟩,⟨(R u84 Z1437 84),(R (R (R Z5690 u42 42) u106 106) u120 120),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u113 Z2526 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3261 127)⟩,⟨⟨Z706,(R Z4793 u72 72),Z706,Z706⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5872 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2717 49),Z7135,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3761,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1038,(R (R Z5081 u42 42) u106 106),Z1038,Z1038⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6304,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z3025 63),(R (R Z7542 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4076,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1289 26),Z5407,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2304,Z6496,Z2304,Z2304⟩,Z3188⟩,⟨⟨Z607,(R (R Z4636 u103 103) u112 112),Z607,Z607⟩,⟨Z1481,(R (R (R Z5734 u42 42) u106 106) u112 112),Z1481,Z1481⟩,⟨(R u49 Z2549 49),Z6825,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4852 u42 42) u72 72) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1656 u88 88),Z5984,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2764,Z7353,Z2764,Z2764⟩,Z3540⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34742 ok34742)
