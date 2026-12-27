import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s37159 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105569) (lf 6936642381429482881036) (lf 57349)) (node (lf 3825541159) (lf 131952334995508) (lf 7674692302657953431590) (lf 3825541159)) (node (lf 8634058124478159274122) (lf 7822203205952626606120) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1892455) (lf 9150548940839411433544) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3195205) (lf 9002902897670079692812) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 1117024662070427760) (lf 7453376416366379712562) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 7822203208151649861676) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 1004406080392364044) (lf 7584211047) (lf 7584211047))) (node (node (lf 14295474325) (lf 3277173) (lf 9002812830075578630164) (lf 14295474325)) (node (lf 101717107859607) (lf 1008906378532012048) (lf 1044938474891575356) (lf 101717107859607)) (node (lf 53332287348821) (lf 900815587817979950) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641205973) (lf 1004411579695415334) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 990895282651824268) (lf 1116999920441557020) (lf 6936777502612443775012) (lf 990895282651824268)) (node (lf 139100905906333) (lf 9150359765465805717532) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103053717661) (lf 1008919572671742004) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250203) (lf 1004418178912763974) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1597575) (lf 3195157) (lf 7674584201973245181964) (lf 1597575)) (node (lf 15637881001) (lf 963877535123947578) (lf 945847188461338662) (lf 15637881001)) (node (lf 61028331806791) (lf 1134999473396023336) (lf 61028331806791) (lf 61028331806791)) (node (lf 66528037642341) (lf 8265123242996786741326) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 94567463469188) (lf 3457359) (lf 9002956940865608237068) (lf 94567463469188)) (node (lf 3020234769) (lf 819747494782369808) (lf 1044932977333436466) (lf 3020234769)) (node (lf 8929206034056162730178) (lf 1135001672419278892) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7584211053) (lf 122604942622732) (lf 7584211053) (lf 7584211053))) (node (node (lf 14429905047) (lf 3539325) (lf 7453376399873705295892) (lf 14429905047)) (node (lf 12416639145) (lf 954876376337989648) (lf 936859779073704010) (lf 12416639145)) (node (lf 51133398278219) (lf 9297996778346138517550) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130775) (lf 891806191083634730) (lf 16712130775) (lf 16712130775))) (node (node (lf 122056126677134) (lf 1008898686447255592) (lf 8560118002699601379364) (lf 122056126677134)) (node (lf 1459221260487163908) (lf 1008892084880834588) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1843297) (lf 1117012562409111604) (lf 1843297) (lf 1843297)) (node (lf 139105067245757) (lf 1044946171204460618) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 7305676342096147333132) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 963883583041880142) (lf 8560136020396645777450) (lf 8633913990596238000266)) (node (lf 8781650092566125265038) (lf 8043681228427855724584) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132506789388489) (lf 9298276022413756923988) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 927837190347636870) (lf 3342681) (lf 7453223277486374420500) (lf 927837190347636870)) (node (lf 31339638579237) (lf 954857684640038928) (lf 8560226100085774745656) (lf 31339638579237)) (node (lf 7852466261) (lf 7822320301741961707564) (lf 7852466261) (lf 7852466261)) (node (lf 7852679251) (lf 936830092729516052) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537361547) (lf 107214597963792) (lf 8560235087493820203028) (lf 10537361547)) (node (lf 103916399648923) (lf 1008926169741606928) (lf 945870278205522000) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 9298167915131978907694) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955258445950943320) (lf 97862910935090) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 88253503491431971867082756) (lf 963877534184423468) (lf 909817290588504100) (lf 88253503491431971867082756)) (node (lf 8486466157489772093634) (lf 9298086840443081441308) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13060808272824844976162) (lf 9150539923744552026166) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 1007711) (lf 1098992666073096272) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 828739303156154380) (lf 13356032135)) (node (lf 7315365933) (lf 1008923975214694486) (lf 1098971775352274986) (lf 7315365933)) (node (lf 7584096337) (lf 9298122875837170237480) (lf 7584096337) (lf 7584096337)) (node (lf 8255266891) (lf 9298276037806919712880) (lf 8255266891) (lf 8255266891))) (node (node (lf 14161436819) (lf 3178857) (lf 6567806583544469602324) (lf 14161436819)) (node (lf 64325524299813) (lf 1080959575597105168) (lf 7453376421863937851452) (lf 64325524299813)) (node (lf 134155184283796) (lf 8043744281021662281772) (lf 134155184283796) (lf 134155184283796)) (node (lf 2007157) (lf 891802892548751396) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663780156267462668) (lf 138549404860432) (lf 7305658340891777351716) (lf 85837127663780156267462668)) (node (lf 68723570860085) (lf 7822176177757792567324) (lf 1044950569519480914) (lf 68723570860085)) (node (lf 8389402717) (lf 981886979388424244) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933496) (lf 122607895412792) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88859811120685952419553314) (lf 981880387217866798) (lf 9003001990056021557284) (lf 88859811120685952419553314)) (node (lf 14027399367) (lf 6715389554328785485864) (lf 14027399367) (lf 14027399367)) (node (lf 8929278100447367282850) (lf 9150566947541339553850) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 14966161496) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 90119) (lf 3219847) (lf 7748299120674179547148) (lf 90119)) (node (lf 7046766629) (lf 138551552344116) (lf 9002857875967457067046) (lf 7046766629)) (node (lf 893003) (lf 9150368779262130241576) (lf 893003) (lf 893003)) (node (lf 6912794663) (lf 9150593976835685220424) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3342661) (lf 8117477196528920117260) (lf 1155085)) (node (lf 131403384938639) (lf 1135043458626453624) (lf 8117477217419641045042) (lf 131403384938639)) (node (lf 12470404365078758055954) (lf 8855220876281263800364) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16175194347) (lf 1004413776973873164) (lf 16175194347) (lf 16175194347))) (node (node (lf 3691175955) (lf 3408249) (lf 828743701202665492) (lf 3691175955)) (node (lf 135801968418967) (lf 954865381221548048) (lf 8560199086184591867974) (lf 135801968418967)) (node (lf 66526963769431) (lf 1008901980485484590) (lf 66526963769431) (lf 66526963769431)) (node (lf 1135043461982863572) (lf 1004418176765280294) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 221207) (lf 878296496611885096) (lf 7748434241857140441124) (lf 221207)) (node (lf 516143) (lf 7822203199355556839452) (lf 516143) (lf 516143)) (node (lf 1135030266232520860) (lf 963886874261880884) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2072701) (lf 1004423676470984774) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335443) (lf 3375389) (lf 738667311950757900) (lf 1335443)) (node (lf 32438613270539) (lf 1080971125435793466) (lf 990883184735125542) (lf 32438613270539)) (node (lf 114912858300615) (lf 8264961092519480180776) (lf 114912858300615) (lf 114912858300615)) (node (lf 66527500509225) (lf 9298239990318203011150) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1171471) (lf 3195219) (lf 1098955282677694476) (lf 1171471)) (node (lf 1369155862459154472) (lf 954855485616750608) (lf 8560136028093227171896) (lf 1369155862459154472)) (node (lf 8929206034056095482002) (lf 7822239236948668891180) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7584194641) (lf 1004392886789505044) (lf 7584194641) (lf 7584194641))) (node (node (lf 1515669) (lf 3441023) (lf 7674755343157132083220) (lf 1515669)) (node (lf 16711622839) (lf 1117005965339246608) (lf 8560235117180634153034) (lf 16711622839)) (node (lf 121510733439179) (lf 9150485876150976970798) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781975) (lf 122606955724842) (lf 16577781975) (lf 16577781975))) (node (node (lf 303139) (lf 1116985077504344104) (lf 846766895805202468) (lf 303139)) (node (lf 47833655336967) (lf 7379517370382741323804) (lf 47833655336967) (lf 47833655336967)) (node (lf 106390194929471084095471648) (lf 1135030259721961524) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 141304224522429) (lf 122609103372362) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4764852231) (lf 3162407) (lf 765688909715030028) (lf 4764852231)) (node (lf 4094009387) (lf 1080977173353726030) (lf 909820590465564714) (lf 4094009387)) (node (lf 6510223439) (lf 9298059825442386935848) (lf 6510223439) (lf 6510223439)) (node (lf 136905372803273) (lf 9150593984532266614870) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1204243) (lf 3539291) (lf 738671709997269012) (lf 1204243)) (node (lf 33538661834773) (lf 1080958476085461008) (lf 8117513249515194957880) (lf 33538661834773)) (node (lf 6241820693) (lf 8855337969871575646252) (lf 6241820693) (lf 6241820693)) (node (lf 7718199347) (lf 81370236518420) (lf 7718199347) (lf 7718199347))) (node (node (lf 14698111123) (lf 109964249595920) (lf 1044916484390453268) (lf 14698111123)) (node (lf 138001394393243) (lf 1080987063388209168) (lf 1098992666073038928) (lf 138001394393243)) (node (lf 6510321755) (lf 837769590141796404) (lf 6510321755) (lf 6510321755)) (node (lf 113643749955258445145505848) (lf 1044932977064927282) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 88255274414894044026257412) (lf 1008913530458210348) (lf 936838888352776228) (lf 88255274414894044026257412)) (node (lf 8486466157489704943750) (lf 8855392004271011168284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876163) (lf 9150593966940080570422) (lf 1876163) (lf 1876163)) (node (lf 115457138689183988937637950) (lf 990907373118521426) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1646725) (lf 3473719) (lf 9002839847275296391180) (lf 1646725)) (node (lf 103915460059301) (lf 1117010368419266646) (lf 7674674294856513683506) (lf 103915460059301)) (node (lf 53331750363153) (lf 9298140890235679752232) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846250187) (lf 1004384090159480844) (lf 16846250187) (lf 16846250187))) (node (node (lf 46731190509587) (lf 3342697) (lf 765693307761541140) (lf 46731190509587)) (node (lf 93091568025198314593337364) (lf 102258474123280) (lf 909830484728037436) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 9298122878036193493036) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727597867061) (lf 1004417077119418404) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 121506572230805) (lf 878296495806578716) (lf 747687704002871332) (lf 121506572230805)) (node (lf 68723570810925) (lf 8855193845887406506012) (lf 120953527566424) (lf 68723570810925)) (node (lf 6241820701) (lf 1135009369000722484) (lf 6241820701) (lf 6241820701)) (node (lf 8389615731) (lf 936852082962071612) (lf 8389615731) (lf 8389615731))) (node (node (lf 96218610196615) (lf 1116999921649516590) (lf 765703202024013862) (lf 96218610196615)) (node (lf 1663051) (lf 7822194198753371848744) (lf 1663051) (lf 1663051)) (node (lf 860261) (lf 7896134315027861192776) (lf 860261) (lf 860261)) (node (lf 8658034801) (lf 120953527591004) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 9002677717688710758412) (lf 1106053)) (node (lf 11342766245) (lf 1008913531129298998) (lf 8560199068592405823526) (lf 11342766245)) (node (lf 761937) (lf 900812289283096616) (lf 761937) (lf 761937)) (node (lf 15638257831) (lf 9298276015816687157320) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957921293) (lf 3293511) (lf 7748569336651822268428) (lf 24740957921293)) (node (lf 130853629116558) (lf 85765396856848) (lf 9002947954557074407474) (lf 130853629116558)) (node (lf 120410953392339) (lf 837764092583641132) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040943823) (lf 1004418175020449804) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237139) (lf 3506553) (lf 9002839851673342902292) (lf 1237139)) (node (lf 1107986675685179542) (lf 1116994970222805008) (lf 8560226107782356140102) (lf 1107986675685179542)) (node (lf 66526426865737) (lf 7822239238048180518958) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023543) (lf 1004423674323501094) (lf 2023543) (lf 2023543))) (node (node (lf 778263) (lf 107213658423336) (lf 801730900873592868) (lf 778263)) (node (lf 17181409464) (lf 9297942725255005323292) (lf 17181409464) (lf 17181409464)) (node (lf 794719) (lf 1135023662652096564) (lf 794719) (lf 794719)) (node (lf 68726792364093) (lf 1098987168514957382) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483134469) (lf 3490077) (lf 7305658327697637818380) (lf 2483134469)) (node (lf 102816082665643) (lf 954873083104755784) (lf 6789203553321033809962) (lf 102816082665643)) (node (lf 114912858267791) (lf 7822257249148155150376) (lf 114912858267791) (lf 114912858267791)) (node (lf 108807751488355205487591464) (lf 9298122900026426048596) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5301723147) (lf 3424597) (lf 9003056020057410568204) (lf 5301723147)) (node (lf 92487031301390908245950482) (lf 1116985074618007568) (lf 8560181064089500958776) (lf 92487031301390908245950482)) (node (lf 48933972369429) (lf 9150404810258172526636) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303419314385) (lf 828743701672427540) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1946378251) (lf 107212852920336) (lf 909808495837659156) (lf 1946378251)) (node (lf 16711622825) (lf 1080980466318344208) (lf 1044946171204403274) (lf 16711622825)) (node (lf 121510733373595) (lf 9150539919346505515054) (lf 121510733373595) (lf 121510733373595)) (node (lf 2039929) (lf 1098971775352168490) (lf 2039929) (lf 2039929))) (node (node (lf 1351843) (lf 783720904101576748) (lf 7453376408669798318116) (lf 1351843)) (node (lf 12027736546106405347334) (lf 8043681221830785957916) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 140752589668572) (lf 7379535399074901999670) (lf 140752589668572) (lf 140752589668572)) (node (lf 1153060609606779068) (lf 1004418179583852624) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1171591) (lf 3162411) (lf 7748434228663000907788) (lf 1171591)) (node (lf 24741897609229) (lf 963886881576763476) (lf 936842188229836842) (lf 24741897609229)) (node (lf 62127843434569) (lf 8265096200508301541416) (lf 62127843434569) (lf 62127843434569)) (node (lf 9150666052579048063176) (lf 8855446081551400173658) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10134659219) (lf 3440993) (lf 6789149498030877360148) (lf 10134659219)) (node (lf 64324987412501) (lf 819750793317302288) (lf 1044936275599753272) (lf 64324987412501)) (node (lf 121510330785941) (lf 8265069181109560524844) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443662547) (lf 1044916484390510612) (lf 16443662547) (lf 16443662547))) (node (node (lf 8043618171440365453450) (lf 117660831105040) (lf 990873289130475540) (lf 8043618171440365453450)) (node (lf 846779546229620890) (lf 1135039055815114768) (lf 9003056057440805912656) (lf 846779546229620890)) (node (lf 68725718605909) (lf 981884780365135924) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905775456441) (lf 1004406083345154104) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1026915284316102818) (lf 95668450787374) (lf 9002947946860493013028) (lf 1026915284316102818)) (node (lf 7047028807) (lf 8265123215508996046876) (lf 7047028807) (lf 7047028807)) (node (lf 1892547) (lf 8855337977568157040698) (lf 1892547) (lf 1892547)) (node (lf 2105567) (lf 122609640243282) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2885787659) (lf 3359035) (lf 8560136003903971360780) (lf 2885787659)) (node (lf 846771849111306380) (lf 1080983770423492698) (lf 828760195219259442) (lf 846771849111306380)) (node (lf 132505178595529) (lf 9150666016837537234984) (lf 132505178595529) (lf 132505178595529)) (node (lf 68727060930661) (lf 1004393985764278284) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10182981046450943836164) (lf 3342701) (lf 7305712375291212873748) (lf 10182981046450943836164)) (node (lf 65424767508519) (lf 117653515960336) (lf 936852083834486844) (lf 65424767508519)) (node (lf 118211661586583) (lf 8855446056262632734764) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434676557187077582389332) (lf 90167202013220) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 103914386137229) (lf 900827138327379996) (lf 6567806592340562624548) (lf 103914386137229)) (node (lf 12685107357) (lf 774704901304713244) (lf 134148204101720) (lf 12685107357)) (node (lf 139103322218715) (lf 981894675969933364) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255332443) (lf 103361341546556) (lf 8255332443) (lf 8255332443))) (node (node (lf 8486322024707362447522) (lf 107214866432052) (lf 801732000385220646) (lf 8486322024707362447522)) (node (lf 12175328519692063694858) (lf 8855211866882985787432) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7315693605) (lf 7896161336625625464904) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 127550597431391) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 6789140486433576091660) (lf 1597573)) (node (lf 15637749927) (lf 1116999922186387510) (lf 8117504232420335550502) (lf 15637749927)) (node (lf 761869) (lf 981877083783725096) (lf 761869) (lf 761869)) (node (lf 16577781927) (lf 9150539936938691559502) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049483) (lf 3391821) (lf 936825695555420172) (lf 95118293049483)) (node (lf 7583686701) (lf 1116978477548142608) (lf 1098976173398622258) (lf 7583686701)) (node (lf 120410819158163) (lf 981879282806980652) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040714415) (lf 1004423672578670604) (lf 16040714415) (lf 16040714415))) (node (node (lf 12282159251) (lf 3391869) (lf 846758099712180244) (lf 12282159251)) (node (lf 66524279136309) (lf 1008916274136809488) (lf 1098987168514900038) (lf 66524279136309)) (node (lf 12691900403601495457864) (lf 7822257252446690033710) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8121147447) (lf 1098969576328912934) (lf 8121147447) (lf 8121147447))) (node (node (lf 1826971) (lf 927848736896958504) (lf 7453313358275015016484) (lf 1826971)) (node (lf 1663171) (lf 927827290380206108) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 1117010363385823284) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672121417788) (lf 945866978798223434) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 303109) (lf 3490079) (lf 747674511205515276) (lf 303109)) (node (lf 102816082649227) (lf 1008916280780783688) (lf 828755795830571050) (lf 102816082649227)) (node (lf 131405532684431) (lf 9150422822457658785832) (lf 131405532684431) (lf 131405532684431)) (node (lf 132506789404841) (lf 9150593983432754987092) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13892706443) (lf 3539287) (lf 6567779561946705330196) (lf 13892706443)) (node (lf 1089971177395601554) (lf 819749693805658128) (lf 909828285704781880) (lf 1089971177395601554)) (node (lf 64327135158293) (lf 8264979109117012951084) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753663541456) (lf 891794096455729172) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3959644171) (lf 107213926793232) (lf 936830093601931284) (lf 3959644171)) (node (lf 94905178124558541550665770) (lf 1008923970718318608) (lf 1044946171472969802) (lf 94905178124558541550665770)) (node (lf 138003407790235) (lf 8855419035764380090414) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528306077753) (lf 1004411580500721714) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1351717) (lf 878304193461829676) (lf 8560181053094384680996) (lf 1351717)) (node (lf 127007486189767) (lf 9298059818845317169180) (lf 127007486189767) (lf 127007486189767)) (node (lf 942181) (lf 8265042165009354391606) (lf 942181) (lf 942181)) (node (lf 1056887) (lf 1004423677142073424) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 7305739392490930634764) (lf 11208351879)) (node (lf 4094009381) (lf 1080980471888609364) (lf 93465736839210) (lf 4094009381)) (node (lf 62127843434513) (lf 8043744278822639026216) (lf 62127843434513) (lf 62127843434513)) (node (lf 9150666052579047833768) (lf 9298239996915272777818) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12013723795) (lf 3539297) (lf 747678907909849108) (lf 12013723795)) (node (lf 31339638464533) (lf 954858784151683088) (lf 9003002001051137835064) (lf 31339638464533)) (node (lf 120960574963860) (lf 8265096202707324796972) (lf 120960574963860) (lf 120960574963860)) (node (lf 16846315731) (lf 1004393987374891044) (lf 16846315731) (lf 16846315731))) (node (node (lf 85835946946058649289785356) (lf 131952334995472) (lf 1098959680724369428) (lf 85835946946058649289785356)) (node (lf 1126002723126591642) (lf 756690502795198492) (lf 115455969394770) (lf 1126002723126591642)) (node (lf 68725718605853) (lf 900822184887795764) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956185273) (lf 936849883938816056) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1368103) (lf 900827139535339566) (lf 90167201955876) (lf 1368103)) (node (lf 7047159881) (lf 9298167905236374257692) (lf 7047159881) (lf 7047159881)) (node (lf 1925283) (lf 9150539925943575281722) (lf 1925283) (lf 1925283)) (node (lf 2023663) (lf 122610311200856) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11476770955) (lf 3522875) (lf 7748524300655548481548) (lf 11476770955)) (node (lf 103365704188044) (lf 1080987068958376032) (lf 8117414167024857743410) (lf 103365704188044)) (node (lf 131955422773448) (lf 6715398563727063498796) (lf 131955422773448) (lf 131955422773448)) (node (lf 8389500973) (lf 1004400582834143244) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182981059645553156100) (lf 3482023) (lf 801722103438393364) (lf 10182981059645553156100)) (node (lf 93696104730989123407757334) (lf 136347495333904) (lf 103361341489212) (lf 93696104730989123407757334)) (node (lf 999917328870719638) (lf 9298239971626505338924) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641320661) (lf 1004400584578973734) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 846763051944411276) (lf 981891931620196380) (lf 765702102512386084) (lf 846763051944411276)) (node (lf 139100906021021) (lf 7895981168451274506268) (lf 1099005860212736104) (lf 139100906021021)) (node (lf 139103053766813) (lf 1135017065582231604) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599003) (lf 909835982755938374) (lf 16980599003) (lf 16980599003))) (node (node (lf 1384489) (lf 117660831105076) (lf 828753596807315494) (lf 1384489)) (node (lf 1053962173398212802) (lf 6715398561528040243240) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443580645) (lf 9150539933640156676168) (lf 16443580645) (lf 16443580645)) (node (lf 17249018081) (lf 134155384815724) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 90117) (lf 3162371) (lf 7305577262904345001996) (lf 90117)) (node (lf 7046766631) (lf 131954482479156) (lf 846767995316830246) (lf 7046766631)) (node (lf 663627) (lf 7895990182247599030312) (lf 663627) (lf 663627)) (node (lf 7449944167) (lf 8265123239698251857992) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624369291) (lf 3227973) (lf 7674755338759085572108) (lf 13624369291)) (node (lf 96218744414351) (lf 1135039058432458864) (lf 8117459203021131530290) (lf 96218744414351)) (node (lf 50033618231379) (lf 7895990184446622285868) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211023) (lf 891789698409218060) (lf 7584211023) (lf 7584211023))) (node (node (lf 14295408773) (lf 3309941) (lf 6936804515414115024916) (lf 14295408773)) (node (lf 135802102669479) (lf 1080963973643681808) (lf 9003056046445689634876) (lf 135802102669479)) (node (lf 48934106603593) (lf 927837185984856110) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664461525) (lf 909818390569893926) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 270363) (lf 1135014318951071772) (lf 7305712384087305895972) (lf 270363)) (node (lf 1135011022429847708) (lf 9297933718055750565916) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1135030266232520916) (lf 1080977167783411764) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846250171) (lf 108858027212870) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1204363) (lf 3277077) (lf 7748371178268217606156) (lf 1204363)) (node (lf 1044936279962468516) (lf 981891933633462330) (lf 1044926379995103270) (lf 1044936279962468516)) (node (lf 61028197556295) (lf 6863008542915004121128) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528037642313) (lf 8855446074954330406990) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 94568470126730) (lf 3490127) (lf 990868890010189836) (lf 94568470126730)) (node (lf 7583670313) (lf 837761893560287248) (lf 9003056040948131495986) (lf 7583670313)) (node (lf 8043744303020015894674) (lf 6863008545114027376684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584211049) (lf 1098955282677751820) (lf 7584211049) (lf 7584211049))) (node (node (lf 1237141) (lf 3359103) (lf 891794095985967124) (lf 1237141)) (node (lf 1515703) (lf 963883575726948368) (lf 8117504252211544850506) (lf 1515703)) (node (lf 104575551798932480008470554) (lf 8043681231726390607918) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130743) (lf 909820589593149482) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214830097) (lf 1008913530189774888) (lf 828752498637864996) (lf 2214830097)) (node (lf 1630279) (lf 1080949679992504348) (lf 1630279) (lf 1630279)) (node (lf 106390194929471084095537232) (lf 1135026961187029044) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 139105067049149) (lf 1044957722653294666) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 7674611223571009454092) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 1008919577168183374) (lf 846770195682263082) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 8265042157312772997160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132506789388457) (lf 8265123247394833252438) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1140973581) (lf 3359067) (lf 7674584206371291693076) (lf 1140973581)) (node (lf 31339638579221) (lf 963864884028997648) (lf 936849884811231288) (lf 31339638579221)) (node (lf 5973385237) (lf 7896107278036934131756) (lf 5973385237) (lf 5973385237)) (node (lf 7852679219) (lf 1004417076045676564) (lf 7852679219) (lf 7852679219))) (node (node (lf 12550643867) (lf 102265520603152) (lf 945837292856688660) (lf 12550643867)) (node (lf 138001394393267) (lf 1080983764853276688) (lf 990906273405534288) (lf 138001394393267)) (node (lf 9224371956382669815962) (lf 9150666020136072118318) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445950943288) (lf 122607492595762) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88255274414894044227608610) (lf 981891932693938220) (lf 8560199067492894195748) (lf 88255274414894044227608610)) (node (lf 7896134315035445444742) (lf 7896161312436369653788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892581) (lf 9298113876334496874550) (lf 1892581) (lf 1892581)) (node (lf 1007679) (lf 1099000918584492112) (lf 1007679) (lf 1007679)))) (node (node (node (lf 1384583) (lf 3424565) (lf 8117396131735627300876) (lf 1384583)) (node (lf 7315234829) (lf 1008923977362178134) (lf 6936804531906789441586) (lf 7315234829)) (node (lf 6510223377) (lf 8265123222106065813544) (lf 6510223377) (lf 6510223377)) (node (lf 7181262891) (lf 122606552866852) (lf 7181262891) (lf 7181262891))) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 6936741465019331723284) (lf 7748434236364146507923)) (node (lf 64325524299797) (lf 1116988373152940048) (lf 891816086218522684) (lf 64325524299797)) (node (lf 1761367) (lf 8265105209906579554348) (lf 1761367) (lf 1761367)) (node (lf 66528306159669) (lf 1004411579561197604) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 85837127663781805736230924) (lf 138551552344080) (lf 7453232293481722200100) (lf 85837127663781805736230924)) (node (lf 33539064438813) (lf 7895963154052764991516) (lf 9003056058540317540434) (lf 33539064438813)) (node (lf 6510321693) (lf 1008908577555300404) (lf 6510321693) (lf 6510321693)) (node (lf 1153058410315186360) (lf 1098979471933562936) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88859811084653856798556166) (lf 1008901984982138926) (lf 1044925280752042020) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 6862963506918730334248) (lf 15638012103) (lf 15638012103)) (node (lf 1876069) (lf 9150593969139103825978) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 134148203995224) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 666609716570521612) (lf 155655)) (node (lf 57728185999397) (lf 878304194132918326) (lf 891803991590617126) (lf 57728185999397)) (node (lf 614413) (lf 9297942731852075089960) (lf 614413) (lf 614413)) (node (lf 16040927463) (lf 9298167929425630068808) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944059559947) (lf 3162439) (lf 8560199054298754662412) (lf 15944059559947)) (node (lf 96218677297294) (lf 756690501989793808) (lf 8560199075189475590194) (lf 96218677297294)) (node (lf 12470512451469814947858) (lf 9150368781461153497132) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16175194343) (lf 936825694683004940) (lf 16175194343) (lf 16175194343))) (node (node (lf 3691175943) (lf 3424633) (lf 8117396136133673811988) (lf 3691175943)) (node (lf 828762948696850582) (lf 963872580610506768) (lf 909835983628353606) (lf 828762948696850582)) (node (lf 66526426882121) (lf 1080959575597154350) (lf 66526426882121) (lf 66526426882121)) (node (lf 1117027414004498644) (lf 91265841168422) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 221199) (lf 783718705078321192) (lf 801730899531415588) (lf 221199)) (node (lf 17248526521) (lf 8264925057125391384604) (lf 17248526521) (lf 17248526521)) (node (lf 1135028616763703452) (lf 1008922871206674484) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727732084845) (lf 1044943972181205062) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1597587) (lf 3391773) (lf 9002749775282748817420) (lf 1597587)) (node (lf 58827831877675) (lf 1116999922454822970) (lf 1044926380263669798) (lf 58827831877675)) (node (lf 131405666967755) (lf 8855256902879259574312) (lf 131405666967755) (lf 131405666967755)) (node (lf 108807751488355205487820872) (lf 8265105231896812109908) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1140973579) (lf 3277139) (lf 8560280119092047478796) (lf 1140973579)) (node (lf 1466419) (lf 963862685005709328) (lf 9002857885863061717048) (lf 1466419)) (node (lf 1744981) (lf 8043600165833586163756) (lf 1744981) (lf 1744981)) (node (lf 7584161873) (lf 747678908379611156) (lf 7584161873) (lf 7584161873))) (node (node (lf 12349259924) (lf 3473791) (lf 7748542319452104507412) (lf 12349259924)) (node (lf 1515689) (lf 1135020364117164048) (lf 945866979670638666) (lf 1515689)) (node (lf 138003542139091) (lf 9298059828740921819182) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577781943) (lf 1004423674591936554) (lf 16577781943) (lf 16577781943))) (node (node (lf 319523) (lf 1116999921246863400) (lf 8560136017098110894116) (lf 319523)) (node (lf 56630151012359) (lf 7379535384781250838556) (lf 56630151012359) (lf 56630151012359)) (node (lf 106390194929471083827036192) (lf 1117024657037197364) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 139104664395965) (lf 1098989367538212938) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4764917767) (lf 3211559) (lf 6789203536828359393292) (lf 4764917767)) (node (lf 3020251149) (lf 1117005970372755534) (lf 936842186887659562) (lf 3020251149)) (node (lf 7583965263) (lf 8265069178910537269288) (lf 7583965263) (lf 7583965263)) (node (lf 136905372803241) (lf 9298167937122211463254) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3422724115) (lf 3318163) (lf 9002749779680795328532) (lf 3422724115)) (node (lf 64325524299827) (lf 1116987273641295888) (lf 945857084065988664) (lf 64325524299827)) (node (lf 7852433429) (lf 9150485875051465343020) (lf 7852433429) (lf 7852433429)) (node (lf 111830139851395719213236274) (lf 122605479329812) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12550627467) (lf 113260637044752) (lf 81371108933652) (lf 12550627467)) (node (lf 102816351084699) (lf 1117015860944044048) (lf 990906274479308880) (lf 102816351084699)) (node (lf 68725987057755) (lf 900819985864507444) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955257345633878072) (lf 97863783407666) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 95119098552453) (lf 1080958479508570156) (lf 8117504231320823922724) (lf 95119098552453)) (node (lf 1646665) (lf 9150539909450900865052) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 9150666024534118629430) (lf 1876131) (lf 1876131)) (node (lf 2105595) (lf 1004423677276291154) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1646761) (lf 3506487) (lf 7305757406889440149516) (lf 1646761)) (node (lf 95119232770189) (lf 1135024766928781398) (lf 7748461271151486107698) (lf 95119232770189)) (node (lf 62127843385361) (lf 8855446054063609479208) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846250155) (lf 738667311078342668) (lf 16846250155) (lf 16846250155))) (node (node (lf 29139004465157) (lf 3178861) (lf 9002776801278559600660) (lf 29139004465157)) (node (lf 93091568025198314593222676) (lf 109955995041808) (lf 8560199080687033729084) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151126) (lf 8265123224305089069100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306044981) (lf 1004418176631062564) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 103914386186381) (lf 783715955829489692) (lf 8560036937906308562980) (lf 103914386186381)) (node (lf 68723570810909) (lf 9150341751067296202780) (lf 1098999263142838360) (lf 68723570810909)) (node (lf 68725718556701) (lf 927851479636181044) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615723) (lf 1004418178241675324) (lf 8389615723) (lf 8389615723))) (node (node (lf 127005338443943) (lf 1135002774548742190) (lf 765703203366191142) (lf 127005338443943)) (node (lf 6107553867) (lf 7895981175048344272936) (lf 6107553867) (lf 6107553867)) (node (lf 7047258149) (lf 8265069196502723313736) (lf 7047258149) (lf 7047258149)) (node (lf 8658034785) (lf 122610311331932) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1138821) (lf 3457287) (lf 6125057699778824273932) (lf 1138821)) (node (lf 128104447402149) (lf 1080963977066709046) (lf 909818391442309158) (lf 128104447402149)) (node (lf 893009) (lf 927833887449972776) (lf 893009) (lf 893009)) (node (lf 16040911047) (lf 7896161339924160348238) (lf 16040911047) (lf 16040911047))) (node (node (lf 1946296333) (lf 3375433) (lf 936825694213242892) (lf 1946296333)) (node (lf 1071952929991475342) (lf 900805692213133328) (lf 9002956961756329164850) (lf 1071952929991475342)) (node (lf 133605092925651) (lf 900814488306352172) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943791) (lf 76972190007308) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237127) (lf 3187075) (lf 7305757411287486660628) (lf 1237127)) (node (lf 1107986125593821334) (lf 1135009369000722448) (lf 9002947965552190685254) (lf 1107986125593821334)) (node (lf 66526963769417) (lf 8264961095818015064110) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147507) (lf 1044957720237375526) (lf 8121147507) (lf 8121147507))) (node (node (lf 86441664369572614215221262) (lf 878301994170105896) (lf 9002812838871671652388) (lf 86441664369572614215221262)) (node (lf 2097340) (lf 819740897712701468) (lf 2097340) (lf 2097340)) (node (lf 778331) (lf 981902372551442484) (lf 778331) (lf 778331)) (node (lf 114852675792889672658419804) (lf 1099000917913403462) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 106501) (lf 3522845) (lf 7674593209172499939340) (lf 106501)) (node (lf 96218878664843) (lf 954873085252239432) (lf 801734199408476202) (lf 96218878664843)) (node (lf 131405532717255) (lf 7896044225443127574568) (lf 131405532717255) (lf 131405532717255)) (node (lf 108807751488355205353373736) (lf 8265123246295321624660) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5301723143) (lf 3359063) (lf 1098955282677858316) (lf 5301723143)) (node (lf 92487031319405306755432466) (lf 1134999473395925008) (lf 891813888537444408) (lf 92487031319405306755432466)) (node (lf 6241820755) (lf 9297978762848117375020) (lf 6241820755) (lf 6241820755)) (node (lf 1153054011731804368) (lf 1004403881905946644) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3959660571) (lf 92369915805712) (lf 9002920916466635718676) (lf 3959660571)) (node (lf 1531963) (lf 1117009263874179088) (lf 111057922883658) (lf 1531963)) (node (lf 138003542139035) (lf 9298113871936450363438) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528440295513) (lf 1099000916034355242) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1368227) (lf 878297596391964716) (lf 7674737337554715590692) (lf 1368227)) (node (lf 12027736550504451858438) (lf 8265042150715703230492) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1153045214564942032) (lf 9150422830154240180278) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1139548161054572732) (lf 114355585351760) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1237127) (lf 3195179) (lf 8560090967907697573900) (lf 1237127)) (node (lf 59926403964965) (lf 981901280086278228) (lf 9002947950159027896362) (lf 59926403964965)) (node (lf 44535523123217) (lf 8855392010868080934952) (lf 44535523123217) (lf 44535523123217)) (node (lf 9150666052579048063144) (lf 9150593986731289870426) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10403094675) (lf 3473761) (lf 6936723450620822208532) (lf 10403094675)) (node (lf 33538930286629) (lf 837765192095219728) (lf 101162318233656) (lf 33538930286629)) (node (lf 134704470319253) (lf 8855364991469339918380) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662515) (lf 81371108990996) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286173) (lf 119859854393360) (lf 9003001981259928535060) (lf 1286173)) (node (lf 1126003273486450858) (lf 1135043453861691408) (lf 1098992666073202768) (lf 1126003273486450858)) (node (lf 51133398294557) (lf 1080963973643681844) (lf 51133398294557) (lf 51133398294557)) (node (lf 141303956283625) (lf 891813887665029176) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8412490009117514285188) (lf 107214061076526) (lf 8560235096289913225252) (lf 8412490009117514285188)) (node (lf 57730333745223) (lf 9150566931048665137180) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892515) (lf 9150485882748046737466) (lf 1892515) (lf 1892515)) (node (lf 2056439) (lf 1098993765584724050) (lf 2056439) (lf 2056439)))) (node (node (node (lf 5033517067) (lf 3391803) (lf 846753703007846412) (lf 5033517067)) (node (lf 103365704237220) (lf 1117012567442522202) (lf 9002839868166017318962) (lf 103365704237220)) (node (lf 132506252353743) (lf 9298239969427482083368) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389533805) (lf 765688908842614796) (lf 8389533805) (lf 8389533805))) (node (node (lf 10182981059645553156114) (lf 3285391) (lf 7453286327881157722132) (lf 10182981059645553156114)) (node (lf 93694038668630720082395158) (lf 119852807651344) (lf 9002947960054632546364) (lf 93694038668630720082395158)) (node (lf 135804116164759) (lf 9150593961442522431532) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434528969722038816768052) (lf 122606553235492) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 121506572181645) (lf 927848736091652124) (lf 6789167521225479897124) (lf 121506572181645)) (node (lf 16980091067) (lf 6715389547731715719196) (lf 1044956067077619804) (lf 16980091067)) (node (lf 123709890977949) (lf 1008916274136809524) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255135803) (lf 122608163848252) (lf 8255135803) (lf 8255135803))) (node (node (lf 8486285992611741450374) (lf 109964249595956) (lf 9002812839971183280166) (lf 8486285992611741450374)) (node (lf 129207314800843) (lf 9150359772062875484200) (lf 129207314800843) (lf 129207314800843)) (node (lf 958565) (lf 8043735289215570313288) (lf 958565) (lf 958565)) (node (lf 17249050849) (lf 127558314983528) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 6936714439023520940044) (lf 1138823)) (node (lf 12416524453) (lf 1135014320695902262) (lf 8560226090190170095654) (lf 12416524453)) (node (lf 892941) (lf 1008898681950601256) (lf 892941) (lf 892941)) (node (lf 15503777959) (lf 9298113889528636407886) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 3359055) (lf 9002947933666353479692) (lf 95118293049477)) (node (lf 3154452497) (lf 774711497837576208) (lf 8560280139982768406578) (lf 3154452497)) (node (lf 133604958691475) (lf 1008900880973856812) (lf 133604958691475) (lf 133604958691475)) (node (lf 8855513644349823500462) (lf 1044912086343999500) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429642899) (lf 3416479) (lf 8560136008302017871892) (lf 14429642899)) (node (lf 66524279136297) (lf 1080973869248479248) (lf 1044943972449714246) (lf 66524279136297)) (node (lf 12691900407449987498056) (lf 8264979110216524578862) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 7986667575) (lf 1099000915765919782) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237135) (lf 954870334661230632) (lf 7674674287159932289060) (lf 1237135)) (node (lf 1728707) (lf 954848888547082268) (lf 1728707) (lf 1728707)) (node (lf 1827035) (lf 1135024762163740724) (lf 1827035) (lf 1827035)) (node (lf 114852565098911132447113276) (lf 111057050468426) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1155205) (lf 3522847) (lf 9002758782482003574796) (lf 1155205)) (node (lf 6862972516324592599178) (lf 1117002671837872200) (lf 828755797172748330) (lf 6862972516324592599178)) (node (lf 8781650092566125297862) (lf 9297996775047603634216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136904835915977) (lf 9298167936022699835476) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11745222791) (lf 3178841) (lf 6789140490831622602772) (lf 11745222791)) (node (lf 1089973376418857106) (lf 837764092583575568) (lf 8560199078488010473528) (lf 1089973376418857106)) (node (lf 6241853525) (lf 8855274919476792344620) (lf 6241853525) (lf 6241853525)) (node (lf 1153054011731804368) (lf 1004411578487455764) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 6107127819) (lf 10939170832) (lf 9002947938064399990804) (lf 6107127819)) (node (lf 94905178124558541550665754) (lf 1080981565829988368) (lf 9003056054142271029322) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 9150566940944269787182) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528305946681) (lf 936846585403932722) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 29140078370853) (lf 900827139401121836) (lf 891802893421166628) (lf 29140078370853)) (node (lf 113812943986823) (lf 7896134290838605381660) (lf 113812943986823) (lf 113812943986823)) (node (lf 876647) (lf 8855337975369133785142) (lf 876647) (lf 876647)) (node (lf 1056863) (lf 1044949469739343952) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355835527) (lf 3326257) (lf 7453313345080875483148) (lf 13355835527)) (node (lf 3020201997) (lf 1117009268907638868) (lf 1098971775352111146) (lf 3020201997)) (node (lf 6510223433) (lf 8265105207707556298792) (lf 6510223433) (lf 6510223433)) (node (lf 9150666052578913616040) (lf 9298276025712291807322) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14161207443) (lf 3162467) (lf 8560036929110215540756) (lf 14161207443)) (node (lf 64325255864357) (lf 963865983540641808) (lf 1044936275868319800) (lf 64325255864357)) (node (lf 1098999269653364884) (lf 8855392013067104190508) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846315699) (lf 1004400584444756004) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127537679366701088780) (lf 131954482479120) (lf 6567788577942053109796) (lf 85837127537679366701088780)) (node (lf 1548349) (lf 6715371533333206204444) (lf 1098993765584666706) (lf 1548349)) (node (lf 6510321749) (lf 927843783054671924) (lf 6510321749) (lf 6510321749)) (node (lf 1153058410315284712) (lf 1004417078461595704) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 30239724216359) (lf 954870335063883822) (lf 1098968476817227812) (lf 30239724216359)) (node (lf 57730333810761) (lf 9150666010240467468316) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990851) (lf 9298113878533520130106) (lf 1990851) (lf 1990851)) (node (lf 2023647) (lf 127550328864831) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13624254603) (lf 3350935) (lf 891789697939456012) (lf 13624254603)) (node (lf 1433647) (lf 1117015865977405536) (lf 8560136024794692288562) (lf 1433647)) (node (lf 131956429430990) (lf 6862972516317008347180) (lf 131956429430990) (lf 131956429430990)) (node (lf 110016824881924623630630956) (lf 828739303625916428) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10537312403) (lf 3506545) (lf 8117369114535909539860) (lf 10537312403)) (node (lf 101717107957927) (lf 138546787024912) (lf 1098981670956761148) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 9298276000423524368428) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664576213) (lf 1004403883113906214) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 990878240020267148) (lf 1008913529384468508) (lf 765702103854563364) (lf 990878240020267148)) (node (lf 12684992669) (lf 8043555121041219354652) (lf 12684992669) (lf 12684992669)) (node (lf 139103322218709) (lf 954876376337989684) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980598971) (lf 1004413780866187334) (lf 16980598971) (lf 16980598971))) (node (node (lf 2751782949) (lf 119859854393396) (lf 8560118003799113007142) (lf 2751782949)) (node (lf 981897982089117834) (lf 6862972514117985091624) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638241445) (lf 9298113886230101524552) (lf 15638241445) (lf 15638241445)) (node (lf 2105593) (lf 6051198665889813790732) (lf 2105593) (lf 2105593)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 7453151215494289850380) (lf 155653)) (node (lf 57728185999399) (lf 136347495333923) (lf 8560136018197622521894) (lf 57728185999399)) (node (lf 7315529803) (lf 8264925063722461151272) (lf 7315529803) (lf 7315529803)) (node (lf 7047274567) (lf 8855419050058031251528) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3260741) (lf 7748542315054057996300) (lf 13624500363)) (node (lf 131403384971431) (lf 1135039060579942512) (lf 9002902918560800620594) (lf 131403384971431)) (node (lf 63228026216531) (lf 8043564137036567134252) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449927759) (lf 1004411577950584844) (lf 7449927759) (lf 7449927759))) (node (node (lf 954848892909928580) (lf 3252619) (lf 7453313349478921994260) (lf 954848892909928580)) (node (lf 100617327796375) (lf 1116992771199516688) (lf 1098981670956924988) (lf 100617327796375)) (node (lf 66526426882133) (lf 954858784151732270) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298276040563618513108) (lf 1004413778718703654) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 270359) (lf 774711497837576227) (lf 7453286336677250744356) (lf 270359)) (node (lf 516155) (lf 783712100559470620) (lf 516155) (lf 516155)) (node (lf 1008927827197329564) (lf 1117005965339246644) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16846119099) (lf 122608834773062) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335435) (lf 3293461) (lf 738667310608580620) (lf 1335435)) (node (lf 1400875) (lf 1008913531397734458) (lf 91266713583654) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 7379517376979811090472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528037642281) (lf 9150593980134220103758) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 774704907278172292) (lf 3539279) (lf 1044912086343942156) (lf 774704907278172292)) (node (lf 7583670289) (lf 900812289282998288) (lf 1098976173398786098) (lf 7583670289)) (node (lf 8929188018558074372242) (lf 7379517379178834346028) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695761) (lf 1099000914021089292) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416376981) (lf 3383707) (lf 8560181044298291658772) (lf 12416376981)) (node (lf 16711622839) (lf 1008919572671741968) (lf 8560226109981379395658) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 8265042160611307880494) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880279) (lf 936842187357421610) (lf 16577880279) (lf 16577880279))) (node (node (lf 6509830173) (lf 1080956280485314600) (lf 9002839860469435924516) (lf 6509830173)) (node (lf 47834058006599) (lf 1116978477548339228) (lf 47834058006599) (lf 47834058006599)) (node (lf 106389051217826615441096736) (lf 1080987063388209204) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 141304224719069) (lf 111057922768959) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 7748398199865981878284) (lf 11074183301)) (node (lf 1417261) (lf 1008919579315667022) (lf 7674755355251759988778) (lf 1417261)) (node (lf 1712209) (lf 8855337967672552390696) (lf 1712209) (lf 1712209)) (node (lf 136904835899593) (lf 8855419057754612645974) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5435957261) (lf 3391835) (lf 738671708655091732) (lf 5435957261)) (node (lf 64325255864371) (lf 981879282806915088) (lf 9002947957855609290808) (lf 64325255864371)) (node (lf 64327403610133) (lf 8043681230626878980140) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896979) (lf 945837291984273428) (lf 7986896979) (lf 7986896979))) (node (node (lf 14698127515) (lf 107214866432016) (lf 9002956945263654748180) (lf 14698127515)) (node (lf 103916399583387) (lf 1117012562409111568) (lf 1044949469739286608) (lf 103916399583387)) (node (lf 1810525) (lf 9298239972726016966702) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950812216) (lf 990889780932476978) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 88255274378863047984037892) (lf 1008900880973791267) (lf 909817291930681380) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 8043735265026314502172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925349) (lf 8265105215404137693238) (lf 1925349) (lf 1925349)) (node (lf 974959) (lf 115455096979538) (lf 974959) (lf 974959)))) (node (node (node (lf 1646727) (lf 3359031) (lf 8560117989505461846028) (lf 1646727)) (node (lf 59927477723173) (lf 1080981571400237142) (lf 7305739413381651562546) (lf 59927477723173)) (node (lf 7583965201) (lf 8855419032465845207080) (lf 7583965201) (lf 7583965201)) (node (lf 16040943819) (lf 122607492390962) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 3260777) (lf 7674611227969055965204) (lf 1220629)) (node (lf 64324987297813) (lf 1135002771930857488) (lf 8560181066288524214332) (lf 64324987297813)) (node (lf 48934106587207) (lf 8855401020266358947884) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867109) (lf 909817291058266148) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 86322065875085) (lf 756694358065217564) (lf 7674593222366639472676) (lf 86322065875085)) (node (lf 68723570860061) (lf 8043537106642709839900) (lf 1098993765584830546) (lf 68723570860061)) (node (lf 68725987057693) (lf 1080966172666970164) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410180968632) (lf 1099000916973879352) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 88859811120682653817520134) (lf 1080959579020197934) (lf 9003056033251550101540) (lf 88859811120682653817520134)) (node (lf 15638077641) (lf 7379472340983537303592) (lf 15638077641) (lf 15638077641)) (node (lf 7315726437) (lf 9150666026733141884986) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 134155384815704) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 155659) (lf 3293443) (lf 8559955859918876213260) (lf 155659)) (node (lf 7046897705) (lf 954870335600754742) (lf 8560181054193896308774) (lf 7046897705)) (node (lf 7315628107) (lf 819747494782468136) (lf 7315628107) (lf 7315628107)) (node (lf 16577798375) (lf 9150666034429723279432) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140957195) (lf 3211591) (lf 909804097791148044) (lf 1140957195)) (node (lf 130853629149350) (lf 774704900767711248) (lf 9002920932959310135346) (lf 130853629149350)) (node (lf 12470512453668838203410) (lf 9297942734051098345516) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16175194319) (lf 1004417075508805644) (lf 16175194319) (lf 16175194319))) (node (node (lf 5838659591) (lf 3449251) (lf 8560117993903508357140) (lf 5838659591)) (node (lf 1107986675685277862) (lf 1008908577555300368) (lf 9002920943954426413126) (lf 1107986675685277862)) (node (lf 53332287332425) (lf 1116988373152989230) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041812513980628) (lf 122606687289382) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 778267) (lf 92362466721827) (lf 8117369123332002562084) (lf 778267)) (node (lf 1540280) (lf 8855220867485170778140) (lf 1540280) (lf 1540280)) (node (lf 1135030266232471708) (lf 1080980466318344244) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68727329366109) (lf 108858899685446) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 7158066364012550996100) (lf 3440925) (lf 6567788564747913576460) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 1135014320964337722) (lf 9003056034351061729318) (lf 90068884478223274941366282)) (node (lf 114912858300559) (lf 9297978760649094119464) (lf 114912858300559) (lf 114912858300559)) (node (lf 108807456308923179341512744) (lf 8855401042256591503444) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3154255887) (lf 3342675) (lf 990868891083964428) (lf 3154255887)) (node (lf 32439284441139) (lf 1008898681950502928) (lf 7453376419664914595896) (lf 32439284441139)) (node (lf 5973385299) (lf 8264961094718503436332) (lf 5973385299) (lf 5973385299)) (node (lf 111225898279995991999184976) (lf 1004393986301149204) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1269787) (lf 3506559) (lf 909808494495481876) (lf 1269787)) (node (lf 16711622825) (lf 963886874261880848) (lf 9002956974950468698186) (lf 16711622825)) (node (lf 121510733439131) (lf 8265096203806836424750) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577650871) (lf 93465736896554) (lf 16577650871) (lf 16577650871))) (node (node (lf 352291) (lf 1134999476013858856) (lf 846766897147379748) (lf 352291)) (node (lf 12027736550504854519879) (lf 9150422815860589019164) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 141302345474257) (lf 1135039055815114804) (lf 141302345474257) (lf 141302345474257)) (node (lf 1153060609606975708) (lf 1099000918181838922) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 6936777489418304241676) (lf 4765048839)) (node (lf 7315234859) (lf 1135020368882270286) (lf 8117504234619358806058) (lf 7315234859)) (node (lf 5436465169) (lf 8855364989270316662824) (lf 5436465169) (lf 5436465169)) (node (lf 132506789159081) (lf 9150666042126304673878) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5570207763) (lf 3375457) (lf 6272640663966070390804) (lf 5570207763)) (node (lf 29140480991253) (lf 1135001672419213328) (lf 9002956965054864048184) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 9298059827641410191404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 990873288258060308) (lf 16577896691) (lf 16577896691))) (node (node (lf 14698111115) (lf 113262784528400) (lf 1098959680724205588) (lf 14698111115)) (node (lf 138001260109995) (lf 1135030259721961488) (lf 9003002014245277368400) (lf 138001260109995)) (node (lf 53332555816989) (lf 954863182198259764) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775554793) (lf 122607492759602) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125905692598437) (lf 1080971124496269356) (lf 8560226089090658467876) (lf 125905692598437)) (node (lf 5436416071) (lf 9298113862040845713436) (lf 5436416071) (lf 5436416071)) (node (lf 1925351) (lf 7822320309438543102010) (lf 1925351) (lf 1925351)) (node (lf 2105591) (lf 1044950569250971730) (lf 2105591) (lf 2105591)))) (node (node (node (lf 109962438164612) (lf 3522871) (lf 7674692288364302270476) (lf 109962438164612)) (node (lf 103915460059277) (lf 1008926174237950042) (lf 828760193877082162) (lf 103915460059277)) (node (lf 62128917192721) (lf 9150593959243499175976) (lf 62128917192721) (lf 62128917192721)) (node (lf 15772246187) (lf 1004392886252634124) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801187861) (lf 3195245) (lf 6789203541226405904404) (lf 46732801187861)) (node (lf 1499191) (lf 113254932578320) (lf 9002920938456868274236) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 8855419034664868462636) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528305913909) (lf 122606553071652) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 121506572230797) (lf 107212853116956) (lf 747687705345048612) (lf 121506572230797)) (node (lf 68723570745373) (lf 9297915703657241051164) (lf 127550597431384) (lf 68723570745373)) (node (lf 8389369885) (lf 954873077803057204) (lf 8389369885) (lf 8389369885)) (node (lf 8389615707) (lf 122608163684412) (lf 8389615707) (lf 8389615707))) (node (node (lf 100617059360903) (lf 1135014320159031342) (lf 7453286337776762372134) (lf 100617059360903)) (node (lf 7181295691) (lf 8043555127638289121320) (lf 7181295691) (lf 7181295691)) (node (lf 7852630117) (lf 8855365006862502707272) (lf 7852630117) (lf 7852630117)) (node (lf 8657969249) (lf 1098999263142862940) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 6272631652368769122316) (lf 1204357)) (node (lf 12416524455) (lf 1080971125167358006) (lf 7748569350945473429542) (lf 12416524455)) (node (lf 663565) (lf 954855485616848936) (lf 663565) (lf 663565)) (node (lf 16040911015) (lf 8265096221399022469198) (lf 16040911015) (lf 16040911015))) (node (node (lf 3020038157) (lf 3457353) (lf 8117504218126684389388) (lf 3020038157)) (node (lf 3154485289) (lf 963856087935844368) (lf 1044932977064869938) (lf 3154485289)) (node (lf 118211795902611) (lf 927836086473228332) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040911055) (lf 122604942458892) (lf 16040911055) (lf 16040911055))) (node (node (lf 1499287) (lf 3219847) (lf 7453331363877431509012) (lf 1499287)) (node (lf 1515577) (lf 927851479636181008) (lf 990900775847395398) (lf 1515577)) (node (lf 103972048137830297584173128) (lf 8855256906177794457646) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8121147495) (lf 91266713640998) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269911) (lf 837761900606865448) (lf 6936804524210208047140) (lf 1269911)) (node (lf 2097336) (lf 837755296490618908) (lf 2097336) (lf 2097336)) (node (lf 778327) (lf 1008923970718318644) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419772) (lf 936859779543466058) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 747674509863337996) (lf 2483200005)) (node (lf 129204361732267) (lf 963880284506996808) (lf 9002812842170206535722) (lf 129204361732267)) (node (lf 113813078204559) (lf 8264979106917989695528) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905372803303) (lf 9298140914424935563348) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5301985295) (lf 3424599) (lf 6125057704176870785044) (lf 5301985295)) (node (lf 837769598262853778) (lf 783720896249823248) (lf 7674755362948341383224) (lf 837769598262853778)) (node (lf 7852433491) (lf 7379535393577343860780) (lf 7852433491) (lf 7852433491)) (node (lf 140753663541480) (lf 846758100181942292) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 6107144219) (lf 107213658325008) (lf 936830092259754004) (lf 6107144219)) (node (lf 33539064487979) (lf 1135023662652096528) (lf 8560280153176907939914) (lf 33539064487979)) (node (lf 138003407855819) (lf 8855401021365870575662) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926621122649) (lf 846774592856358962) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1400995) (lf 107213926858796) (lf 7748524313849688014884) (lf 1400995)) (node (lf 12027736550504854511622) (lf 8855337961075482624028) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 140752589668560) (lf 7822320307239519846454) (lf 140752589668560) (lf 140752589668560)) (node (lf 1153060609204125884) (lf 122609505861712) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1368199) (lf 3309867) (lf 801717706734059532) (lf 1368199)) (node (lf 59927477723179) (lf 1008922875703066708) (lf 990885382684606506) (lf 59927477723179)) (node (lf 62128917192783) (lf 9150539916047970631720) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855486620552901755048) (lf 9298167939321234718810) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013707411) (lf 3490145) (lf 7305658332095684329492) (lf 12013707411)) (node (lf 33538930286613) (lf 900815587817930768) (lf 1098979471933505592) (lf 33538930286613)) (node (lf 134705007206549) (lf 9150512896649229615148) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880275) (lf 122605479493652) (lf 16577880275) (lf 16577880275))) (node (node (lf 33537050976269) (lf 123156241842192) (lf 1044916484659019796) (lf 33537050976269)) (node (lf 1126003273486450842) (lf 6346436651858344083484) (lf 990907372917162066) (lf 1126003273486450842)) (node (lf 8389369947) (lf 1116992771199516724) (lf 8389369947) (lf 8389369947)) (node (lf 141303956283577) (lf 1004411580903374904) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1026913085091496068) (lf 819750800632234030) (lf 945846088949710884) (lf 1026913085091496068)) (node (lf 5973352521) (lf 9298140883638609985564) (lf 5973352521) (lf 5973352521)) (node (lf 1990891) (lf 9298059835337991585850) (lf 1990891) (lf 1990891)) (node (lf 2056431) (lf 1099000918718709842) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9597722763) (lf 3440955) (lf 9002857861673805905932) (lf 9597722763)) (node (lf 95119165653132) (lf 1135026965952036954) (lf 7674692309255023198258) (lf 95119165653132)) (node (lf 132506252353737) (lf 9298275998224501112872) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727060930605) (lf 1004396184787566604) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182981059645083369476) (lf 3408241) (lf 7674647256766074994708) (lf 10182981059645083369476)) (node (lf 93696104730989123407855654) (lf 123151745187856) (lf 8560235109484052758588) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 9298167914032467279916) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434676543674628493180980) (lf 1098968476817285156) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 121508719730837) (lf 954870333855924252) (lf 6936741473815424745508) (lf 121508719730837)) (node (lf 103916399599773) (lf 6862963500321660567580) (lf 9003056064037875679324) (lf 103916399599773)) (node (lf 139103053766869) (lf 1080973869248479284) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599027) (lf 1098981670956818492) (lf 16980599027) (lf 16980599027))) (node (node (lf 8486322021408760414342) (lf 113262784528436) (lf 7453313359374526644262) (lf 8486322021408760414342)) (node (lf 120410416439435) (lf 9297933724652820332584) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852564517) (lf 8265096218100487585864) (lf 7852564517) (lf 7852564517)) (node (lf 2105597) (lf 1099005860212703327) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 7305649320498383061004) (lf 1204359)) (node (lf 128105521160357) (lf 927848738104918074) (lf 936839989206581286) (lf 128105521160357)) (node (lf 12249124504285802479628) (lf 1080956277062271016) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1908841) (lf 8043744299713359953998) (lf 1908841) (lf 1908841))) (node (node (lf 774704907278172292) (lf 3408207) (lf 8560235083095773691916) (lf 774704907278172292)) (node (lf 7583686697) (lf 783718697226534928) (lf 990889781804892210) (lf 7583686697)) (node (lf 133605361377491) (lf 1080958476085526572) (lf 133605361377491) (lf 133605361377491)) (node (lf 1974385) (lf 1044957718492545036) (lf 1974385) (lf 1974385))) (node (node (lf 12282159239) (lf 3441021) (lf 846758101054357524) (lf 12282159239)) (node (lf 66524279119913) (lf 1117002666804314128) (lf 9003056051943247773766) (lf 66524279119913)) (node (lf 12691900407449987481672) (lf 8855274920576303972398) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16712130803) (lf 1004400584847409194) (lf 16712130803) (lf 16712130803))) (node (node (lf 1826967) (lf 963877533915988008) (lf 828752497295687716) (lf 1826967)) (node (lf 696393) (lf 963856087936040988) (lf 696393) (lf 696393)) (node (lf 1827031) (lf 1008926169741606964) (lf 1827031) (lf 1827031)) (node (lf 114852675792886373586534460) (lf 990902975072010314) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1220741) (lf 3178789) (lf 6567806579146423091212) (lf 1220741)) (node (lf 8633913991695816810658) (lf 1135017070347386952) (lf 9002839863767970807850) (lf 8633913991695816810658)) (node (lf 8191291231262545068174) (lf 7822320299542938452008) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 128108608430249) (lf 9150666041026793046100) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13892706439) (lf 3211609) (lf 6936714443421567451156) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 900814488306286608) (lf 909828287046959160) (lf 8929061901273685835922)) (node (lf 64327672078421) (lf 9150422824656682041388) (lf 64327672078421) (lf 64327672078421)) (node (lf 140753663492304) (lf 909808494965243924) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 6107389979) (lf 13086654480) (lf 945837291514511380) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 1117010363385823248) (lf 1098989367538319434) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 8855446057362144362542) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926621024345) (lf 1004417078058942514) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 24741763391493) (lf 927848737165393964) (lf 9002902910864219226148) (lf 24741763391493)) (node (lf 127008023060679) (lf 8265069172313467502620) (lf 127008023060679) (lf 127008023060679)) (node (lf 942183) (lf 9298059833138968330294) (lf 942183) (lf 942183)) (node (lf 1007735) (lf 114356457824336) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 7674674273965792755724) (lf 11208417415)) (node (lf 7315234853) (lf 1135023667417153620) (lf 990885383758381098) (lf 7315234853)) (node (lf 7583965257) (lf 8855401018067335692328) (lf 7583965257) (lf 7583965257)) (node (lf 7315742795) (lf 9150666047623862812768) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013756563) (lf 3309923) (lf 747678909252026388) (lf 12013756563)) (node (lf 64325255864341) (lf 981880382318559248) (lf 9003056044246666379320) (lf 64325255864341)) (node (lf 134154714497172) (lf 9150539918246993887276) (lf 134154714497172) (lf 134154714497172)) (node (lf 16309182643) (lf 1004403882979688484) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663781805736280084) (lf 136350381572112) (lf 6789149506826970382372) (lf 85837127663781805736280084)) (node (lf 33539064504365) (lf 6862945485923151052828) (lf 8560280157574954451026) (lf 33539064504365)) (node (lf 68725987057749) (lf 954865381221548084) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445854497302812360888) (lf 1004418177973239864) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 30239321546759) (lf 963865988708352046) (lf 8560280132286187012132) (lf 30239321546759)) (node (lf 12101532535098593321030) (lf 6420241649148895789096) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1990819) (lf 8265105217603160948794) (lf 1990819) (lf 1990819)) (node (lf 1958111) (lf 127550328922200) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11476787339) (lf 3547567) (lf 8560181039900245147660) (lf 11476787339)) (node (lf 3154468903) (lf 1135030264486920288) (lf 846774593728774194) (lf 3154468903)) (node (lf 1080987069898670280) (lf 7379481350381815316524) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1957999) (lf 1004403881369075724) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 3539315) (lf 8560090972305744085012) (lf 14295408787)) (node (lf 101717107957911) (lf 900819985864507408) (lf 8560280145480326545468) (lf 101717107957911)) (node (lf 1108007568553853078) (lf 819750793317351470) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104933028069) (lf 1004406082137194534) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 990895282651873428) (lf 1080953531236483100) (lf 9002776810074652622884) (lf 990895282651873428)) (node (lf 16980091053) (lf 8264916049926136627228) (lf 16980091053) (lf 16980091053)) (node (lf 123709890928797) (lf 963883575726948404) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846315739) (lf 936857580520210502) (lf 16846315739) (lf 16846315739))) (node (node (lf 31338833174565) (lf 123158389325876) (lf 828753598149492774) (lf 31338833174565)) (node (lf 1053955576127045770) (lf 7379481348182792060968) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443547813) (lf 8043744296414825070664) (lf 16443547813) (lf 16443547813)) (node (lf 17248952545) (lf 6124985642184786214924) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 286725) (lf 3195139) (lf 7674512144379207122956) (lf 286725)) (node (lf 3825541157) (lf 136350381572148) (lf 846767996659007526) (lf 3825541157)) (node (lf 761931) (lf 8855220874082240544808) (lf 761931) (lf 761931)) (node (lf 7047274535) (lf 8855446071655795523656) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 3293509) (lf 909804096448970764) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 1135043456478969976) (lf 7748542335944778924082) (lf 131403384971407)) (node (lf 12470512453668972429395) (lf 8264925065921484406828) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7449731119) (lf 909804096918732812) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 3375481) (lf 7674674278363839266836) (lf 1237015)) (node (lf 135801968418983) (lf 900822184887795728) (lf 909835982286176326) (lf 135801968418983)) (node (lf 53332287348809) (lf 963865983540690990) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135043461982863588) (lf 1004417077253636134) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 778273) (lf 774711505823563816) (lf 7674647265562168016932) (lf 778273)) (node (lf 516151) (lf 7379481341585722294300) (lf 516151) (lf 516151)) (node (lf 9298167940976811344028) (lf 1135020364117164084) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9298289549712696230074) (lf 990900776048754758) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1597579) (lf 3326229) (lf 8560027917512914272268) (lf 1597579)) (node (lf 32438747504683) (lf 1080966176089964602) (lf 1098969576328855590) (lf 32438747504683)) (node (lf 100949364644900102929432590) (lf 7896026211044618059816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129453998121) (lf 9150666037728258162766) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 94568470126724) (lf 3162451) (lf 76973062422540) (lf 94568470126724)) (node (lf 7583637521) (lf 927833887449874448) (lf 846777890921480248) (lf 7583637521)) (node (lf 8929206032956583854226) (lf 7600878308063751618604) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7584194665) (lf 738671709124853780) (lf 7584194665) (lf 7584194665))) (node (node (lf 1515671) (lf 3408255) (lf 9002902902068126203924) (lf 1515671)) (node (lf 12416639145) (lf 1080977167783411728) (lf 936859780415881290) (lf 12416639145)) (node (lf 104576584825608357357895706) (lf 8855337970971087274030) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880247) (lf 1004417077522071594) (lf 16577880247) (lf 16577880247))) (node (node (lf 6509830161) (lf 1080971124227833896) (lf 7674692301558441803812) (lf 6509830161)) (node (lf 56630151028807) (lf 1134992876326256668) (lf 56630151028807) (lf 56630151028807)) (node (lf 106390194929471084095537184) (lf 1117015860944044084) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224719037) (lf 111057922941002) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1105927) (lf 3326245) (lf 765688908372852748) (lf 1105927)) (node (lf 3020251173) (lf 1080977171206242382) (lf 8560199070791429079082) (lf 3020251173)) (node (lf 5436465225) (lf 9150485872852442087464) (lf 5436465225) (lf 5436465225)) (node (lf 128108474212521) (lf 8855446079352376918102) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10035389081661512728588) (lf 3490139) (lf 8560027921910960783380) (lf 10035389081661512728588)) (node (lf 33538661834789) (lf 1008900880973791248) (lf 945857082723811384) (lf 33538661834789)) (node (lf 7852499029) (lf 8265042159511796252716) (lf 7852499029) (lf 7852499029)) (node (lf 8255332435) (lf 1004418175557320724) (lf 8255332435) (lf 8255332435))) (node (node (lf 12550627475) (lf 109962102112272) (lf 990873288056700948) (lf 12550627475)) (node (lf 138001394393259) (lf 1135026961187029008) (lf 114356457766992) (lf 138001394393259)) (node (lf 53332555817045) (lf 9298276001523035996206) (lf 53332555817045) (lf 53332555817045)) (node (lf 113643491687329514818043960) (lf 1004423675128807474) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88255274414891845003001860) (lf 1008900885470511148) (lf 9002920925262728740900) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 8265096193911231774748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990885) (lf 8265123229802647207990) (lf 1990885) (lf 1990885)) (node (lf 909407) (lf 122609640079442) (lf 909407) (lf 909407)))) (node (node (node (lf 1384581) (lf 3424567) (lf 828739304498331660) (lf 1384581)) (node (lf 59926403915789) (lf 1117010363385823267) (lf 7453313365971596410930) (lf 59926403915789)) (node (lf 62128917192777) (lf 9150566937645734903848) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943787) (lf 666609717040283660) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004465171) (lf 3309929) (lf 8560054943508725055508) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 100059182432272) (lf 7748542341442337062972) (lf 93091568025198314593337380)) (node (lf 48934106587159) (lf 9150548925446248644652) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727597867093) (lf 936838888822538276) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 103914386186389) (lf 878294296783290396) (lf 7748380198661611896868) (lf 103914386186389)) (node (lf 33538661785629) (lf 8264898035527627112476) (lf 1044956066809086040) (lf 33538661785629)) (node (lf 8389369941) (lf 1116994970222805044) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 1004411581171810364) (lf 2056315) (lf 2056315))) (node (node (lf 100617059377319) (lf 1116988376039227438) (lf 1098968476817391652) (lf 100617059377319)) (node (lf 127557309112518) (lf 7600833269868454576168) (lf 127557309112518) (lf 127557309112518)) (node (lf 7852597349) (lf 7822347338732888768584) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 1044956066809110620) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 9518673074317735018500) (lf 3318163) (lf 666609717912698892) (lf 9518673074317735018500)) (node (lf 101716168335525) (lf 963877534855512118) (lf 7674755353052736733222) (lf 101716168335525)) (node (lf 7315480589) (lf 837761893560385576) (lf 7315480589) (lf 7315480589)) (node (lf 15638257863) (lf 9298239987019668127816) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944059559941) (lf 3260743) (lf 9002920912068589207564) (lf 15944059559941)) (node (lf 130853629149326) (lf 783712100156669968) (lf 8560226096787239862322) (lf 130853629149326)) (node (lf 12470512453668972421138) (lf 819749693805723692) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16175194287) (lf 945832893937762316) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838921751) (lf 3473785) (lf 828743702544842772) (lf 5838921751)) (node (lf 1107986675685277846) (lf 1080966172666970128) (lf 936857580050448454) (lf 1107986675685277846)) (node (lf 66526963769429) (lf 1135002771930906670) (lf 66526963769429) (lf 66526963769429)) (node (lf 1135043461982748884) (lf 990883183862710310) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 188431) (lf 92369915904040) (lf 8560090981101837107236) (lf 188431)) (node (lf 17181409464) (lf 9150368772665060474908) (lf 17181409464) (lf 17181409464)) (node (lf 1826911) (lf 1117009263874179124) (lf 1826911) (lf 1826911)) (node (lf 68727329366077) (lf 122608834936902) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1089541) (lf 3473693) (lf 6789149493632830849036) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 927851485340483656) (lf 1098969576329019430) (lf 90068884532266470469812234)) (node (lf 131405666967751) (lf 7379535391378320605224) (lf 131405666967751) (lf 131405666967751)) (node (lf 108807751456828358694338600) (lf 9150548947436481200212) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5301739535) (lf 3391829) (lf 1044912086612508684) (lf 5301739535)) (node (lf 63225878470707) (lf 1080956277062172688) (lf 891813887195267128) (lf 63225878470707)) (node (lf 64327403610195) (lf 8855256905078282829868) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192074449) (lf 1004400583371014164) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1946378259) (lf 3539327) (lf 8560199058696801173524) (lf 1946378259)) (node (lf 2039993) (lf 1008922871206674448) (lf 990902974870650954) (lf 2039993)) (node (lf 138003542139083) (lf 8855392014166615818286) (lf 138003542139083) (lf 138003542139083)) (node (lf 9150697582724241866934) (lf 122606955888682) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 417827) (lf 1135014319756378152) (lf 9002857874867945439268) (lf 417827)) (node (lf 12027664488512367419398) (lf 9297996768450533867548) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 123709958095056) (lf 1135043453861691444) (lf 123709958095056) (lf 123709958095056)) (node (lf 1153060609606975676) (lf 945870277333106768) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 9666409167489918418951) (lf 3326247) (lf 7305712370893166362636) (lf 9666409167489918418951)) (node (lf 33538124898341) (lf 963886874261880867) (lf 8560226092389193351210) (lf 33538124898341)) (node (lf 53331750412361) (lf 7896161319033439420456) (lf 53331750412361) (lf 53331750412361)) (node (lf 136904835670185) (lf 9298239994716249522262) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5570453523) (lf 3408225) (lf 6567788569145960087572) (lf 5570453523)) (node (lf 64324987412517) (lf 95661001654288) (lf 990893079266000952) (lf 64324987412517)) (node (lf 134705007206611) (lf 7896134299634698403884) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846332147) (lf 1004423673115541524) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698373275) (lf 116561319460880) (lf 8560280123490093989908) (lf 14698373275)) (node (lf 138001260109979) (lf 1117024657037197328) (lf 1044949470007853136) (lf 138001260109979)) (node (lf 6241869909) (lf 963870381587218484) (lf 6241869909) (lf 6241869909)) (node (lf 136905775554745) (lf 1099000916571226162) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 774711505958748292) (lf 1135014320024813612) (lf 936838889694953508) (lf 774711505958748292)) (node (lf 5973286983) (lf 8265105201110486532124) (lf 5973286983) (lf 5973286983)) (node (lf 1990887) (lf 8265042167208377647162) (lf 1990887) (lf 1990887)) (node (lf 2105583) (lf 115455969452114) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1138699) (lf 3211577) (lf 7748479264659274694668) (lf 1138699)) (node (lf 103915460010125) (lf 1008926176385433690) (lf 8560118010396182773810) (lf 103915460010125)) (node (lf 123709085573321) (lf 9298167911833444024360) (lf 123709085573321) (lf 123709085573321)) (node (lf 1126030764498567338) (lf 747674510333100044) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10182836931262867980292) (lf 3244397) (lf 6936777493816350752788) (lf 10182836931262867980292)) (node (lf 31339772796967) (lf 116553870114832) (lf 8560226102284798001212) (lf 31339772796967)) (node (lf 135804116164807) (lf 9150566939844758159404) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329169461) (lf 1004423674189283364) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 121508719730843) (lf 878301993364799516) (lf 9002758795676143108132) (lf 121508719730843)) (node (lf 12685107373) (lf 6420241642551826022428) (lf 1099005860212703320) (lf 12685107373)) (node (lf 123709890978005) (lf 963880277192015924) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615675) (lf 990895278490615868) (lf 8389615675) (lf 8389615675))) (node (node (lf 6715398561535624495238) (lf 107214597963828) (lf 8560090982201348735014) (lf 6715398561535624495238)) (node (lf 7181393995) (lf 8264916056523206393896) (lf 7181393995) (lf 7181393995)) (node (lf 893029) (lf 9298086864632337252424) (lf 893029) (lf 893029)) (node (lf 17249050873) (lf 1099000919389798492) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1335429) (lf 3408145) (lf 6567779557548658819084) (lf 1335429)) (node (lf 128105521160359) (lf 1116992774085738550) (lf 936839987864404006) (lf 128105521160359)) (node (lf 893021) (lf 963862685005807656) (lf 893021) (lf 893021)) (node (lf 16577781959) (lf 8855392031758801862734) (lf 16577781959) (lf 16577781959))) (node (node (lf 3020136461) (lf 3162443) (lf 8560226075896518934540) (lf 3020136461)) (node (lf 3154485265) (lf 1080949679992307728) (lf 97863783350322) (lf 3154485265)) (node (lf 133605361361107) (lf 954857684640104492) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040911023) (lf 990868890211549196) (lf 16040911023) (lf 16040911023))) (node (node (lf 1761431) (lf 3375485) (lf 7674692292762348781588) (lf 1761431)) (node (lf 31339772813353) (lf 981894675969933328) (lf 1044943972181147718) (lf 31339772813353)) (node (lf 12691792317210438565960) (lf 7379535394676855488558) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 8121147479) (lf 122606687453222) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269903) (lf 878304193193394216) (lf 7305739405685070168100) (lf 1269903)) (node (lf 1630403) (lf 900805692213329948) (lf 1630403) (lf 1630403)) (node (lf 778319) (lf 1080981565829988404) (lf 778319) (lf 778319)) (node (lf 114852675792889672658288700) (lf 1004417079669555274) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 172037) (lf 3408159) (lf 8560036924712169029644) (lf 172037)) (node (lf 102815948431499) (lf 1008916278633300040) (lf 7674674290458467172394) (lf 102815948431499)) (node (lf 131405532717199) (lf 8855274917277769089064) (lf 131405532717199) (lf 131405532717199)) (node (lf 132506789404873) (lf 8855446078252865290324) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745222795) (lf 3490135) (lf 6272631656766815633428) (lf 11745222795)) (node (lf 1089973376620322978) (lf 94561490010128) (lf 7748542339243313807416) (lf 1089973376620322978)) (node (lf 5704933397) (lf 7822257251347178405932) (lf 5704933397) (lf 5704933397)) (node (lf 132507124957392) (lf 1004406080929234964) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3959644179) (lf 94568939094032) (lf 8560226080294565445652) (lf 3959644179)) (node (lf 94902964506261946789871642) (lf 981902372551442448) (lf 990902975944425546) (lf 94902964506261946789871642)) (node (lf 120410684874907) (lf 8265123225404600696878) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528306077785) (lf 1004406082942500914) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1466531) (lf 878301994438541356) (lf 891802892078989348) (lf 1466531)) (node (lf 118211393167559) (lf 9150485866255372320796) (lf 118211393167559) (lf 118211393167559)) (node (lf 843877) (lf 8043681236124437119030) (lf 843877) (lf 843877)) (node (lf 1056891) (lf 990906273606893648) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1630343) (lf 3326251) (lf 9002812825677532119052) (lf 1630343)) (node (lf 59926403964941) (lf 1008922877850550356) (lf 1044928579018358826) (lf 59926403964941)) (node (lf 53331750412305) (lf 9298113868637915480104) (lf 53331750412305) (lf 53331750412305)) (node (lf 9150634525732254580904) (lf 9150666044325327929434) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14161191059) (lf 3514795) (lf 7674593213570546450452) (lf 14161191059)) (node (lf 64325524332597) (lf 927837185984806928) (lf 990893080339775544) (lf 64325524332597)) (node (lf 134155184283858) (lf 7896161321232462676012) (lf 134155184283858) (lf 134155184283858)) (node (lf 16577880243) (lf 1099000914557960212) (lf 16577880243) (lf 16577880243))) (node (node (lf 51129237020685) (lf 123158389325840) (lf 9003056024455457079316) (lf 51129237020685)) (node (lf 1126003273486385306) (lf 6420223628153316507676) (lf 1044950569250914386) (lf 1126003273486385306)) (node (lf 6241869853) (lf 1135007169977434164) (lf 6241869853) (lf 6241869853)) (node (lf 136905641238713) (lf 1004413779926663224) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1026915284114751620) (lf 837765199141748782) (lf 1044925280483475492) (lf 1026915284114751620)) (node (lf 7047094345) (lf 9150593952646429409308) (lf 7047094345) (lf 7047094345)) (node (lf 1925315) (lf 8855392020763685584954) (lf 1925315) (lf 1925315)) (node (lf 2056415) (lf 120952655151192) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10403029131) (lf 3506491) (lf 7453376395475658784780) (lf 10403029131)) (node (lf 103365704237196) (lf 1080987066810892384) (lf 846774592386596914) (lf 103365704237196)) (node (lf 123159329751240) (lf 783720896652492844) (lf 123159329751240) (lf 123159329751240)) (node (lf 7584194605) (lf 801717705861644300) (lf 7584194605) (lf 7584194605))) (node (node (lf 83418980840616371454885892) (lf 3457393) (lf 7748434233061047418900) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855638) (lf 131948911951888) (lf 1044938474623008828) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 9150666019036560490540) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028083) (lf 1099000915631702052) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 121508719730829) (lf 963877533110681628) (lf 7674611236765148987428) (lf 121508719730829)) (node (lf 139100906021037) (lf 7822194192156302082076) (lf 1098999263142969436) (lf 139100906021037)) (node (lf 121510733455517) (lf 1117002666804314164) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599019) (lf 1099000917242314812) (lf 16980599019) (lf 16980599019))) (node (node (lf 8486322024707295297670) (lf 116561319460916) (lf 7674674288259443916838) (lf 8486322024707295297670)) (node (lf 129207314768011) (lf 783718697629237288) (lf 129207314768011) (lf 129207314768011)) (node (lf 827429) (lf 8855392028460266979400) (lf 827429) (lf 827429)) (node (lf 17249018097) (lf 134148204101727) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 7453223273088327909388) (lf 1335431)) (node (lf 15637749925) (lf 954870335869190202) (lf 9002947947960004640806) (lf 15637749925)) (node (lf 1695823) (lf 1116985074618105896) (lf 1695823) (lf 1695823)) (node (lf 66528037642343) (lf 8265105228598277226574) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 85771370446980) (lf 3440975) (lf 945832894810177548) (lf 85771370446980)) (node (lf 7583686673) (lf 92362466721808) (lf 9003001997752602951730) (lf 7583686673)) (node (lf 120410953375891) (lf 1116987273641361452) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129856946281) (lf 76973062479884) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429642887) (lf 3506557) (lf 9002857866071852417044) (lf 14429642887)) (node (lf 1405154423445291048) (lf 1135017065582231568) (lf 1098987168515063878) (lf 1405154423445291048)) (node (lf 1794139) (lf 9150422825756193669166) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 1004406082405629994) (lf 16712130791) (lf 16712130791))) (node (node (lf 1826959) (lf 981891932425502760) (lf 8117396144929766834212) (lf 1826959)) (node (lf 598021) (lf 981870486713958428) (lf 598021) (lf 598021)) (node (lf 1827023) (lf 1080983764853276724) (lf 1827023) (lf 1827023)) (node (lf 139105067245789) (lf 1004423676739420234) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1351813) (lf 3195173) (lf 6789167508031340363788) (lf 1351813)) (node (lf 8633859947400709554314) (lf 954876383787122766) (lf 7674692304856976687146) (lf 8633859947400709554314)) (node (lf 8781650092566125297806) (lf 7896107275837910876200) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905372803301) (lf 9298239993616737894484) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13892968591) (lf 3277145) (lf 7305649324896429572116) (lf 13892968591)) (node (lf 33538930286643) (lf 927836086473162768) (lf 936849883469054008) (lf 33538930286643)) (node (lf 51133264076821) (lf 7600959372857044434988) (lf 51133264076821) (lf 51133264076821)) (node (lf 1990771) (lf 1004413777510744084) (lf 1990771) (lf 1990771))) (node (node (lf 10537361555) (lf 100066497314832) (lf 8117513229723985657876) (lf 10537361555)) (node (lf 103916399648939) (lf 1135024762163740688) (lf 8560235120479169036368) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 9150593962542034059310) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66527500640313) (lf 1004418177570586674) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 55528357437477) (lf 954870334929666092) (lf 7674755351953225105444) (lf 55528357437477)) (node (lf 127008023109831) (lf 9150512887853136592924) (lf 127008023109831) (lf 127008023109831)) (node (lf 942187) (lf 8855392018564662329398) (lf 942187) (lf 942187)) (node (lf 1007727) (lf 122609506025552) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355901063) (lf 3375413) (lf 7748461250260765179916) (lf 13355901063)) (node (lf 4094009357) (lf 981902379597906006) (lf 1044928579286925354) (lf 4094009357)) (node (lf 5436416017) (lf 9150548923247225389096) (lf 5436416017) (lf 5436416017)) (node (lf 7315742763) (lf 9298240000213807661152) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161240211) (lf 3342691) (lf 9002758786880050085908) (lf 14161240211)) (node (lf 33538661720085) (lf 1008901980485435408) (lf 1098979471933669432) (lf 33538661720085)) (node (lf 1098999269653364884) (lf 9298113870836938735660) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9224480056519836713138) (lf 1004406082002976804) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663781805736280076) (lf 136352529055760) (lf 6936723459416915230756) (lf 85837127663781805736280076)) (node (lf 33539064504349) (lf 7379454319987958022172) (lf 9003002015344788996178) (lf 33539064504349)) (node (lf 53332555767837) (lf 963872580610506804) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315284664) (lf 122607895248952) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 56628540153895) (lf 963877534318641198) (lf 990882085223497764) (lf 56628540153895)) (node (lf 128107132035271) (lf 774711498374479912) (lf 128107132035271) (lf 128107132035271)) (node (lf 1597603) (lf 8265123232001670463546) (lf 1597603) (lf 1597603)) (node (lf 1153058960071049438) (lf 7248535640) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 13624270987) (lf 3178821) (lf 891789699281633292) (lf 13624270987)) (node (lf 7449468971) (lf 1117024659922944112) (lf 9002857882564526833714) (lf 7449468971)) (node (lf 131956429430984) (lf 7600842279266732589100) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584211051) (lf 846753702135431180) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537312389) (lf 3178869) (lf 801722104780570644) (lf 10537312389)) (node (lf 135802102669491) (lf 954863182198259728) (lf 990895279363031100) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 837765192095268910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028053) (lf 891803992060379174) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 990895282651873420) (lf 1080971123422527516) (lf 6789203550022498926628) (lf 990895282651873420)) (node (lf 16980091037) (lf 8855211860285916020764) (lf 16980091037) (lf 16980091037)) (node (lf 139103322218653) (lf 981897974504865844) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846315707) (lf 1004417079401119814) (lf 16846315707) (lf 16846315707))) (node (node (lf 57727112241189) (lf 131948911951907) (lf 9002839861568947552294) (lf 57727112241189)) (node (lf 1053962173196812426) (lf 7600842277067709333544) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 134155989721252) (lf 8265105225299742343240) (lf 134155989721252) (lf 134155989721252)) (node (lf 2105585) (lf 6789068428839538032652) (lf 2105585) (lf 2105585)))))))
set_option maxRecDepth 524288 in
private def p37159 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x235646b88d4a8170df43d754098ee604f419d54038d121f7a9ffc5990afa16c29fdc59b0f0a1f7a9f9c6dd01c20ae29f7c6cd0bc21c7c38553e385a2132c06580f6a58f182402683b290930f94036480b8d1e1ae2001c5e300064b442fd85f9233a4b4c96a8039101621240d482e104ca0722405c80b10934f8c953480b9086202c480800325a217e496a92d30bf646742f185c90b8a10249fd841725724b3c42483ff280614a436092c6a7c74b4c20d9061082e4b3c0bb93fb25a6106c83087658076027a3b0c7650f9a1d82884c1770149212626584c7096a442496792c701ae21229dad3bf10fd000e00192d2909317242e384ab096a4fba407c209048e4e32001d3fb000520162e485c307c20f12001d3f325aa000c424919d101e201291cc4ab01e9222e104919c904706a401882670391203e2e585c905ca0b3c884926d007a03540164805a7e64b542e485c5247220f440288a7101e00ec01e90612212102c20c84cb25724b3c9f183fe901f48e4421880b104621248ce803900064fcc96a85cb0b9200b4064880f2212132c07a480f819221144078887107a201445393f325aa178c06a80d724da4b1c36184b509160e84271888aa47321248ce80390352178c10481c69093000c9f992d50b96172401f92d3005a2124353824501924b4c2f185c90b8a106c830826f04d64a9c91c878f0cbe19ec4758805114e102420b92b9259e0ffc28f8529258e12d49cac6c1091921264248905a8124182445c5c90b860f2c1e883c7255d214e01f81ce909300fc05041c5910a202c41180f0800700440e292d300064a9c4248033006e4184884826f10a305c404e4849838a4b4c00192a70b9617147af919d00624184424923904da503c1204849838a467402a91f903fe4b4c0d58057255e1814023827d10a64e52001c5e327e64b54023805523f2015c9578605003a0714445923900064674019906128165042001c2550cbe000c0d593f325aa178c2e585c703fe0b840e1883d100a2124428885d03ca08bc9da82ed06660af4936488b80aa47e40d593f325aa178c445919d03fe0b8496993ff04ca070a445c1c500a601440088f5f006600dc830910904d602740b281a0838b222c0e2919d120a48e4a04906104d6504600880a0a81f014c028940d868a0682a04c41b25a52416445805523f207148ce92d300ae4abc302804727e64b542f189052812502e122865f035609bc953878f0d4e080c13e867b03c64ecc4754905a5a6004420d80a120c123be48288eea813106c8305407834250160b5809c838b01548fc81ab003a4fcc96a85e30b96171c0ff81c5038e0b8416792a724da0aec19f82472471222e02b92af008e0074422880f110e20f4402888b0c0a4fcc96a85e30b92171c1e883b30742138c25584b5094a4b1a9ffc5c50b96015c957860500aa47e441e88051092011c0d581ff03c609ec12181e505da236c029805127e6178c2e48f5f27fe170432e92b907fe053c0d0540385c250063c786f4a7ff007496a85cb0b8e1b0c15c926ca7e74b4c9ff93f30bfa467401c85e327fa17f48ce825d25a54ffe9fd92d2a7fb08249c653fb8812106c95c807b20c14fce9f99109082e106c967906127f305cc9fbc041013d4fce422880f110e4fcc9fac40925714fce2e485c527ea4fcc1ff53f58bfa467401c85f925a2178c2e485c30742104c1e583d1257e4abc214805707894fce25b84c9259e14a496353f18e5a048418753efa58e14a425353ed80ee01d49f5c12303414fa636d878505754f9e2fa82e503914f96396812109f54f8e28f8529258e4f8636093df819a12329eec9191236205a9edc84327b323cc41153d79086202c41180f4a7ab1d343a987dea7a71a3435c53d18d1e0a429e7c749279b21944928906a7971de429f53c98bf607429e3c07901394f162cc85b4a7870e649e146bd8c22085c180805d03e91ade35b87cf0d794f0e336808507f94ee62dd862c81a3034c06881a0a72b09349dc47b58b3e1a6422147b38f661f2c3da484f836e4e5221fc59f087d2046408884ea7832134448c8cb1121225e4898896a77f201444553bd83620752003c0070002181c0f153b5800e001416593b4a777244c42853b9800e000c32f822ca76f045c0d048ab901622aa471c6050761202640488e2a76b0cd436182b2911b2024446485390a6078a425c9151095214e425891510a54ece4898848a76306c40eb53af91a6206647c8818823b046c08f802c8233047408c802c8227044c088802ca75b1de40a2853ea75719e404a841ca75301840fa53a786e20e4a9d2c871124a245a9d1c0d505714e863e7870f84660a3a384c70f0b8e1c229cfc25d04b6091c824539da3b2098c812539ba3ce098c8155399897612cc96353978d561aa496d539581aa1b4c15c53918816106c95e538f832e05fa9c6c1a9038941d69c7939127194136826901b059e41d29c8d391235e0b0493f538fa71e0b5c15f82d323254e4e3e5814306a94e4616282db23014e369c6938fa71e0b2c170917ea71f46941639272a71b465493182cf25554e2e35486ab26014e169c293872713381c2318b1aa70f116c22f844716494e1622e8461089637aa9c1c7d12703016402e81a0a6ff1f443e5814f0a7d4df60208104a6f712b425d913ea147428c853841926d1428e20d84172145) (ReplayFast.packedGroup 6 0x170241ac8dd0b81064e41c8192902720ec0c9480d906a064a027c813009d003e406800e900f201c00748039006003a415c1a50b2216a4467891b105604cc0ae89190ede1e5c466892510e20b4419d4337870a0cda19dc38506750cf61c2833c8a4b164c29244eb8b2a13aa276c59509d9109e2cb84268b4f16442d345a38b22168a2d2c5910b494dee261937aa98b0844a6253cb8b364f2a2dac5990b69522e0d9948aa8c71674a315497836a525aa47c39b291d51560d89454a8af06c4a2b543d834e50f2a30c66328c150961cc9424a84f0e64a13542f8dba50baa0ac3992829208e2f88822900b015c40253e9836e4fa2a04c38528114f260d893c8a83f0e64a0f54138b36504a9d6c5792759073e0d881ce83a306c40e844438b3e110a11dc1b5047508fe0da823e847b06d411e453b8b3614ea200c39908010fee1cc83fa87f30e641fc53a3836e4e8a21ec59f087910ee2cf843a8883167c22044a1873612820fac1b303e907c60d981f083ef06cc0fb4241836a090215ac1b705690ae60db82b889530e6c25444a38736128a0f7c1b303dd0f1e1cb83c689ff167427f44fd8b3a13f227dc59d09f54e8605b93a0857b06dc15e42b7836e0ada15dc1b70575090e0da824287930e5c1e443c5872e0f121e0c39707810f0e1cb83c287fb0e641fe43ff87320ffa253c39b094d13de2ce84f689f3167427c45b18b3216c22a1c59b0a8514fe2cd853e8a7b166c29e45418b3615022d7c5990b5d16ce2cc85b2a99b0e5ca69549586525332a44c39b291151d60da94748bbf177ca4a54f98bfa50c29f2c59d27c94fce0db93f28d7b06cc35e54f586f6281aa79c2a1193d36662fc870690a70e5460f8853140f327c433c2a115f1214e191839310a635dc6d7836f06f6359c5d2876f02660d6c60f806515f2068c4338ed929b20a6c1538d0d1b5602fc2da8d851b4e115c8b283e529c1219e6aa8387140e53946cc85950e36043c17c886b10ce235c486883910ea064c19e80a9044a53760f781f50c2a0a3a41bc8370325214e50388530bfa5372429c3931b5e53c41ca8a07183e53d46c784e10a8a53cc429826915f20a6c1538d0d1b5653de347828ca9e70c8c6aa8387140e5394a628d9906f6165438d810f174a0be4432886b124a235c414883929e553d6a7a94c721be130c91354f5940e0c8c6aa838729ca36642ca871b021e0be4432886b124a235c4148839298a0dec5d2856b29e70c8c6aa838706b60dbc6b38af90266068c0af80c3032553c60948394a9df035c0689463285553b601b83a0a9d7529407b48259196209407a54e98bf2194ca73c5cf0e0d539608b949a916f235c45b54e3921a219aa70c68f0d69537e0a1817883ab07bc0f880110b860752a6ec03f03a9240e37983a1110e240aa6dc0cb294d5366153829b1b564f4468654d7a8b2240aa6ac7df05120682a69c0610c360f22a68c0bb016e00b2a67c5d1004207caa66c7232997045418754c98af616c289ec4c1096a132c89e44a587361292a63c4c109964362a4ec117293953160d8803f2916170c05354c382660572a60c7eb0a1e157ca5694bf834a23640ae883390fa20caa5ec77b06a516ae2c885aaa977143c2828c5aa973184432b54b78d161a242f054b5822a0c2aa59c1a50abe16443f5944b29631d04a57c8d11217243448554ad8b2206942af85a6a9571844329508f8812106c84754a9a2a612dc9af54a7806e03d4a52d4530741129636e84a4a9470e6c26e54a1828202640bc549f8fe21ebaa4ec59d0e520ef427e549b8b3a4ea4a45872909f9526676b84b71fa9129607084a4a92f0e6433685e0a92b174401081f4a92716643f985b0a923197c03885c1045a237c42bc87b10ad523e06b84a6a91b521ca45c05503e952262cd859d0941521e30c86150fbd0ac60d782b0a90b0e6c06b84a4a9071dec1aa54038fe2500aa40c7f5072151fe1cd84a4a8fb0454188547b836618440f854798ef60d5aa3bc14302fd51d63368085048151ce3f186e90f2d075e0d885fd03ad51c62f4862ea8df0a34a36c6970d261782a35c4e50a3116d623a87fd0b6951a64008394a1134224a348409215951a62039089a11a105c84454678fa61f2c3b154658fca1e5aa31c11709f551860d68073045d517e0d8826f28a9517638486d109b1221e4658886a8b717f4383545991962092a2bc043039d515602181d6a8a72224413c87b104d51462e685cf0f0d513e2e285c70f0d4ea630d93a8a89b03b40ae544b8a1e169aa24c8010721511e3fa87b0a88b20041c954439232246c47a544186fe50fe3fa8392a87b16443f6846d0b5150ee9dd883ca873217440f543783a61fbc3ef5435872e167c2ce83c88eb320049e247518ea21d643ef543380e608b242ec91310b950c60d8804503a950be07084a885ef0e1c17b542d8bf6029aa15c39700b602fc1e450938836424aa14c043014d509e03d83faa84b05140a083faa847167408e802d027e068242cc92510b1056e2c885a902b650864678775923620aa0e9c7770eea1782053c1b103a5028e0518013014d07ce0d981f2a83f01ec1fe53a983664ea2a0ec7fb064a0e52a0dd41b0816102484c541ba64e106c84154198bf21d5c3295417826a149aa0ac07b07fd504e3be84970a7d504620b84192131503e90e841b2065425684a841b2695)) (q (ReplayFast.packedGroup 6 0x12449f2555f86de2262503c0bf140d55760078854aab720244405559807a526c0165557a5f6132c88c55558c2e0f1aaa9c5c50baa1c2aaa8c0791b5700ec0504c1faa4a0e8257cc7fd278904be57c812f276e36ac1c682a7183d226644c8392aa3f1fcca8f48178266205aaa7c13f028200b2aa6c11709f9205e1b28816aa97231444e5549828651e2aa3c1010255551639287deaa870facaa0c687084954fe36b87de983f0cac60f553d8c5e54ee404883eaa7323542d554f38f060d5aa59c6cd0e154ede3ff83929b4f068c64f8d6786ca359a64fc5650fce16a244cc2310f961f3c1ab81971131205e3b7833c837b16749db412f993e04bc57c8817088a52cc6d387fd037952cea598816940b1ffc35d4817940a205a44ac89511a536be07f80fb0059205e57c8da7034e205c1ad837f06f60dc4a798daeaa6f228c46e5535916a13b264fcc9f15f154ce2b985b0993f36ac40b82a506f6327aa98c8010ed55486054818b2a4153f62489462a9eb1fb4a7e943c91db20244764ba585160a443498240902f2e9457c94f51b561fc440b54f5a9ea0a9464f5525908e2222a88c77307d6149aa85c0b5084d53d61be8ba4a9cb1ffc3b54d858f0a150a6bbc5430a8212442c64ba5974a36bc5028da70aca1f9c0d2835b15f2118c04985a9119e234c3ba881902be062c0634d67826615940d288cf0eea024c0af4a059002205a44cc231051d214e33987e50ada04d43b683eb0f3254942934817825e1dae1958394883b230c41443ab8f3206fe4198920837b117c2268d771b0a1934a08412faa2204ba098c24304e904be6d794f5025e0dc46b3876f06f6327c40b8da706b62be40d393aa825f28141ad88171b4e36bca7a8ba5034a1f9c2b285a929ca1ffc42981b92a16327c60f81bf037a1f9c0d285650b52233c48088990eea233444d80970cf24eac0af8163083a1e743df876b0eda1da40c5812f0262132c37988ff112e170440183f10756109aa96c05503e553d640b94b31b4d53ce64f8d670ede4eae3f385610cf23686a7e85a8902f544440b4d8f8c2207ca40bcdaf0eb2307ca7a94e515f211d46bb84731b0a02bc40b8ba506f653ca40bc35b0ada068c04980c7102e1dd444c815f025a04d40998da11ace1e146c7836f193d363e9d583e9073a15042b78d8ea9eb53d4a96552f888a1d62a96cd7708be2be2a95c1450a8154a63418424aa4f186c1e3552590f6247aa8ec1a52a39548e0a787850a81548619e8225051d53966d594e5183d547e2bf85b0aa3b50f4a10815eaa37045409555198266057aa8bc07b014954560af94210b51214e4299511983e2be41509510aa2700fca69551186fa327aa82c3a507b93556a4d806c90a73554429481d903a232240ac89b10293436347828e940f1a641474853974a36bc42985450aca16c46d34853940e34344294a07974a54145038da6aa1b015c0364a079b5e214c60f950d140d543e308948aaa1b06943f3950b08b616a2a85c8cf0eea2334438835b06de359c099876f067a057ca84c225011209d2a82d5051749541e1379456aa0b307c9e2835b088a2be40d182a7054236ac64f847306de36146b38093015e04cc063815f105f20644174d0d87962be460f829b054e0a846868dab193e1a3c13486b5051a17eca5c550391562212a80c36f057553fe3b68524a9fb1e64a7dc901119d53d660f85b51b5653961538af8a9bb15142d854d9910e20d242bc8571071534e2fd93bca99303f409554b388c62be2a4dc05100a60682a48c00f1069214e4298394a91b064c46e544b8be6240aa19c3b709f9505e3b688d6a8231a3435d48539aaa214aa01c03f039d3556a7a8c1e90cf1f9c2b285a690a7307c42983231aaa076c6868ba503b235dc6d78af903460d6c43382a729b2327c6d580bf06de1a3c2da8d851ace0a346d3845702661dbc11287e70aca16a419e93e790f223629f1c0e10dba0aea429c31510a5425601f93bc925f004400e8104925b1e5c2f68798925706b4a48485180822142494c1b329b9249e0d994e4924b06cca46415b834a056a491c50f2965246e0d9949a92331faca254915a8224252489c59929911dde3bb9402921b198ca1948f98ffe1ae246bc593282d232e01a93e6918f00dc9f1487d80762122407c5eb101d07060d481c0845f06b4117422d835a08b22d4c5910b510be61c382f883cb06ac0f241e1835607820f1c1ab03c50bd61c382f485e70e1c1794339870a0ce2140c3890501071e0d481c6838706a40e141c983520722159c1af0565148e2c985228a4f164c29344258b2e1092409c87d102521e643e887890db21f4436481d90fa20720c9c8d7032520c646b88309147235c451487b91ae231a40dc8d71035216e43d885a908f21ec423400f9196003a027c8f9009d23de47c88f6914323e4450489591f22252458c90d1161218e4868862916b243445a490192362462462c91b118922be48d88ae9133246c44c4873923621ca430c91b10c120ee492883a901b249440648c3924a230a459c9251165226e492889a90e324944384865924a2192479c8f3120122fe47988be917b245445e486f922a21ba2e0c9130b81200e4898802914f244c45347c992561f2247ec92f0f91237e49387c891bb24b43e448db92521f2241dc9230f911b2e47e86ca8b83236c2e0483991be) (q (ReplayFast.packedGroup 6 0xadab0ac07b013d584e2fc870aac2305cc9be560f8e6e04bab04c0352c1158361e8860528e1582e36480cf091558269eb81c6ac0f1b44a475605807e17f49de560380aa07bab00c47315f157fe1c2876f107557f65cb8d7906ca3562a92d525271957ee0da81b3051954fe36d953eabf31c64156831905e91e663b78798abef441c96282e523351c3e01694d10e1d070601a81c0abeb024c0d1815eabe7045c2d887cd09f957c60ca8542aa8302d4aa055ef8f9a1f6435a55ed8a961db43f381a5193e0dacac4559f834e02bcacf85aaabd70f64a3855e9829e1e1429f55e78fde1bfc3af558b8fce562aaf2c7f90ebd578e2be95e18ff216c2aefc1330ede0ceaa3cc37728f157763f3854b0b51576e2a483eb08924c8aaecc7f908f24f12aebc37b072557563e793830521574e0d384690b55574638d810f05f1573e19695c6ab9b15940af43ab8ada0eaa439c87311bd572e2fb83a0ab9353ec3ce55c78ff60e521d5c36507555716106820723c5570e46888d3121623dc3a487c50d59570643688d8ab7f047427e55bd8ab2154c71d55bb84c6097481355b984c6097480c55b7a0ce096c8d155b5a3c6096c85755b3ab664b6c39d9378ab671cdc39f92dea73b4e7412e825b214d56c61c2876f0d0620eaad7c6750f3956b609084feab571c5c3a255a9827e05e299bd0890816106c99b55a781be036c0d05333a666102c85355a18cee19cc67d557f892213daabec3e50cb155e62b085630ab62f32ab9d0890ce6102c99b556982860682a6ec14306ad3976ab494dd1cb955a6ab4846d08b23892ab4cb4b08aa2ca2ab2c699017e1102aa4c10f2af954762368e08a9eb0de4aa44b158892118c22d8b14a9bb11247135413a8262d2c2308b4ea907050ca41541388c6119472e465b8da61c2a32cc6590b86196a9d5c10f0e36064c43582f6a6ff02ec0f68290a5ff03f4081802ca4fb00ec04e4dc9892213ea69dcdc902920ad2582c07b1b55226644c8d3b1609379634c957e9b934fccad082b69a7737241b8838d0ce60dc4a2293a70fca04bc15295730ac250f4a7a88cf0eda24043ce86ef1a76557c66e8de519dd34ee14f8371272653746988d3b064215dc9f9937ea4f320042d84de38cd609026e4c673025e0a9493c85450ac2159c2aa8dc919e62f5c66e4dc9825e0deca228de32af238e47298dc928260ab493e5279854a1f9493c9445100251a41bd8cbd2b1a1dbc19087991962245c1568871281254cc6775279854a49e465e8cf30ede53d293cc2a706f60e3493c832b18d949e615394f50ede0cac61c4e57820205f26e5c32b07192c1644c812f160a0dc49d3838d288a1f8472e81a708c6372c2b085a9119e24046d0879d0eda1bbc72b8e3d1bcb15dc97f4dcb8cf233dcaaf9568960b2c142b085671cba38f45ebc80127fd2c16582944506f633dc40082a10ed631c2582cde50ede04bc72e87e7034e118c2d493ab119a233c67b887112020dec3cb86ef1c7a2c146e582ad2812395c2bb941324f12c161bd958e913304bc44c8bd715322c14588951d16965114a34836f15960a8c1958ab0aa3b2a645828b110ada19cc3f281a517b6233c3ba89010f3a54741958ab105460a74565955f15c5547654c838d06de028c565809702c60b748334b058ada19cc3f2876f02661e6448f891711aa21c419d82ad160a2f6cad28b4a97b706942308c9e97af22640978bdb17ae5114a34836f065656326d9c76d0f312f5ead38bd71b6619cc04981a30fca0a94ab9943d29ea547446888cf0f7a0624a718775120255940b1879d19620b7416882f6ab4f0a945c0955f053e2e3aac7c323071936ce6d9958d2abe5376153829f181136ce1909563071a0dbcac74bdb913204bc5ed880129ba04bc5ed88010ed60a9c6d955a3aae205726d9c7e516d6569c61c4bdb97b62f5e2b0856d17ad2f6e3f295a9034e11b4a1e8bdb2b4623444678db3175a538c3ba89010ce6024ca7a879d02c6057c3de82dd05a2062417b55a98fca2f5c6f195a7834619cc04983aaab471dbcab3c6731b412f6e23687e5054e0a7c5ed956316d6568c61c4bdb971e20ac68f4899825e2d3c5ed95a71bca226472e944528d20dbc67b82a12acd22665a78bdb2b4e37942b680930346118c3f38c9f119e1dd448081631132028c67b867905421e7463882dd0656419aad3c56d0126068c099876f02be20a4438833b055a372cad18e5d2b4b0c8ca3455a388c61f9c41555a18db614fa9f4c7d327d20c3aac8c55d2b21567e212959d9142234aacdc30b0e4e0aeaaccc2ad2811561e0879586ab2f035415a5595824213f2ac9c55d0ede5646a3294fb2879563e14f82a51915563615382a517e5562e2d39589a9f61e5aac3c595070a1c6c15682f72b0b21b447e4da18fce3682ac1d4d1052156061cd83990a7955fe05f8290aafb1c6c17b54c980c6019c08994c9005954d6a9a889e914b204c452557b82920682abcc2a7053e31b4ab18d3eaaef1dbc3b68de0aac70c841ca87cd0f9e558aabac1bf02bd55ce14f82a51a7e557c6795571906221da1d5c1330ede0eac0af556f80820272415c565105555b61c28871101a0cec08382ab061d55ae43d887691330dbc1c688992ad3350c14d9567865631c2ab2c29f054e0dbc1c6889906563022ab1c1e70522066c1885413856e0ad406e9412aac3) (ReplayFast.packedGroup 6 0x5a223ebc59d0b3e5a923d7c4d32d611e4610480b28b7f16fc76a43ef85f60ada1f6c59b0b3e0fbc1f68d7e8f1b17ac10496488de3166c2cf807b080116feb718e690b36167c2df458783ae3b540eb859f0b0e166c2dfd42708123afa0ebc1d70b0e05cc3eb87d10b32166c2c2858909aa1ebc13780a28b0f075cb7180b30fa21f6c7348ea10bca161c74286f11d4a5ad43c6875b1d2a1cdc35385be8f1b1bc475280b30b0e3a14b7d8e910fa216743ed875b1d2a1cdc27284af1c5d1bc6b5b878c8b0f1e3475080b30b0e5adc75245878b3e1674a668e711a721794b7d8e912d6a299c3c888ff0b0e1bc439b8e948b0f16642cd87890f1e161c0ba8e809a73181c2f284ab09aa3a5475296a90e6e5ad43c888e111fe5a0a3c8c6070356179469c478d81663a842f2819d0fb639f43c683111ce206ac30382050f223a9439c96b52d4e238469cc5c1081a197473a8ff31d11299e2578e948f235bec748859d0b3613547d1884f1d0239e415f82ef1aa2353c2418d4c8b7f1814b7d8e910b3a12ac74a96a909ca18ac53388e1277e229c2df85c08f1b39f475080b30fba1f443ed820d0d6a1a9c10894f90eba3a9439c8c70881b06b42f2962e83af5b8c05987d70fa20664206878d0f121eb43d885fd29f2075c134945f03f20914a3c8e751d425b9c32f85e50d4e39e433d88eb2766086c73e81e1042239c20f0c60704fa0bbc0f0478d881a5b8c72c970d0f1a1e443e883928f231f443b595068f1b02cc3ee819f0fa216642cd8e991d421e343c88ea51d0217f40eb82692c5a0a3c73a86b51ce209f43538d390a9634f272fc2b906b1396620696e301661f743e886b52e16396472f8ecf1d3139663e8859b1cb21a9c7508ecf84de0e4a72fc2450b3a166c72f86a71d425bc4137826b2db63dcc7978fa91d9e06b41cd942f2d663d3435f83350bd2518272fc5991cbd5c2eb85970d8fa20e5272fc5491cbd5c2e022821b039d3b3e7d485211fa110367678ed52dc639a42cd859f284e103475f5709899e5222b83c83311f95c163768e3eade316742cf86070c0a5bc2b71d6e30fba1f4435a85990b36167c1fd83f900361734a1a847b0fba1f4435a85990b3e0f9c9c2841b1f7d5c0e4449701908e4ff601885eb04b64ff2b74d6e911015bfe2cc859f08f55bf62f5938c9f4705d42cc859b09aa3e8ab7dc4d12d615be630386051db25334771490387b2240ab7bc5990b3e11dab7ac7ab0e195a2e2ce859f0c0e181475694cd1d75229645284248b7f16fc2dd968a9e1b16742cf8f0d299a3e12b79c1291ec95bc678b94cd1f1d5bbe2ce859f1e3653347c956b38b3a166cb594f118b3a167c30386051e2253347c456ed808e16742cf83e107855baea448fcb095a3f62b74c8090c555b9e36996e581aa0aeab71c41b08163ea2b70c3d91fb15b7e10d9094acd317dcb3456dd807e4ec2b6dc59b0b3e509ab6cc7412daf242c46d56d5809a18241d856d38d92122ab68d4af0e915b2e13796caad9f015ca1a56cd8baa12a27f9c59b0b3e021433684009f471eac2c34e9d8da60aea059cff31d3a10247d140b1816202cc40156cb8bfa5152b64c59d0b365abaa6bd4d70de95b1e34e847a83af01140eb56c58a2e5b0e45e8880ad83115c59656bf8fba1f4435a4e9d8b36167ca138e9d08363fcab5ec77310e65662b5dc2a7054a0cac5f556b984fa078ab5bc21b29f15ad62ce859b0d7e1b0474896b381ae12a2b58c59d0b365ac2a44c6d129115ac606b84a2ad5f0e6ca1756ad85ca071ab55ce85299a39c2b54c59d0b3e0f2c1e896a51d095a9e2f4859d0b3e583474294cd1ce2181c31783cb2d4b015c1e156a38fce1e725e2cbcd0a962f12b50c785029e0d5ab4fc5b707415a761978394ad3706cc0d88222aa4f0184a93569988e21102b4bc5910aba1b9c48c9695a95e1d12a1cc32706210ace06586c305a203d4a1c82b2ad270f642f496918e7e0814317568f809a078ab46c60f078903de07b848d114e207ab45c48b2d13002c1d956878ef214eab42c5cf03e95a0e37886730c555a0639b862aacff19b41ff567daa764e32b3dc583028a1632b3cc5830b1a59de0a28542aceb0bec0fa484b85ca405a403c84b100d59ce17d82b8ace319cc6fb566f822e13e2ad6c72d2b5959b600d83fcacd7015c1e4566980720722b33c23702960d42b32c0230149598e0fd938cacc314a4a475491819603d2115c221025508a601180a083bf17d436181c70562217441e41dd845608a40d581dd03be52429ebc0cb27ad597e00682b2acbb17142ea8704acb720444445659a766078ab2bc01b014159561d095030915594e01182b4aca30324a53540189721b04a0042a984fa0aa2b27c5d5056d593600a8023013d592e133938cac931aac31656478c0a18b2b22c6d128fd590e2ea8242906b224441a54618cc6215ca3054db8996536ab20c75d2c7f1ce4097563d8baa1c1ab1dc6d101ae134ca3f5639807601ec0bb809eac6f307c0e35635820a0e04386563382ee09cab18c66d010a090ab17c65f0b8158b61079430ac5717341fe5539aa7221aa9c3c5e705a24e1ab14c8ab111d4e1e361961c962b2c549c38deb089a2c62b13c6490eb5589600d809eac4710a49e156218c0a0eb2a0ac5292829587e02b83c6ac3b1cdc26286f2ac37038436e82bcac3323bc33d56178da6)))) (q (q (ReplayFast.packedGroup 6 0x1a4634885e09e2f1f5421f4f11815e116434184269e0f020c29883fe9e0b01e41204ef98f9e1f543d64e6582660d7c3f581a50a9a169c46888cd119e242c43887750e965024168815c9cc7166cabd4d7f8ff65a7262cc1350ee12f0e0d2815c949f069c22b95dc8ee306940af473d8fd656aa399c2e505a23b6a292c3d129d9012630e80490b7e1466094970c833b1394b05404980920394738819d0a4901260ef873300923be41e885e9006e0e8444088091ce21cf4a5387712c9214623b8c903059a1e3479e473d81923cbc210451983be0e8c30e873300920f9c73880551df20f442f48037074221fc4538edb01960b0c28c47339df217a40ef83d11ce21ccc7a180cb294e0b34b248eec8e6739c477c81df07a217a4b6496491f8e3bb406694a705b235fc7af404980925bda292cd7f0255146628c8edd1e5e085400a806c8a330b3477584e52da5108606680cb1e7d071e06582cd294d02c629287c31019012e191812a8093111477c81df07a217a401b83a1110a22fc444882710fe229c9df8e711206163c05885452e12071c1d985190a2e002c02580490e7a03c40d296490b5223342108f05091204d440682091cc5108677c81df07a217a401b83a1110a22fc28b8889104e240c43f93bf0766002c07894a701ca39c40ce812b2c921b842ce859b042a35fc62c8f012bda1eac63041c781625c2477c81df07a217a401b83a11102202473889030b32167c2728f172d8e18b2058cef903be0f442f480370742222441380e51ce20674095806b2c923c440588f2f019203c40e382092c9a3c1a0e3c1df1df217a41e880370742220440489030c5a1a9c0e340b19ce23be401b81df07a217a41d08889104e3c44b2488811012221445f887f114e4efc07289030b3a163c26c8f7b1e0a1394066946b075a0ecc28b848909162f0c52780b10e66012c3b886c90a9a35fc73284209ef7240c2cc859d2bd63d86627850918a13c460a980f1019203340658f2f1e223cfa797c59d0b361b442544f17ac923c12788c6d32ce53c363698706978b2f145e34f079cda055c7774f0584123baa0e3c1df07a217a401b8ef9074222244238e711de6071c16c82cd1ec235fc7a64f019e023b6c16f8f369e030b341648ede9dfb0844036442187a603c4a35873d026a06940c9880d11ba233421085a8800300041d04e719ce23c142048f169ce31874b6d96e31ce13bee0d488cb287624326bfc7d100aa085417d96750b9e0adc1c982fb033e35fa76ac2fb2cea173c76a4c4b8896312a77ccef90996130c7f24ef9896e12aca4484c31f8d3a2644888449a730b44a53475d81aa04120efc75d03be173469c8e890de23dec2048f8e9dab0adc6bfc33f125134e630e96e28f5f0b7c77e475d8b3e1674a6687d707c23c1c2098f168cbb00e40e341df8fa21f6c30e96cf1e02077c77c8d7f1daa197477185872c925bbc3ae82dd2c7d19760ef8ef91afe3b54b678f010c3a197479782db05a616fcb778f671f463e2420b8f8e8cbb077c77c8d7f1daa082c2f5861d0072071c41f88090cba5b8c744465d83be3be46bf8ed5041617acb6789030b32166c2cf94271ef6100c7bf847b08ee1a741e5862c87db00ec03c809e8563033425880f483bf5b3c780805512061f740cf819d0fb606bc15581df1daa0c3c0fa81f703f20844771828f0bd60b047f98f7b05625bbc32e80cb006a071c41e884528b23c4477d86c907da170232ecf0104223b8c2f581f9035e240c30e96e30b7e3a243d780791df61b2432e817104da49f232ecff31ef63d9c12c81c3107a170432e8f8e85633b543e887db0c3a1b84b2041dfad9e3c0473a8d3903be3b8cb2496ef05a23c04b2496ef0bce3c0436182b110ba23fcb0e8f0c83bf34e406582ed1e0217ac16680350412071c0ef883d108a5bbc42e945905621b2477d8f11a472522269cc61d1cd1240e30e86010c0e1814b6789030b7e34e477c962d02523b5269cc61d0c02181c30296cf120616fc6bf8ed52c5e34e4b7784d51e22105cb784d7fad9e51e2481c6070c0a240c3008f011e5e35fc10890952c92171cb7782dd05c60b4476a96371df13cbe16682d91df23cbc76a564984225812b16c9030c3a0b04161962cac6f1f740cf8f011ece0bec15c82b7003a0cfc14781f69df316742cf8ef89a73240c30286070c3a5b8c2c385bf1d1235fc16082d31e7234e47b3562f9206187416d82dd2c59240e302860712063c32158c2ed05f63ce406582b0ac5b161c6bf54799e023cbe10a8ebf80aa59d2481c6070c0a240c75f96ee92073cbc30286070b6e16742cd89031df61ebc368968b09520f64b28490387b23cbc481861d1cd216dc06694a6a85f05cc2c24f2f8c0a181c2558f2f2dde52242568efa9e5f1814303861d095e12f42628efb1e225bec2df49038c0a181c78689031df612b430386051daa187478485871afe082c78685b700720f64b1b49038c3a3c242c38d7f0b7e181c3028ed51e1a1cfc2db85bd0f5e5ac4b7784ab0072240a784c19d01ca04aa77ccf39299a3be277dc59d0b3e3c24a668f809d7f1b8430286070fa21f6c30e8ebe9dab16742cf8f55299a3bea75fc75b2c1e3c32744c59d0b3e5aaa73ac215291539a609485be9cb300e4b1b4d7f8b3a167cb7c4d51835a092413e890c9a9b01e411f4d3981aa05c49be4a67a77e) (ReplayFast.packedGroup 6 0x45e68ec824d22f15e8eada86a7049745ec1259028af4331c460e86e918e55e7e8e7979b04c63c14810575b816e5d6abcecc5305422cc280ac263049a4052593cb2708922d22bcdd1cf049a45daba4c7d50f9e5d22bcbc6e92f2d5e6638c86ed2f2f5a542d557058dd25c12bcac7192b755d960cb976505155e4e0a7814507055e46bc88aaf052a2b82bc8c2970542301abc7caf7052e342abc6c34105755e2e62282a116355e26431882caf0f124426b577185a21d12bafd7712ebd5e161569682aefb4d143539346974b1a645d257718d561aa48aa575fa2721a9c89b46478c8e5d3a812c7cf0ed5191e3e7876b0c8d407e3f186e90e89191e323975f2e161f641978cf7203e17e4abe865907c61d64678976d23b6472464e8ac92e7e0314812576d8a125db280fc6472e165d7c1978cf717e217143ea87dd0f9e1f64564829b19121a646698323024e24948b49771199217fcbc28cf10b625df43d5870927fe15bc5bf8ced07f2024c1f5901eaf0b115c287850919b633946e4870328c613f46768cf9099e0f842a591caaee31f6431484530a164734672880509f945a68eb820322d15db6bb88ce4a3a71af40d046478f9e191c1ca51b3a3a20b148c34647aebe5db41e591d30c8e19141f283e32365596e19f8f04a3671d642fc85e30faa1f743e797572cb61aa48e891b3239213041918129124a430c8b28037074221fc9df92c70a125e0e56382a717dd596ebab87590bf2178c3ea87dd0f9e479c8ec91bb239e13041918129124a43248b68037074221fc9df92c72daa142422c8ac6a3a7474c1959772a3a709ec195976b0bfe0f841e585e30faa1f743e7965b0d4e475c8dc8d7f064604a4bab8925218e45ac01b84c3009a18241d0887f277e4ecc1d981e309ca142415391d3158e2b0426785b0af032fa4bbfc2a71581596ebb583e10faa1f743e791e323b246ec3028d7f064604a4b9d8925219245b4261804d03c6596c292577d814605dc93c5773aee60a741538ab4aedb5db4b16c32b065e19625d2d62f0782006c05d962d174a0d14145576d86565db2bbcc84d11224b1abb6d75f2ed61f64402976d0d4e5de4bb4577b8faa1f743e7832312495de66bf81272eae475c27e850b2eef5aec561576daed620148f191bb2eda1f543ee87cf17ca18941018ccb22da0c94492577584fa2f72180c30103e95dce54d829f17b95daebb986a92ed55dce8f186ab239d5dc609384fcaedf01dca02576d87a64762bb5c6a723995da65f282a71579541620491b091270e94a8284ed1166224abb0cbe72ec22f9244ac8950b555d9e43f93bf07655d961a2808117495d8e1a28240aec30e945f5575f8f9e5d041ca574d8faa1f3cba6575d8fba0ae415b834101b20682badc07905155d661b982baaeaf56345655755a16240341689052aea71c643a2575183120562ba7c7cf07295d3637686e919b65d2467c574b8fc633e41bf80a2881f02bc063840f08495cfe3ea87cf0dd25cfc67c5721ae42243ab32c2b705720dc4b3257498af61eb2ba3c73926e15d1614f8c8a99f731dc14f8ab6913333ec44c8acaae87325c66f86e919b95d0610d9402ae7f1eb4b9ec17701455cee153862515955ce63e787d90eb55cde2899735ada216aab99c1e728715cc61538a8cae5f1c643a44cb38e3232cab96c3e32e57015cb46572988ae334ab93d4af0b555c965fa82a715995c8e469972191ee1ab2b8fc41b0812407ab8ec41b20415c6e37786ed19f55c6699e840b21655c5e03c80a0ae2b036415c571397e219e463957118856507ab87c2d129b5406e02b83c484bf406c130825f2051406e80d8263235920162178804adf317142e196f8839f01140e7570b8f9e0e4ab7cc28503e6006c11f5689827e038a91fd23f04c20924928523fa5e2093491f470fabf61c3a9d5c595275524ae12b892a83c3080c0f0540185c65002addc7e32d11567e22b959eab6b56ecada55af8fca56baae6c1a52b9920ae1b0882aad8f5b4cb634c598a9a3162b25c0312c9514962f48524ad27181cb4955bd8a9a56f2aeac0bb2ba9550e05a9542aa2304f4a8841d58362075248cc59112315ace12b96b2ade31ffc1ca5439822a50e2b4cc68d2d31577e1b295de993f069464f56078fe6244a486c1ad1219232e0d488caa6af00fc9ab41d781ca075a9d6c4d32c0d3c4e2cd93ac9ce339c478956efa49e09f490d56d385360a5c4c356c792660a5449b56b58d4e2fc2b59c0712d63197c11656ab8a520ffab54c0452d4f05d4082569d81a20412b4bc0b9087956563969594ad17182c30687dead13143cb4b542d8aee50b2b41c71905ed594603c8075051d56762d4959d084d50b6248964897b71fb433995c917b54d5e10f942c8a434cc49b3852126ad59260a2853eac831f643ea86df296d58fe2e885c90ca158deb1b963f08a611ac711563fac6e2c942288b48ac6f11a4233844f164d58be30983c4ac5b1f642ce811f09fa587602d81a0abbb116c22f845d169155eeabd90f9058e4312abdc2df0592462aa44c60703c551e6a3c82cd05ca4a42a3cd13b059e43d2a35d46b059e0b34893546ba1e20b94942543ba8764a8c17290fca8770b3c1669156a813087ca895381983630442868c14a473521c9c081f49ef754fc15d473d8a121cf27afc5910b2a3922797c4830aa644fa174c2ad05d1)) (q (ReplayFast.packedGroup 6 0x5d5c55c83930fd21c641ad9471158e561c80a8742ab0f2444483883110ca0bd417c82cd030a06240ae95858a8a49e2a38c7190fd21f543e781a508aa50b4b9283730f5a2aec2a295f92b8216a2a16c6e9193e52bc3a150158dd21bb4b9297491581226640282a32ee61a641538abf0b2e07ec3e7867d274e510455d9725072a2adc3b787e511312f6e55b8abb0faa1f743e78ab9056e0ab449291ee91330e146bf83232eae2ae4448c719109b5614afc4805aee61f3c4028bf1273e561cb7c9765072a0a1c3ee8d38900b22642fc977304f606e42f18bdb04ba4e7c12d95b52df21aac01c90392132181c402907f07a20134a44884d27664e74448888711c24b1c1d0850528e12f6e80a88992ee61a645f3973f2e625c2c1ad8d7f17b62fbcba88d7f2e4a5f343844bdb97e60d6c5ed83730e062f8c5f4813301da53025edc6e117b65c9280ac8992ee6171c2e287dd0f9e0e4c9d383952e7e40545f8825d273e096cb7c828704825d9401181a1057641541668125201d40563e7839507261a643ee942d273e5be480a542d8f9e0e5418a839306b651049d387d50cfa2f9c5f197250b2e0e143b787e51afe0c8c384942d17e522663e783952e165cfcba5889917e15d2e12e939f04b65db419f90b3059e415244cc8992e625c2cb9f835b2ee61a642e387d50f9e2a6c5f397cf03460c8c5f0974b2e4a0dcc3d68be3056e151409997bd02ba20a43ba8871119e5664a1e8bed0ae22fbabdec0e501da51e4bde8be8ae9735fc5f9973f0dd25f54094974aafab03b45f48bdb17de5f3693c856f2ef7214c5f64bdb8aca2f6a44cd70b06e25cfcbb68bf12ee61a64b8583712e7e5db45f3859706fe0d6c18a85c70cfa5c946bf83232faa2262bb6c5c70b8a09749cf825b048242cc01182cf05764152ba5d15922761a9cabe9156ae7f5f3460e565b874613f2ac3c25904ba096c839556f8f9e0e5425e80892ee60c54b85835b2ade561c10481fb2cb61b842fc974b2fa206ecb9f8b7f1afe0c8c67b8caf0e325ce43a187e30fd633e467897518f5649e2b9fc5c70b860dc40b5973f21b60b348f78323056d5d2e37081fb04120d6c18a808905460a9c55b974b2e6235fc191975715721fa4bb6574b956e17e4ab785c90b8a170c1bf837102d605dc782832f0e125cfc14590db017602dc166803b005a47bc07084d8ae7f1f543ee87cf0fb20c04a6a565bab0e07ec104970b06b60c54044965b2fa206ecba88b7f065e33dcba5973f064632bcbb6c7192e721d0aba8c35b0fba1f3c3ec837f02d605dc19788992e7e00eca4d977b00da16c4913922d07c65db4678565bab0e07ec104970b0b8e0a8c153965b01455ce648889071062219417a82f9059a0614ba8565b956e5dccab7837f06e25c9419797570dd25dec19190df245e48b415b82cd0d5255f49485587aee65c2cab7965b2b0e30745f8825d048e5ce40515233855a48cab9cc6e106b617141bf837118e63c1461b90e90ede0cbc166833918e221c43f195af922e1e52ac3d65b0dc25dccb85956f0b8a5f34ac3825d048e0a94b9c80a2a9f7159464f94fb2b5d5ce61ad837f06e22acc7828aa30fca43a43b782cd0f2a4e9419c5587acb65dccb8580a30d322f9c2cb8a9b2f9a0d6c18a87d50f9e19f41bf837102ee5c945f187e5070a1dbcb9c958d0e120c8ca16cbe10e32561c47e8beb10f250b4acc8becae731b8438085b117d256445f7565baee65c2cab785c52e723074b2d8bf0aadf1f740b8956f024a02dc03b81a0acb7097412397d705ca0b34930965b25495f5e8ac90e9059e3c1419f90feae73028cbe6970b0b8a0dc40b88f052e72097412390e905ca4982b9cd70b02e20dc41bf97cd062a5dcc34c85c70cfa2f9cbe797250b2e5ce4bab83232fab1ba43f28be3056e2f8438c82ad2bfe4a9448397d38d4e1d0ab9cc5c7064a0adca3c84790c8a5ce2be8cc9d05422bdabe7ca9b08b22f9abe6cbdf054a2a7abe5cbe5054a2a92b98d7cb05465cc2be5ca8b054a2d52bb9d7912ee62fc4564829b191120ae3f3882aaf930f1405d828aaf8f5e9403086992c5d5f161269172897b12f4ba7516b841a08048b557c390ca5742be0cd43052e2d3abdfcab1054a31c2bded74908f55eee834826325bd5ee615282a315515c4e553845515594e5e9cb92c30d4e4b02b32cc4d089231aa323c05d03e912f6323970b2e2612f4ba0822104965be43ee9791202b0a1cbb28d39824e0682125d015049512f6b89970b0c8e58b41e5803b044217e4ba085c90b8e17142f197912f5e5dec1459179064604a405b94d12cca49f40648177097a093485b917122fa131469c44bda322477c86491e7097a34e2bdbc2d1216d46f68de90bf05a2460abdac56f24f15ece6a2829716a15c4e8129712af6301ec05057af9e0a0dc49e357ada7c60c4abd1c14102960e0abcfd02908164712b89d79f100a5c2cba086470faa1f743e787d92f221a6423c832f0646049c034892509fa5d940d08287016e45e405095b52f465c4c101916d04c6404ab89caaf18e23174284850518d6314cb039713012a40a2bc8d791054a0a641518a9caf3f1714b8586472e825dacbcf97912f561f7401d977b2eca049c0d080b701415e7ebcd979f2f5201e41b8927caf57104c20a9028af53473c1319020af4f1facb9b57a580c207ca180c05d0601) (q (ReplayFast.packedGroup 6 0x608e6528cb53046331263dcbdd18fa2dbc63d8c850a2618a4732580b8c825d042ff56a3822e406c27e440f897a1a342d096a3197e1a3c2e194e50f9e0e5419181f1062a35fc2e29805300e600423b86e930a215842079803274e08f4c0585f90d6d61463f58bdd18f231f455a87190c52069cb9b56a38b221f3c1c9835b072a0c8c6bf84bd29ca1a34347867d0c821adc2229805300e60043f586e92d4615842079803274e614c14d8ab930a22aeac29cbe117c6614638c876f2bfe245ca39440f897a1a3c3e7839529ca601c6bf98050dd21fac227839306b60c54346867d0fb2327c0d295ed2b922334469984d11362064284840f05362b14a7e8ac2881f2f9c2078a9aad471fac63f8ab50ac2069c2d488cd119e234c44d89011032103cb51444f8f9e0e4c1ad839506460c546bf84bd29ca1a343479849089e51041b994c09967234448586ed0e8a6134659584fb09a168a227d805300e6004c25844f0fd6143c376855d0c82613435b84450b455306c0298073096600c07694c102662aec14d8be2b007600c5aa444fb00a601c3f598013062612c287855d309a24642d181a7157e113c55e584d91a2233c48589010e8a1ef4a39584b95820a6c5f45801b0022fd2c24c5910f9e19f46408c8b18f231dc28786ed0fd60e1c38c87451222241c46a883b295a2dbc9d3944118f61dbc64657d1afa21692c23c4810a855f8627e97e109ed611603e823eaa9738446fd86ed1af14c3e9a283d1261d33ae6688cb919d65444aa59542b077150c0ca84fea4b30974c1d5179a4b245e2a9ac10f2a69610e3b6813530831e5c0df815cb07f1bbc097583d8dde4562c1dd251048e473ac1cc6e90dce3052c1bc76f067154d61d2871b2a694966123825d24b160d63748c10b0671ce49a24cbf997e116c2238cd0997f331c2248cbead2b5a542d1582d97ce111c5f25829b05260b2bdec9012f7960c637486e7192d60be0d287192e6d60b68e681fb243560ae10491dab05308241019164b04f4f8c26e57bd8fc61b9cbde539f847a092e9cf824aae931c0cba4552b8af254aabecd7d90e89609656b844915bd48ce1139232b0471c64b5e582188ee1ada9eec56d0cf21e749ee80c6b03f4154126903cb03b069c05780950ac6606e9d785a8b0331fac1b486790dd215843ce48158fd616aa213c093034602b43f186e930321d143a183d3084e205406358198126068c05689111036031abaec2b92eba605e011801d01813be62a285691df21c0c66c581595aa0a54552431382420c4ac09caad052e3012c08d81105420a545675811953e0a5c5fb580f98160a5c559580d8536115c63f580ba4a609f490f5809958e0a6c6435807956e2f7c14d8c76b00b2fcc565829b1915600e546829b16dd6006566829b191957263f586e92b915ffe08784eaa9f70d9ca7d55c98aca327c1b595c8a9f71ba4a7d57f9aff25cfabf9d7f316d15ff663982a116a15af61c396bca97f52fc2d457fb88da5fbabfcc2a7156d5fde14c82a5159d5fd6b948ac8afe72dfc1508a96afe32d241508cf0afdf115455f57ed954e0a945f357ebaeae0a8cbdf546b8fd631c2a1dd4790d56463ea1d946b231e4792a3cd47923a2430c1689186afa350843b857c798e20a845a74ba5af8e2e92be5d7d12e7d5da6bb482a32f95463e16882e5231d5fa664d86e919e95f9e14c82a515c55f9614c82a515a15c8e2339722afc75f8c152829f190d5f8e56f8299158d5de6bbc968eadaf1db4b6b5535aa6a109a439c87306715f8608d84a6a247448c1e89148afbf144c9a25519834a0d8ca8c57dd8a8214ec0a4947eafb71c5c27657d992022422bebc7ed0b555f563f685a2a8d750ec86351bda8d646f2b91c6232e4512f62e584bcafa75d940d057238a265c8abe6c7dd0fb20c4c1a581a0ae471fb4b9185aaaf7b159c3ce578d81ba06829c8d6ef0d5248ac13e925ea0b74e44833840920b55db630483b4aea3053c0a384a6ae9b23849d9968eae9704841885739a15e1aac84c5659acb220f2b0cc5110dce1d2a25ed02509792106b0c88409127043c44953afa75e031ab47c6092d1d5be60a182b906a94f3e9e795d0acb7141496355cd90ca0be2ae0d339081642baab7c0dd2f1951c69b6841b214950b695082cd22a936ce09a95751b65060e19181f482c75e4c2a0416182c2060c0b150158dd21f9441688311216247ca39879d0f7a5f4a44cc035271922462c897072b99201622293c4897b12f4ab7880503f6224412e939f04b65be481c48918f9e0e5444c8ac92ee61a64669880503f6082410385c70f9e22445bf97d107260d6c80a8cf11afe0c8c67b8caf285a1c64a3887430fc649e467c87ab06e632ec15b82ad0126415aa38c0af0cfa1f6448889072e72228c43280c505f2574421381072cb63392a16c6e12e9940563e78393034602bc33e87d908ae35fc1918cf7195e1fac1c38719285a33e41b98cbb02660ab4afc93ab10d6339445181172cb6109a448d7730d32334c2cb81fb0f9e19f49d39441197633e4be883850ede35fc1918cf7195e1f8c4484899900a5dcc34c87cf11320e54b9882a3054e2afc0fd8209040e171c3e78ab7202a1b842fc8d7f06465d5c55c8bdb07261fa438c837306b61d0cb9289112b0e23545638455193d405615382a3041207ec55f8ab72e62081c3e78d7f0646) (ReplayFast.packedGroup 6 0x5cecbbb8ab90a122ffc8eb890703f65f0a30fc6990d1e2b7463b8bf12fda2a6c5f585090c3d188624994628c3f2f8438c8387034e26143478bf10fd6164435f827b0cfa567c2d588d1119a538c485889b10765cbc3a28f110cc2188430f86e1107232144088beb2d1e5742491caa70fd6143c4918ac9193a32fc6574923954e33ac28787eb054e5cecbfc8ab92e5e1bb438c891112462354b9897d528821574b924ceb8a1e1fac54d973f17c232fe0d39798903b0fac46b881d018d32ae15397252e622afc4298ac48f732fc4bf68bf52ef62d523a5d14b0836402a3a3c74b0f721d1a653c7ab0e1132163ea87cf0fb2124c5ed84fb0dbe4ea40cd811b05160e4c19f82b498ff5da46644c778d1e1a4c34b816318ee31ec15389cb139a51b263dc939126e178263bc987131251b25ffc2a72e762b0c38b874897b7124c27b4addafea5f3c15397ee95af5e0c6784aa7aeae33da484d78119b521ce28583a5012641ea430d2592f3512f62859534881f0e9498d42eb8dce1e5a14ac0c103410a0637487eb309d089e3f586ed0ab65a520b1c4bd0d1e53946bf8281044e058c2134227a9ca60420b1c2eb0f9e0e542e383230726058c1b982b7097a1a3c2e2823d0502089c1508295081d1da6156871905ce218442f81890ed12186173885f10c221c4484833b0f6e1d0a207d441081d089e1ca85c706460e4c1b982b70b8a08f4a2094e506b60c5411394e5180a2fec5fc8b571226300437680ed012e15a4174978902c10bae25e868f050235fca728427050212f4a72868f30220a0417587cf072a171c191839302c60dcc15b84bd0d1e171411e94e5044f0a5414b8aa11546089c156923304ba098c8b8945720790bae14084bd29ca1a3cc088281097a1a3c346816328820bac15087cf072a171c191839302c60dcc15b84bd0d1e171411e94410502103e5688ad3055a2a3c0518097303d0baea728bff16ae2a743f584573039058e14084bd0d1e53946bf8427050212f4a72868f302212f4347840f050221cc1508295154e1f3c1ca83230d1a171c2e281bb0f9e0e4c1ad8395062a1f5433e975d15be2b545728ad115ae18a43f186e9070e1c642cb8743120e2424aff883b10c22b4c3b682eb274e2b74547979301da0d6456c823f010a15bc0b14aa78b6a2b7a439c281097a1a3ca729811097a1a3c140840f0f9e0e54191839329ca1a3433e8c7717b64e9cc07829706b61f8c1c48aa715422a8c2cb8719044e1dbc156887297b712f4140868f29ca603c14084bd081e31dc14b868f17b653943e7839506460e4c1ad83150d1a19f437498150fc60a5ca728aa715422a2c38c8679088e15b43ce891d123e242c4518745079e542a63bc68f17b61f3c1c9835b072a0c8ca72868d0cfa2ffc5fc8c0b0b2e1c643f186e918ee2d5c9d38bfb0ede57fc33c95ae98ef53945fe8bff153a539460586e90fc602bc0d1809108a64f725edd4e50b6a604a4e2c6ef01da133242cc7192e5e0ab4b9b8907030a1da64329682881f0a046bf84bd29ca1a3c2078427884e0a8414a8ae2884f302414b8ab0881f12f414094e50d1e103cc08829505421fac2d085910f9e0e54191868d0d1e19f4572982515a219e4c0c87192b92245c54795ff274e2b4a207c4bd05021f3c1ca832329ca1a3cc08868f301e1fac2c8868d0f9e19f42078297154e2a8433c981908921c6448b95c92bfe2a2c9d38aa2881f1fac2c8868d0d1e1f3c33e8bff17f2302c22498190e3219e448b95c92bfe2d5c9d38bfa874f1bb43748c56850312f434794e51afe601425e868f0d1a103c14094410f9e0e4c1b983a70ed2539421398068ed31f543e797490e06321c5be8cbf0f5a3be42ba8cea884f1f3c25e839506460e4c207828106e61a3c1d384270b8e0adc2e194e503e21da4653829b157a18a4c2586ed19de17e45ed81db15711da66438cc7195a32e466c862903b60ab437691f30bf247ba213d4e517de2f94489839d17d10e9ea728c7a850312f434794e51afe601425e94e50502109c5ef42818cfa12f4347868d29ca1f3c1ca83150646103c2e181f118f632ac5ee85c50bc60a6c14092790eb215bc3578abd15722afc56283f90c52076c1f5921085030e2467a8cc719a2271465697e9197e1f8c3148597016a1c640ed87431222241c45188592bfe20ecaa0950b05021da41d39460884f19f425e868f0d1a53943e78395062a0c8c2078c7b19562f745fa8be717de2f845f2982d0e324ffcc01842715352f765ee8c8718fe31e463b8c8d18fa165c1c387190fc61ba431492790e8615bc6424cab897a1a3ca728d7f081e31ec3848ca71956324c64d8ca117be60c46774cab897a1a3ca728d7f081e31ec6538709194632ac65e829b157a33be14d84bd0d1e170ca7287cf072a0c8c0f886291572076c91686af0eb132f65f4839d17c932ae663839d19b1329e640839d18f9328e3769742990b5b5c6424c7b8b6a113ec048bee881f12f434785c329ca1f3c1ca832303e20e4c1ad83151afe1a342e385c50faa19f4227840f28820dcc38182b70f5a15142ba83f9301631ec6458bf3025e32c466a8cbd19de076c15683eb23d931ee2d08cbf0fd631ec6498bdf191e2dc4314982e98f71fac2d08cbf0b2231ecc1185130b462344466890b1136230cc2886292e5e328c6539511195561465f3954317d9))))) (q (q (q (ReplayFast.packedGroup 6 0x19ccb91540d8c46463aa03d2f10d4e4bba2a0c5410a85501686482d123214f7636982b8a6870b3c87f45418a8212642c6525baefa1aac354936ca4b3199c121469b8b861a6a919cadd2b7d272636989c8a3db06d40d88274947728ec8f692330a1228d251dca3b14f548ce28991eca3df4c842039342947729a42838a3aa3db298c2858a388d37171434d518baf2a2e4a6f0c135026637828bac7171a9d40f633997189df319941fe4cf58da6516a63bc7cf18ee1a5c1c983950646049c73a8cf5051602dc6d587cf03a23be41ca4c77a04a07443ee87cf2f221a341c98395024e31dc01d903d22d20304a0351698fba431e03b8075034140f601d87dd00365014a4d4c77a04a0744bc886890f9e0e4c1ca812718ee3be6ba0824a99eb1f7414282872fa533bebb4978a98ef1f7463b9845281933ae00880130181339e02d83c499c30ab4aa44cbd98da141c62f4cb98fb25534659c613203512f622980af0979089e2878226995b144c65f4337aae20cda4e4c9c909b9328e37486e71735320e9d2879898f71db42ac813519dd31de333823c82b304cc37680ed05d25e240ac4bff84ba096c8074bdd834a04ccbeb93e7066d26ce1269174930b56e4adb48b7926a0a944d342a3ae7e0a8cbe5489fae625fca426d7eb2f8d20e6bfe82a3054a2aca305d7b92f39113eb3583e683a335fc0e8440f83b6574217cc60b0ca9074663b884d081e058c3e7867d072a1dac18a832303a20be42d089130b624f142b78445195a1a342da89850d5e2f7464189b3194660043f1844f0a162af414d8be4889f22dc41c889f30a10be63e7876b17fe0be4426840f0fb2113c4d985090c42320a17cc40f0f9e1dac1ca832317fe058c0e88315109a1f6422789b319461fac3108c83021e20e4468868d0fd631ec2078ca30e321a2c0f88cb30f721874b97890710ca0be40ed81fb156a60348e44c7b97ce31ec54d4cb3888a1abc2d588b7034e2a6a656c40f2ee521364268c7798ee33dc20794e5300921364268bff195a16d420794e519c214442828cc3130b16d4345868d130932b6207884d17fe5394a3485b50d16058c32b832303e207443dc8cbc994731e45f0829b157131ee0d384570b55213663d840f29ca60143e78395064631eca72868d081e19f46738cb328824e9c651850f190e33445f78cad193633d465c83890b2e1c640ed87e31099328e6598c7b0f9e0e542078689274e08f4a20870919465394345832303e2058c0e88cea996731ec67387cf07260d6c1ca8323062a5394207844f3006601c3f598490a1e157ca6094ad06e632ca426c76f1099339e20794e519c131ee63b840f0f9e322467b8cf119b6143c3f583950ed60c541918bf1195e32740ed87190dda1d14488890711aa2194a5695f916fe4e9c65d48df8b2e54443b988de9367058c344868b18f6103c4d98ce699072b0c5f5829b190533be0ae81bf837e51ca673c68b0d12103c0b18c7b19ce52da675d25b23b6489c0fd977499d30dcc6504493892613ea4d9c9b305362622673d6d31361338e2b5984099c3612c6404cbf8fc632fa66bc7e90dd219ccb908742997f069465f4cd582660d7ca264ca3b062328c6504ccfa95e1d1a65fc36b0aca1ba4c2685a691bf231446f4cab8c16194a642d5df06ca04ccad14c7f8c16194263bc69d17ff103c3e7876b2ee51a561db8bda8d231a543484ba5895a450a41cc90b10721b84ad5411f89f613dc08f83c495bb0e6c1cb84f6939306dc1cd86dd0bc1103e812840e938f271c4e485e0930b1f64b5148398e36043c3ea87d9116a538c41c492385c6476a445c2d12315187e44592d0881f1a3c34b869902c61f3c3ec861f079619546bf839507262e94191835b03a2248c4c2954d122649e49ff856f17fe103c6698cf719ca0e9456e440f8c4e22dc63b850b19aa56842074c77999e2de4674885319c12ffe1e58bf317d65d8456ec8f70a164c5a4c2c6990d1e187c0b18697079619546bf898495af2b5c679850719cd2b5e289850b19c526161e58aa72c6e2b5c23e88f72fbd248e0b187cf072a074419186970726187c1e58ba51afe1a3c32a86990fb2553449188b7130a142c2818cdc930b335c2888ce692470f2c5f48bf32ec223dc2889316921f436c0fd90c691ef188c3148bf0916f1f543ee87cf124a1ee68b482090f7120e627595490902204615586de8f7307ec91146618da21c2a30fc68f0d321f3c33e87d918ee31fc6bf8aa7072a0e4c191835b0c3e2b5c2d8866112264ffc310856f0f7232ac5648cd3195e33e45bf8ce519da165c05783870e321f8c3b681a3026a043ca4646618f9e0e4c347861f15ae16c43ac844502c60e540e88323062a35fc55386970ca619f43ec89090cc220e464e86ed194e22dc282881119c922dec15936e90730d6c6bf8aa7054e5cec3f497f915721bb438c8743121e23dc35686732e4a51043d5973123ca07ecac346618f9e16c422283150d1e1a643ec8bf12fda2a6cb9f8be10dda198428296bb10230f84aa646618e3202bc3f487d50cfa1f643a28911116e228c788842507460fa41f5954d17da2fac2b89793021e611c275461f82c61f3c1ca81d106460c543478d7f154e1a5c3298c770d321f6456e87eb12462424310861f0cc22b246578ce5034e14242d588d129c6242cae882032e5d19863f58315054e) (ReplayFast.packedGroup 6 0x1ba46e08dd917960ab4049884b2b450cde5e68ddb1b8604cc15683372be90e96347960130d651a4c16832f24f251141be87ff2bae162c347828d30d208949e8819b2abe51a42da98672c02618c2a289132a1e0d6c2cc86572d16183429584fd2a960e944398129227921ce5e68e31166a39044398e1a874b60fc6bd812f1666376470c8e2f1796568c1d2809305ca541483f4d7b8dd2328c6c48aef10e635eaaa5d54b307e35b43748df8b05b51143ff955f06fa51a42da92790b3215bc197982d0cad568e0d181332b46205ac33d867279161bec378a5d15121bb4504586fb07e296c37489f6a3a7474c9e8586d851e02ec0fa583f8dce60fac35d3c330c20ff2c34c26d01451b5636c86d50fbd244ea34868f0b321ffcc2c98650eae17e4b0989130e0d61963ff94e0aa1f1ffca8794e0b0c302dc147585d816e0902a87c5b530ba5114a34868f0ffe202c239950f30c9060e05d8182aa1f618c98f827b30c2479c01c85f704420c8c094937122b20f3c26183a12a1e21fc91793b303f65a3ac30c269279161763ff880b08e66184c2e85b0b0cf09a42fd9856b0c31ffc347880b08e651a4c30908f27866196110828d0646543ac31d68d0c1e339c03093d0b0c31a3cb288daaa79308749e4585f8c2207d2c2ed85d0ffe202c23a94690d1e6184c2f9857851a0a3c02c82170c22615c19281f4b0c317ec13a985fa786423a9d2c7e30ede205c9d28796b0bb5114347965130b705dc3b258598d9e1b343ef5857842e52e2c2ac757194d56263f3855d0dde1dbcac485a28e3f1c7c38e85e0b0a70d6ca225851862252d439396e491f71cb447d584f865251f2c26c7210eb5612e3909849876e50cc0cd8440b08f1fb40d3846d0b555ede7fd82d1202d45c6bdb917089e313c402f83c6b0831c8427e54d78be6231c36194d6823f170c2e3811f2fc2129c00e83c4a8470e5c02b80672845602ec058c3cb077185c3ef58339002575ac17c3a7304560b6a28968ab05703fc07d94d1034205046d758278c4a463ac12d5fb005a534402a8290b04704bc62a86ef18e9607e3118c1cb03b07ec10391fab03306cc1495815802e007c036535f8aa2120c9af40efa7b603bac09c50314b5603e2e78ce6b01b2adc64e82a717bd602e62a862318a560260d1836d012236cabfec66907f15eb61be943e83a718dc32081d291f70484aca93e529065eb2451c7d50f961ae2024c049016521ee3fc93c481f31fdc35d40f381f200140794527865e1c2a212c3eb0d061f9433985550eda1ab447d887b1146149c0c58424af7331bc2ac8b66af4b132c60f54018bda5002ba5c5f72f71124e392849297b71c945ed564b8be2592aa95c7792a5518863928620ae231cb4ba554838c365e92700c6652e2132f61bc9482914b165c4524c5baffa32f470485011c0130fe62d8c3e885f10bcb17541ba8365fce20997f2a0bb6024209841b20b96026961841520cd45ce1339172a8db1a641cc946d1df160163f585a6b00308041069222997b5ff42878cbcaffb37d46fc85091be15fe65328a7109062962bfac66507f109461288c1eafe71054201908ca8db0094a3657ef988a1184621531187b20f3c98857ed81020d2c06e8150afd70f3c1ec83d526215fa689e84c3095a4512bebc6130866406a904d303241207fc8d74c4bacca118462557d5840647e230ac61503e1215e331885712195f4e8d1906704a248eabe8c6290c4e38f2be7c7dd2b4e51fa60fd6690bee00e460f57cb8be64792be3c0cd096e529abe1c5eb26f15ee62f785e923c546fe8e78409237d512e360944aaf531b0c37a579d8d821bd2bcdc50b0a22294265ec5051bfd30fe6238c430a1230fa62dccbd0a16144c62d5799af3212b42609364af334dc425a9358aa6b06dca9a5723806e132ca2546dd8dba5c8abcbc5ef294d5e36bd4825d2132096cbd4578b84960742ac3c1a52b0d029600b8025014944fe25a913e978704d42a68bc29cb7038426e4de19bc2205c19e87731cb51b7e06b86deaf13327c9f388168a8305242a056378f9e1f64b1b5783892e1632431c86305d15e063f59796aefb15842d4577b8fd61424b93873c810f06540cd808702255dde332842b07f122563ee86670486225403e81a090f30e1438c8319055a23f443688792eeb5a0c0c4833a8f5b15d43d65515834e545299bc6e70a1e1574ac55089a112106499b576d88922532a8ac0930ac65452836c093089a41b2138c1b5036209c2bb4d3e32b59079602681e49907320c40b5761904e23a2baec44d1c455d5e35586a926f15d2616f913aae7f4b0439b92c4ae774afcc199348ae6b440c93182cd23295cc64808792aa6b54d401648ed91da19ea417c82f018d5c963f587170a125cd2b91c0e1094d4ebe9d785a48f1720ec3c58740ae430134bb656d78dd21bb459a56d386fa511ab5dc1a70fd611a4b9b56a38032009c04f540b8faa1f3ca0556958182569a77dc27d1df559ae23793c4ac6f553421793c48d2b1f6434a8690a6434d1c2049320ac4b4f8cb7384d8aba3005c012809ea08f40d413e9046ab7f0d845d555b980225892adbd64d057556be3ea87d9307556861e89646ab0f04ccbe85541a55e0f4496855358fba0364bc6550ba29e4774166929aa98308dc043548da5b6106c83254619d3a609a44ac08124b10f7644a83dca8b7)) (q (ReplayFast.packedGroup 6 0x1c963929570ab5f183c69b4f17832a066c78b85428e4b19342228e450e4a1f643ea84332be213ea392c117088a39141df83970c9a41ec2c884fb0fa61c946e3843f07e6178451b8d37088a391483d84fb0c9a0fcc1cb85912b5e3dea6e3c197086a150a326c5970b2616542c884450c9a371c7218e211c8a543c728d8091c05391627c84f703361f642204e058b2616442ca8e430fb2518a6e3ce45166f38142c985951b8e2cdc22f8dfc9c8b1934a3184450f9a4f12702c5950b261ff47228465166d371e2ca85930b2e59ac70e4d7b8fe64f1269bc3f11af51936a97864c96872d0c69b8e049687117c22e8b4294db1ff42c98a6d08ba34de2328b1694db164c702845f168519362c885930c9a380c34ac5910b266022326c5910b2629b42cb8e210b2a390c1cd907b088a543caca95651b8e34dcc118e330d2a11040cd80bd030650cc5a081f70f9a119472886b30c9a318c0ed84131e29608e2c88593088a2f04c118e5108ca2d02c11c5970b26164471085951c861a34c258e530dda3672c04c45f16815b0e0cd84feacff065c2a156638b2a164472396618b2a16442328b389b0b053c6c25621946e56be22f89549c5b100c7d04b2d965a11947164781ab5e10ea3bec77d0f021782b0ac2451195568e59c84651c8d376e2f98ddaaae316542c88dff08be2ce2ab5cb3f0dce2cf2a88c45d1ca152e604183fe9ef7183439285e09bb31fc435c43f188260fc2331c04327790fc620a83d717820fc425a8dc3115222f4a5c8fde87e30fc42f3c4031f4d0fc620883e91f9e179c7f48dd90a52175470c8ed3006e3dec7ef40738b2e164c039866307e1543e2cb85930b2a164472183b71c413d0636e8f4081f3165c2ca85911c3e3d7c34680f8aa0b1fe4c2654b98e6e16542c8851aa0f741eca47c41108263fa27bdc5950b22130439b8f7b074141ee20a8bc119d2178c77e907b1bb600dc20984031da63e9c85fc1731ae141ee2a285c50826100c6ec4f7bad86145277ec4131d3d390626582e501e538c626084c71fad386e2608fdc9c331344a474de389a259826edc4b51bb53786a8183a09bb70e84a818dc29bb33fa474f8fa7282a3f3a6e1c5930b2a1b042434dc187ae35ee1ea8fdc9ae300ecb0a4d6180f600b26adc079005933a61ea84131fbd326645f888e992b165c2ca962097a7164c2ca80cd09112f3606b802c97971c84a314bc188263fda251c52d094e128c392954c977f17dcb314baf8f1e17b433d4bada12a2e662e1952c90af06b442b4b47807e015477e4b458dee1bf4348458b810a59fa030c0610b15244e31f86350bc108a600a822890e7005c01280a0903b41ec1e890a4805f1ffc01794e08b17186c1e2433d865e51a219bcccd19261ba466541838e5213f2017c68f28d21664a2283370b6a619c93c973d0306092c40e82b30ea21ffc3b5802e85670d1c6f1402f8b3251a434794450b6a619c93c83372e7a060c125881d2c024e743ff858b30c6244ca8795fb083a0904199837106e60d141a391d32d1602ec32b85c9067a12ac2b782b3005e311cc1a8c488567092c9e1939d0a8a0acc97f8873025e35e45cb8aeb1ae21cd433c980890e706ecb8f9404856712ac9ce802fa5fe0acc0178d54856721cc1e78b4505662ffa5a2c25b209d21ce1e79183056642fa19ed39d2a960cf4094887316270f3c8de4873825e14441508aee867b608cc1785111829060e3ff85990d1e51a4a22833724f216d40c1833d0f461f7c3a8887311ae085c181892491af1a3c9e8985d051921ce3ff876b0839207605b808123a510762e685c50cad0cf60c19279288a0cdc34794690b6a16643ff838302de15cc8e980b7067a0a3420e8240867b085c141833c883b1ffc2e685c50cd61d443b58656830716643479469288a0cdc93c87592e7a16d4c3396010a8a1114489950f06b60dc41b9818327a20a3405493c3068e1d4440e887319d22adc5b88c95306215bc64c876d07d604d420e88d690e715143748b8310e62b3240ec545088a04bc56588731701060ea22859928d21af40c18345050606820c1c611042e1a3c0c1828e8b17162c19f8343051a0a3cb458217017659d22c5d53f1ef60fbc15b8023051a0bfc120866b0fbd0cde3ff876b066d0e96a9f82b6866f1a3ca3485b5066e171411a9856866f1ffcaeb944506fa1a3ca3485b52c02618c93c89130b320cdc35e8611074a162c40e81830341207630886bd0a5a14cc27c87df0ea20c0ca5c85c70e5d0e96a3486bd2bae557ca22837d24f216642b7833d04660a0c0d0815101a6569c26e433d8c220a3cc2b80bb289e07d418187de866f1a3c3ac960130d61ffcaeb94452abe0df4a3485b530ce49e42a284451226543c1ad93d1051a02a41129869074a171c31f83370ade0cf440e8da31ad22bec6c38ba7026a544420ec41d2be92076589881d15e62bb457495112ad6205a589cb9f172a2e643b68bca903b068c049884b1ac2356c3b6881c867b0cf43749577162621cc5df8bd317962eb2589cb4516522c4454c95112ad6378219ecbaf10e62d1c5898b2b0ee604d419e4baf975e2f545e08773179704f419ed5112ad60cf2439c1a3012621cc172882f02c121ceb8f9028866f49e42a28337073a552a19bc33715de5b5c5994337866e36446ae8b9b109704cc40b95712be90cde19182b7066e) (q (ReplayFast.packedGroup 6 0xab46e2838b061d061e07c82f90a8a1e941df856f0aee1be431087c1031a061c2ca85911c962f3c6ca8e4906d651cc48f8831082a057a1dfc0f905f21e943e583bf087e125c3fb8708892f16542c88e471c9638ac368967b0ce6125c2a1443f81f20be43d287f90e110efe07c82f90da21f34a314183ad86110207cc2f9088a201434a80f90da21b340c183bf1e2e13ea1dfc2f90da2163c702985883070be407c86d10d2a163c22298590866391207cc3bb088a0be407c85f928221e14530948f0d2a20142c885291c8a0edc40840f9888a1a5453083bf100a03e42c78591030629542488e45076e58821dfc39b07320e5c3c041838d220efc0c1877d0bc20fcc21f87770fbd2986a478695100a03e417c85930b22111471984cf0f6239123c2c78505f11ec61db8e508f0b17e46e04695900a16542c895a3088a1a3447c43b9838200d49eb438f923e20c4afa8b3881f311149e2838f01f21cc4255870905f10e3e1dd85950b220ee422282f9071e17e4a0895a2871f164c2c885950772390c17c80f90e6212ac1c786950a6215e45e787790cb60d546ee8d9506be104c7b846a588263b4a34ac5930b22165472187790f610e3e17c87ab291d03e61dc84ab05f21b843e085930b1e06340c387bb0b2a16444028e4314c629847af80f9179e3654076838f06b6338c7258779168a1bdc37e87ab0d2a5f7221cc58d2bd10e3e40285950772164407c8bcf1b2a03b47af85931c8612ac17c858f071e3ad4b1d84390b2616442ca8e431b8a213c79a82ad1bba149e0a7878506a910e63919495022a1b4cb72814f1b0a4fec21b81a0871f0dac72586f70dfa149c1c740f9900a0ee47af80f907eb0cbc1c840f98b22165440283b91ebe0be4255858f0b26390c5318a610d4a0fd41ad80f90e1a5984723868d30b103e617c85950b2211142fc843901f2391c3548b21896e3f3a1fac5930b22165472181451ebe0be42c784450da21294a3f870d292a036c2e285f901f2391c1fa878506aa0d64ab48375017e6112352c779168a1bf4a95869587e64fbc3ef443985f216542c884450bf203e472386a91da63dc4b1d81751f9e12cc7f443f58b2a16446ee8d951b8a0adc1568f490d4a3d2a1dcc4450772066c1fa8439278a164c2c88b411ca613f422f8e0289fb1c84a19443987ea0ee40cd84ab05f2164c2c884450e62201421c8e03076e2caca59943288730fd4402869487eb0ee421c84fd164211143bb83f508752cae2fc83e6965310447eb4b21887211141dc84fd0eee3912408cc7f16311dde3e984ef1b8d13f60cd858f088a1f7c27e8435077513f627f8535087510e61dc819b0fb210e427e464d955a119463545e78bf21c121dcc2f90772179c3ec864d0da2518a326c7d909565f8421983ba8bcf0ee42228441076e164c22293d316850ee622283b9087e127620984979fbe12b425d8fcf0a523fa21dcc44507720eec1fac529291d0eee20985e687731f6472284fb08663c5a17cc2f9088a4f14222864d05f20fd41dc87fd0b2e0eec70b846516410eee2cb8bc105f21fe43f983b90ffa125c23283ba892f38a43738e2687772cac3738b28877311141dc83f105f219341dd856f2f0d0fc63e787cd30910eee222907b0c9a0ee43e68add077e0be43fe87f90ca20eea1dfc5cf0ba60efc0c143bba0f60be43fe864d0fe611145e083f107721f3c3fc83bb1a6e3fc41fbd6711bf50eee3bb843b076e0efc3288e1a87730be42ca83b907761fe43fe8e4d08ca2cf21ddc445278a0be21dcc2f9088a4f145e083bb05f216543fe87f307710eee17c864d088a0eec1fac56f0b5d0eee17c84450b2a4f143fe8b2c87731cc4373956b08ca393a17cc2f907720eec5e083f107c6386a1ddc44507ee2f0432683b90eee0be421d843d0fb21a340cd94332cc50ee61fb82f90c9a41ec2ca8591088a125c24e8397076e0eec1dc8a611c561df426b84dd1b8e15142ba857701ca392c5e7881107ea16442ca8a6125fd20462ca859114c2061c6c2843f1bba1f6434888111909127624b83f70c9a16542c884451c8a38ac24e83f52d2d127622282f907ee16442ca8e4509ba1274b4c95a2893b16542c88a6114c602f497f449787ee193483d858f0b2a1644222839b1c4612745308e2b0932125c348843b07ea14dc294955909c1388e1cd83f705f219341f8907b0b2a16441db83b914c238ac24b85e107e60f8c716449d893a124452a818297b71f3c21d4149829200b251bc5950b22165ca4e8e1e8eef130425a84c71f8a14a47eb472588ca388a1fbc5970b22291452185951c3e0be432683f120f61c9424884dd007a0fdc1f184131fe11c965e083f10b2e164470a8e1b2e5a165c2c88e150b2a387c08b8bc10b2a16442cb8e1f308238943768d8087ef12445ed957f09f21f4c3948195023a17841fb854285f3165c2c882f91bd6192c2c8859705f237acad7901b05f3193483d8bc10b1e16442228725073655c4248849d05f228dc6fa8691030613bc1df877d0bc21f7c58c877718ff119470347778b1e16443bb87f71c161b9c70441838d2210ec22083f30336060c2f042f985f2192e1ea83cd1f050be669b9571077e1c94277864d073641ec2c782f918fe192c32b82212de1192e3fb864b0fbe60543be4c7f8ca2573c32a42f98f9e1a3417c8c7f04421d7aaf8c60f2c3d) (ReplayFast.packedGroup 6 0x130496e40a78422029a78bcefd22ba080c8d04efd84126072777d2db040647f2767d1a10e6e469275ad34505d2485a74cc27900f209ca6a6c26b1a993a2619a965f045d39661038e538bee3962728d4832752281c9f894cc9c9f083410391d69c9b06942a685a8884b112c2124815834e2052725c1150c8d391ea5280f286271cb41894e2d8a521b72714c35b06de0df45ae804f16d921663118858900b4b7c40290689c4f181cb484e25899e34da711c27d180d386e334852f07fd385e21480609c0b162c50383fa801f013400788551655377603f842d07f5371e2e785c70ca1371629797fc9b8307d4a3d8059051d36ce214972a9b035c044744d6188520f1269bc6d119d314a42534c7f859e0b8417290ee979b2f3416682df24fd2f3688f82c722012f06391984e974b0dac374879c968b04cc1b2815e968715646d943f58ff60fd259ed76927e1124e2e284928263004c01d803f02612cdea2e8706965b14a49d64b2b84fa5aca594c27d045929b62e785c70cad0cee2ce954486730df49db42f3855a234446694e310e20cec19c8189044a0bcc0ec828c94c320ac0974a55844a0ce251bc4e12d561372457c383072503de2dc80f690f300f45e648598a261fb423388588dcb1b94338879290eb22bc467486986de5112431c457193d217e3bd94469063118ca8a481186fa5202403c5c30b9e1c32402c25724791ec61b0804e8f4b60e461047918f2242cc209909a8f23105420d93528f0b1054a074781882a106c9a747779d125b52392c41305cd1c060cd812a8df717bc2f485f326f11be62f497ca8de3144409746cd882a106c8e746cb895a130485046a58826424a34fc5cd0b8a194a34bc5d10b92194a325c5d30b96194a301c5cd0b8a1942206c1b53031101613381a883c7201c0f142f588525cb2174c6070c590b9e48a8415082242b20d4c1a9229612dc9ac41a989862e920c8c5130fd618a418d81db2e5e5cdc48381852b9906366bf83950ffe196209cc1911dde1f4409c821b072904e60d48feb027206340c88eef2852171437884051f3d06363e881911dde3b3c0d4413985ea02ccb708fb905ce064477782f50b0e00dc05989030bd20e8443f813900923fbc0c682e91f3e3fcc795840d1fd504e62cd859f027201bc1fd8f9f05d310247f5413983223bbc17a8587006e04e40d588032dda01347c441918bee00e40d481910b36167c17a80b30f22240c9c6883f10125b84316869d2dfe0ba217ac5990b3e0bd41f2847685eb167c0d4859b05d30ba4a138f9e85d3100c7dc41a983523a62173c4ab05ce5bac7f742e789823f620d4c41b1fd5064612e8fea827303340658138831b1b0c36081399e8e5b247e54137819a12e49ca410988ee00bc23c40f1acb24e32027c319055a1c643b787e30dd2192c42f8907122e0ba4173901f0e861e5c3ca8035035212fc2f2810910ea577c19d8339031606240c681370272197c129968310f221a44368603032218a40ff80f1103e208445e85610a2e170440186cb09ca013a0c8c035271a2114a2c80f082131ba43b787e3055a0c6432589170f2a1e5c2a28719120e1d0c2f2861d10be0ba480f82e7006a0394a7182f52d0607fc30381070322042443c867d0d3e1a9434b86b3865604aa34bd2790d2d1a9625f85650a2603c4bb0862c8d2f31ac330c7ff0d69192e43288712ee9127615695df01da218c43a44978aca0694ac5443f828a15cc0be43bd8e4213da0c3c6970fbd03e6222875901f105362b893ca81f303e424b972d01f2165c2c985911c42165470f814d0e4253f42cb859101f2165470f814d0e42164c710843f28c6127c0c382f9807a04120c3c5910b2e03e470a843f177a360407686a4829b16542c8859701f2387c0c382f9029a0ef40ca870b0da21b3427d43bd829a061c17c86610c96125c2ca85910b2e03e470f8e15030e164c7108a4514860ef43be849d0a85053607c85970b26164471085951c3e111424894630f9a1f6459286b30e4905260a681488d2b00ec6b0464b8b22165c07c8ce91bd5125e2cb859101f2125c3258dea8b5f1c843fd8762892f164407c8597030e165470f844507ce28dc08b954d00d661043e687d90d72194a21fc4970b9e10fa24bc4970b2e164407c8187148a290c2ca8e1f05f2178436886cd28c5163e1bd93b6892f164407c85970b263884a4785790aee061c17c84938baa1c3221fc5970b2203e417c85931c42523c2bc81870aee1c321f8c07f07f90eee0a2817a871f4efc1d641878776171407c941f082a3bf20c1d5750f2d03e607c87cd0306061c1dd948f0a52518a0c1c5950b220fc407c96611c8e1fc407c83f10b2a16441c781832cc2391c3fb870705f10e3e1f8818701f20be43e0818d0b2a1644a4784110f4a392c21f87010aee39246ca8bcf06d60e3ca39443f87e216542c881870776127471543f1900203e21dfc2190cb1061e07c85930b2a164422281871c860efc1f88e02877f061c07c85930b221ffca884187966e111407c83f114d9060e07c88010b22061c2c9844501f21f343e782f90da2165472187b10305061e17c86d101f21f2c3e685950b22061caf4853f2c9206541df843f09f62ca47158bcf0ad212b47e4443f888a061c2d743bf888a16bc17c86fb0da61f342ca85910926392c5e78d951bba15b41b58f451ede)))) (q (q (ReplayFast.packedGroup 6 0x132c9b841e1a14e12b484f40079d6a104c3c28eb50d5636040f085e902aa0f2c02b839705ce45b4303862d11c2239c9d98887082a40a46ad917b04fa001c2018411074247148ef84ad0d2a01ec8ea85d92d550b9e3c28eb50d5636042f4815507c20f2c01c8f47082a0e842018411095612b426184c11a6e181c3c688e9108e4e3440782591ede2ffc83982e7007a5a9a7b7cd5b24ba58448744d37a42648a49108d37245d3d1e4448881108e20249fe880f0c5a181c81c8d5b23d53ad66c081e10f0a17a40aa83e107c60f2c75a91cf243a00e43038f6f0c5a5a449cb8f891112211c9fe938d1e8e5ce27c4c5e90742130c09491389edf0f848e780390bd20f2c47388e9110e211c7b7938d1e8f356c4304eb58bd205541f083cb0d4e3ad48b286070c5a23849dd93b31dde45dc6ad971c9d6b1a9c2f4825d00724e342048417108a20fc4438809074218b425584ad0982181c90a921f241e34dc90c4d8183c21e142f4815507c20f8c1e5925b1b024d1c8e48eb504ba00e4b3e4d8187c60f8492d81e10f0a17a40aa83cb0826476491280390c0e18b46c088e9214e211c6ad9179271907860f084130f0a0f847c48f47242e1cfc39b91f719d2487a7a3cf890f0a0784353839700ae06c401f802d0bd20f840aa83cb0c0e18b44708f4727764ecc7778f9f0e7e1cdc2618fb921ca494cb5b92369f730f846ad808528353e7e1f08f9e9f131e140f086a70bd205541f083cb0c6623849dd93b31f12485c7778f9fa496356c3524eef849a3bba7c4c78503c21a9c0aa85e9079618cc7a384ab11c24ecc9dd839700ae06c401f802d07c212b426184bb1f123e7c03c96cb247e3ee477790e52c2249327dcd0d72c2248627cfd41b0836245471290909f131e140f086a702aa17a41e586331e8e130425d84c3095623849d993bb07c24d3490f913b2d524bcc1308eef24a6356c3c84f4791ce221c47093b303c20e5c02b81b1007e00b43c285e902aa0f841e5841b074210247a3940f2106001c042827d20853d1e1cb8057036200fc016869500f2483c922827d000d07861cb8057036200fc01687850bd205541f083e30796078490e93470c0e3d1c7c4862f11c2239c9dd93b3110e3dbc34a8079264e49446a8827d25e2001cb6583a109824d4a7c4c73f0e6e4e5c67493529e8f1e141f081e1243a181c9a3839700ae06c401f802d0bd20f8c35b8155079618b447388871ede01e4bad8f4724a21cfc13e92c30436301a7b7c5e9213200cc20583a1264e0b9c25584ad09824d0469b93529e8f1e140aa83e103c2487430385e9079618b447093bb072e015c0d8803f005a0f8c35b869500f25d6c99392511aa209f49788c071a865b2c10d876083c30e5c02b81b103c2105481c86950806484a0f0c7850d560e5c02b81b1007e00b41f083e30d6e055420a81e10d2a01e4bad86ab0806492413e8f4683c317a41e586070c5a239c44388e12766429ca0d82e7010a01fc824828b04fa301c003821b0742419c25584ad03c2427c71690549b0336043c64f4780d6301a6adc1b500ae0e5c01d8d5a9ddf09f432f9489001208b2674c21b2c091e161f083e30f020f8c3c285f702aa0f841e58057072e00ec7b7802d036a33a401c83a11112211c9c6824704ba497a674c1b519d20a342ee85cb28da3d1a674c4ab0bba172c0da81b91e8e33a412e8413268a5bbc26184c1136244dc777935099d312ac9b684ad09764d8467493729edf01ec7a3cf470826100c99c4f47a69e10249924eefac6a09ca711c16327611e1602b83970f0a06c401f802d1c465344148828b046631da711c3e1072e015c0d8803f005a388c04280792835388e1f183e11c4605549c886b71dde3cae03597729ddf01ac54e8d7f0eb242545fb8c09180a17f423693510dd25eb460547818f023cac8574e23872e015c0d8803f005a0f841f186b702aa388c0358eef1e571e0420990969ddf01e4bad8c0708265bba711c6b7269e01ac9158aaf018a42bc03c975b1c46497a3c2c3e107c6473420991e282ab0f841f181553052104c2ddc5bb040608248b645bba3c607ec915415587c63cac1f081f90796500c84a82450bc617f40aa820d04061e1490e921f23ee485c35381290e6e435c01b83a11102220c40488ef0c5616ec5d792012a0e503a3c2c155040608340fc90950bfa178c1f18f2b07c20f2c355841323fa48bc91281290e6e437401b83a1110a220447988090c5616f437982e3240e541c3c2903882ab0f8c1f081552456104c90d415583f242542fe85e328060f8c79581b107c20f2c02b839704023bbc9a79351258204a489b8037074221fc44293bb11e63dbc977940105c6102499f8f471c8e4c9407081550d2a425a7b7d50704d2425c595924e9ddf08047b7841307c604a47774f6f83f242542fe85c50bc60f8c79581b10796015c1cb841322aa4de401b83a110fe229c20a8403082242bc99c937300f61a54b5583ff01924d8428f93949e5707e484a85fd1f123cac9169227041a130c8ff812921bd3cae10082031e5604a47b74f8989823e7c1008203000604a47c44f9fa98e488c106812923f13e2626084cb22913dbe8ab84c326dd3d7e2c685890a5213722a0c5410b113d267a4820903f648427a4d1c30406458a7a3d351226e4a3c2f994da9e8b080c8134f35a57e104c9694f2ba5a2) (q (ReplayFast.packedGroup 6 0x19820a7c007029e5dcc3ff839316b60dcc1b8805700da31dc35c803b0cc2183cb968db32c3e203c21881bd2f2616248444b5b800e053cbb987ff072a0c54a418e2918ee015c036803f0076004c11d8661049618743078a9b17ca2f8440787192d762fba459c6d5094d0d26bc9834928a1203eb00901a8a670dd4a6f414f80ae001c036803f0076053c1bd8278829f001ca418e292f5a015c036801500261f5c0a7880f19d60dbc5ad88b3034631bc6058c3b185a30844008389053e02b409982ad063231cc9d59279196658042998c6099d74edca228a059ede31aa459c007029e203c02b806d002a004c3eb8a05186a2fec4009469053e22cc93c8cb32c025a94299c3c519d606f430b81510a661f7a502c007029e203ca418e2900ae01b401d803f04f20d6c80f8a05009e2fdc14f9097183938a608a8323062342441884a0580ae001c036814f101e407c6148bf928d20a7c84b88b2901f5eb45598aad153e5114a34836f06462a8c3d88aa0829f001c02b806d203e5eb41d1814f154a41ec2338445155e32cc502414f800e015c036901f2f5a00ec3eb83a3212e38a4234814f19d610c4407509799661982849c43119d5407e01d841d2125053e0d38e290a260f7440a8c732f42307446888b5203e2da4af6882b18ca053c61b4e29988a0a7c5fe4b5b96b238a45ad507b954a2acc54f8a8b105641ec5518aaf06de4eda849c03f04f20dbc09850918c2e1cb4b0f5083864652d20c8c7190321407e0de81a1203e317283dc1a507b941560a594c087bb1fb4311851307b941265af882b185d410e5ae8b6d0f622d6a814cc2f0f623122813d349099644d280fc1072fb536862b281a51b413c5e335834704853bf677e916b1e2d3d1680f81fb1e89407e81b820920253fae29a84de99671a346594f6f955a0a7c6024295a18e0a526c0c5f71edd356e368870c954f453486282cf21f121364268aa699071c8caf348b98fde1d8a436c7e70aca320a1f4cac92e5233c21e4c413080647120aacde51df23faa003c06b07d236041e483e107c60f2c0948d5b02aa21b46bf88b907d2001c6c083c907c20f8c35b815517e209d411888b3864622ca7dcc5c52c79356e30d8d5b1b0122e60038d811f72015c1cb803b024e22e401691692ca122e66c082291172186c6adc3231ce922e66c0812907d2001c1e483e107c60f2c0aa886d2abe0c8c1f083e30d6e35fc459d7ad1a6d21b6ba5976b24b65d7c2618f6e87d30f241f0824507d22184bc682291ab50fa603580071b020f843ac8323275205546f283e9054a5c4a1f4c00707c20f8c35b81551bca5992003c3e307c21adc003806b2f21001e1f083e3000e496c1e4976b1b02407c0aa974b07963dbc26181292ebd001e6c0901f000e055418a83e307c21adc1d1806b0252301c5578759064635fc60e8c6b185631c43f587192052409c1f48c4d076e317408784ed117222cc43689072ee255221f4c68708ae567c1f49320a0531fac0d380ad0746143c2848c5318ba12541db84d9189a151434384572b39409e8a584132269407e10a94829fdf102495a4feba7860a327ecc06b29053f2e16c84c31ca53ee60d98029000d1bf63b187ef0e191bde37b86fd0bc136060358d809f3f0dec1c64f6f80723dba7c4cda508c62bda7b7d52507413d1e8eb873923b53ad6ba3936c9c97594493e4d8187c21d641f186b700ae0e5c7258155000e00540118029071a35fc089839502561f343fa8daf01fa51f43848eb506de227c6c08c2b155e31c46358c73183a314c0d183192f2936066c0958d15613ad635b8d371b022ac40978b6b18ea31b461c8e6388da20aa725ce4b1ca31f341ca4e4b872a015c30d943529060e5c3e787f51ca2004c01180b70e1e0e3472597a30341394603480570c3650d49d4948303660e5c016811929de04aa1e4c06b079200fc1f083e30d6e015c84a94030b8617f43b0838d102209a41b783950f9a1f3c7288155051a398c6c08aa89ca30e5ca418e4b1ca21c3c06a812a9cc70554a3e8d369b03496c9cb873f2b661cec354935098bf60ac09543c98436500c10d83c906464ea2219d5570986130488f43c9879209bc13584330d575c2c14643c98d560f223c2cde527851aae10d832327521e121e4c0570436049c094843307c2281c84a85c30b8a171c1e483232abe4ea415b80070516008c0cb86ab01c5239e05b808303411a6e9c594068867086c2199094893f125426e44338436520c003802302aa33a401f81b107c20f8c35b8057072e170c2e394352ee6044c0948d7f06461e1434d8c5f0726541c1b7837d086634dc24f925b09de1374bf488e698bf1adc01187cd0f961fd41c583531a6e317c1db969509f534de60e8c73186e31c43d88c2a98bf1d6492d8aa918be142461a8c1b18de1ec46144c5f98060a7c5554aa998120a7c55848e98a1e140462f48e798020a7c554469b81ba0adc1b783930f960d5a24fcd7f06461cba219c5c3286a00a401180150d6e0e5c089849f101e398ca2787df0866506a24fc5c3286a171c2e283c90d3613ec3ef849f0f0d1e1610d90950b8a170ca01826b04d20f8402b9435000e00a40118015072e044c1c987cd0f9e1e14121814703420304407c43528351e160118291285602fc27d86ab893e1004a0d45d984d25d02173c2e7229613048ac42e78986) (ReplayFast.packedGroup 6 0xdf44988945127a258c26f894f0dde1274191894089bf15bc42989528847108c498852112b6137c2d1833912c5168e2d1955f128a20ac49e45a3a1de5db226fc52112b61ffc21180270bae006449c809d09be09041ca94e12792092a26fc52112b6137c46793b7084624c4290895b0ffe0dcc4b18c9f088a202a26fc423126224e42d1839b073236144a981350a8a1dd426f45218a4235fc4af45a386ce24f2290c7ed0a8a108c49881a521de253422a85a911aa1a0c2cb8397073614844a283850b4624e43b888dd0e321c5c4a095ad12a11dc63b797ad12c5168e29089450fda15142118931034a43bc4a684550b52233c3ba80972a311486211893121de253422a955f12720e6c1cc8d8512a604d43f68545034a16a44678775127a15141b384df812e1dc2211d0ef129a165c2a285db0056108c4a0838709be257c3f587190a42256c34184550b46233441d87670ee625141b896f88b471fac2d1850912911dce1cc839b0ece1dccb3b89528a431ffca2093a7072614844b149358b1e4e9c46b44dfab9e172400c93bd0ff6009c2eb95d7274e0e4c49c824102ee092a211c423283a257a211c93d072e0e6cad689510e2e14243f59563126a43bc4a6831d19d6256c22a86252da2168a180c30109be33ac4a089a71afe257c38c84df005e255c3f590ef129a165c2ed802b072e0e64a2091ff1262254c2a693b706b65d641b9893d128a0ab4b5e928308464a224d3c4df0ffe0e4c4b18d7f12be137c01789570ffe176c01585c900320e641cd835b0a423614aaf93a712a64714498893d05721c1c9d881a50dd231ec8f082cd253d14861ad8941128a013c49e44df9afe137c29088b780d61a5a290c95f09be256c290862500d624d2290c95f0a4222dc93c8956916f253c2ed85c9073622dc9ae84b50e164dd2290c95b0fd243bc4a686830b2e0e6c93c895709ae1b842908949a1d22542290c3990736142438b85211fb65b648cf895289bf43bc26f895f2c7e49e44ad89490c462534228895708fa5f7a45bc55f0a8e24c484d895289bf008400c95cf00d90c0690b94410602573c9008a448603137c84d85db0042009c2eb85d1116e1a3c3ff858f274e0c0245bd09b21de0e5c1cd88b706f6575caaf94450fc21f343fd921f1332269c4d7899f132e268c4d58597015e1a0c527876d070a04f40d388cd11aa23744068717020e13fc4ce521fa1360e6423d82a714e22924aed8a78916f22dc90f82a11399487e15388b7916e2622900c5db0b920e6c38384d689bf29141c685db0b920e641cd95c70e0e137c0b89088a1330dfca40430184821e1c46b8301051e07d40cb819f240129165229098a437538410b88d6a133009c00c80a113b52916a20815306f6425ca22858f213643bc1cc847b148a42649a5921988124c8a90bc0270032027c4ed519f8ece14ea436c36510d946368f0918d058a467a90ac2a1116d483e0158021004e175c2e888d7048205440fa8d0d033e066c1ca9201860653528ffc39907365a1a522c463089a29128fcc76f1b4147ae3fa8373072547168e285590aca29ba8e2c97b0a9625e28bcc093168945de2569084a2d703b43778ce2a2d30224c0d51638126606a8aec57321351e661b28798a1df1a641cb8399017e110a56ec72115b943a61cb839b2cdd43961cd850d0a22140c53d8bcb14c542b6346843aa1370514ac050998ace153c53a50978f6625d24edc39921111ece9db87b3032e511452b814514a60e5c1cc89db087a576c51f49db94b21ecc0cb894f288a0e5c1cc847b053e276a849c0bf0f6942469c9839293b71ed44ed47b38bb617243d9870d14ba560452993b70aaa29641fa867330de4dda3d9c5db0b920fd438587b29e2f0ca4a8d4e29a752379269bc117062a04aa090d71f2f3d001e0908007275233ae3ff814f86460e52003c121000e053c6f2972d29c21ff4c104535aa4e3794b524121800e04841eecd7f0cb10c4e35497888243001c0a78f4519d61f5c02b83a30242379478b96a5078a58bc0cb819b0b9e185c1468d55002a00ec01e8e2904620aec18982310b9e170c6bf97ad1a6e1c1c29a880108fa4e14a1d83dc8a6b173cbd682310b9a061c3c384fb0a5614d48444e29800e1f5c02b814f1e2e065c6aa803d007600546f2962f051a0f1430b85cf016e3d146bf8e29057242440c382b3072542462e785c310021fd423e93850e0e5e34a3c8bde87bb0f7460d412180ae001c036803d2a4e4ea4090804aa0f75774bf743dd953e3074608812f034e0f7280fcf6f05c22f327b7cf6f21960b2c85c4f6f85920b8c8c94f45807e543278bcde52c5e0a426d9c7df0a6a22ca675c00719d6549c9d4812100ae01b401e804a99d7053c00387d700ae3794b178291032e355401d8f4508f236ca0c6d1ab0406457a0a7c00700ae520c036814f031a5dcc6bf901f19d52b5614e8ad49967144c6c5418d800e32cc0c686609b671054c144ceb807e00ec5adcf45084f106c2dd418d800e0634003972d2c02183cb0f8cb3029e015c036803f0076004ca4184271afe38a43ff93b7083a1ae41ad823f088a10a4849824b037a04b4844816f16b62ad45638ab91596064455e4b5b8536322c6438b6f101f1fac4184427807e00ec00987d704f209d478b8751203d053e6bf8057000e01b40a78aa9084e31c45f98cb3203e))) (q (ReplayFast.packedGroup 6 0x27f4a8f857d05e627da457c463034e4eba056c0af015a27d487789d28cef218c43581730cee0e6445782df225a10248a548af90c621ac0bb839925d2102497c42f38bb61724255870d05e521de17082df229921ae0138019013e218e1cc85218a424cca429d26d059e4b52056c0ad12791dc619482b88ecf04a41c6468580560064b5346778732470420491d88a43102429045df809e08fa2bfc04f13b1148620d908689ff13743d584d889bf17dc9c64423a76a0e821b6c7d30f961d7a180c37b07e9079630481e485e70e6c89e82afa29a12dc9ad41e1872e0e64856415f872e0e643468473087504b6191810f067e0e32083c99b14b2189452d409d8ae247fa027c3010846013c083812d013a057c50181e1054e26420f0c42302be280c2a294412b9e2824097871903c20a944da41e18fca43bc4fa86830b2e557cc1989f113fa57fc466943c82bf108c2a283990736057c0f082af2abe0dec7cf94412bae0c543e587cf0ff659dc1798dcb135d0bce17987b11b96265a179ca8114f628acabb943d06c20bca1b4c37121210abe0f090ef004e00641cc847b0142506a0f0c42321de176c2e48027003215cc2be857f30661c3405082af06d2297452c8675012a07821b4c2af07320da454286ef0cf25c621b4c67707365e62157c39b139e27344df81938ce65e620afc2ed0b92176c01582b90846057c0dd819306f63e7caeb87fb02525104383828198fe2f320c9c2a71399057e01082ed0ba207e40fa85db00560ae40af817302ee172400c81f9277a176c01380a12bae51043fd86970e0e3dbc0c6415f83f2172400c93bd0732048204ec423025a25fc04e82a712cd053e094918e813b0cac211812d12fe43bc4b9845912da15142e480270bae00640a7898323d6204412093b112d20274125414fa8d225ec1cd83952b9e0e343e6898106b60c64140850928c625da096c2ed025a053ca728966829f1ffc2eb858f274e5bc446b921b0bbd04b63ff80210bae17440fc81f5126a00842e881f903ea4f44017842321de25cc4b6897b08ae00bc4bd93b706b65bc418a819b0a8a35fc4c0812d0502260cbd684de825b0e5c1cd850909f225da083c04f0602108c2a285c9004e175c00c8107025a053c0c9817706e20dec12093b10496057a150c30303e9064e2e4801903264ec40af83230bb6172450d89ef06d20fd419587071432264c37481bb235d064e2ed802b2abe0e4c15d81930ff660cc2c782af05420c8c50a42af86462842150d43d119e24041918a1b141628643b7836128e5064e08789ee82bf0c8c4db414f9f3e172400c93b10bb600ac01385d7071a05dc1b882410576092c08789b6825b176c01585c900320e5c1cd896f12da56b4ab183232de225dc9de8967025a557c15d810e825b25fc4c18397073625a40dd86752376475427291d8820f1fd4a20814f12dd013e180877102be557c21190ef009e02bc5268a1d1afe041c4fa87b11495013e0af955f084615140278107834615142ed802b1afe0aec083810f1432286c4f78a0b0fc61ba43b783650126060a087c323022a3944187410780560e641cd812d026a04cc5118a0b0a860c8c08a93e8809f43bc083955f07320e6c1c3804f025a04d40998a23145a28742a18d7f0ece1f2c4f88a2b06d61f8c38c947306321ba448e8917121620ec3a186830c3a53845144107872e0e6c2ca85972cde2902027d55f034643bc15088d91afe064c083810f055e13fc6bf836d06ca148402789f510c627f2290ca7b10c6292a157c397073613e451041938bb617243838387101a064c414886b10ee0abc51689f106d651340ae8a1f01ca528a157c2af14122a2418c9784855f24841c390ef04f61dbc1b28b45102e577c15682af13ea04bc3f187190f3224b447e868512550a861c3955f0346204c083810f09fe35fc15089f914421ec453444ffa1d229aa1b6cd7f021e041ca22835b054227e4510804f14d10a861cb839b09f1057e21181a321de176c2e485d70ba20e5c1cd815f137a273c2cb80af0542558c4db83872a62271c22b8c9f119a0db44068107021e1dac4e087cd09fd0db61cc839b026a04cc4e18d8513710a86211815f0a8a024c4c490ef137a02bc4e781a30bb617242eb85d1054e273401789c708ae1f9cc0d415f884643bc0af802f0a420db415089a286db15141b682a113310db604881a308ae0a841cc839b135e0db464f88cf0eea2d1462c89971b0a267a290d4e502bf108c2a290ef10a60a94048815307320e6c5248a85089a0db40af8a711b0a14845148a790ede3684126978882bf068c09a815f0eea233c527953114f1214e90a84228ee7054c2c4477182a60c0401380192f5a02743b885c9004e175c00c93b123d6090412547718846054c26f87f50ed6273415389888b471fd41ca44dfade21fd42eb84df23d6486a26fc7f5004e175c1cc839b07260dcc3d18241241e59fc686449d86fa51120f0c399211a0e6c0f08a5307d628fa211c42312ae200401790ef129a172401385d70032511424e893909be24c49d381770b45137e49c94450b92009c2eb801902a6027426f896306e6168e12093b10495137e00c8153127251141ad895b0bb600ac2e487890cea137c4a7893d020a1c34076983c8a432004457449d8846255ca22835b28d20c54017895b100243bc4a695d72abe) (q (ReplayFast.packedGroup 6 0x1b2c34b809121d2027405a824f0a46176c2e4868501220fd2365c5db0b921cc42848a570d0b04040af45238122027487480b5049e160429185050a12295a291c091013a43a405a824f0b021a12127c97b0a12148a05ac0b5049e547c4ba85050a470fd44c0424f816a0e641cd824f130629748ae85030a0a29d451e8a8909061fe4b358a4d07d6421420d8106849f02d41cc86cb0a0a142c4ba8a3322ba16d4529941b049e11bc29146cb816a176c2e483f514b61c1436584ad307e2032291c39b07d628fc52484830ce6102c84f424f87320e6c08386732ff2106c8424107872e0e641cd8106816b15f42bd856f016a25e2083d32b09ca4c2a05ac9830eda16541cc83f51302142c38b87e312e216d44bf867328365fcc237893112e602bc34183eb2a523e94a9b409d8ee20274282850b0a4602d4519857b049e28f41b589f2816b027404880b5020d177e45b83e6849f02740488106816b148c3b8809d0a1614143988091016a093c049893c816b054c1b5804f28921d64222846f016a176c01585c90032041438583230572407a05ac5450af615bc4f68963149a29d40d181350169148e3b8809d0a1214140a9809114ae148c28f943f0b11057e38394a2813b1dc48748091013a298c28787eb14a2298c0d281530a8a0e641cd815b14d616246c28a21190a0d94aef876f0bbd056e4a8857514be04d42a283991062024c231815b13f20b7c090409d87320e6c0af8a6b0fe602742bd8a5f14a25e6c51a966b12a2290404983eb22ed057e4a8815f14ca227614f804f13bd057e44e809302be29041cb906d20d611d41e78a34913b0dac4fc480d87320e6c205932c8d970e6c36547718122013c1fa89e9276e2a0414f895e8d0b1a1434bc3f514b51a1628083888bbf21c4072891729461b843cb424f804e175c1cd85df09ca408c60f8245049e013c11f90448bbf009c2eb8397203a307c12782450bbe4102291c399073629bc6c28575144a29f41b28107820e102c1cb839b20d6139483744e787ea29a21c4c3f514f5041e1cb839907364b8427292e6816b0fac1c495430d0e02d444e88a5118a139c29140b187d6505a048d0e9012224842ed802b0b9220343428a51020e296c34b870d128202c427482e512891a5e3d487ab124220340838a5b14a2176c0158697128a0ae419487230ebd1a5e490880d020e296c52880910d0a176c015839902420b9416d80b10ee2416a083c921101a2944048868507321cc4bcd85091466295c083986f0f52547c04e966b12ea294c4a78a3f0242024c1f582e52009041e2da85c90bb61c2c1cd806b0d2e041c4ad84e526c520362ed85c9101a1cc447e94a30f561c1a47ec80d01220e6426a817511fa25dc284850b12f625c42bd85b5130625fc374903c91fb024426a880d11fa04a42ed802b05720e6449a873b2096102c93349358bb600ac15c9273128a0c6450748fd805603941ad85db07320e6c191810f05765d6447e8a6b1b0a297c63d81a312a120364068129101a528c3d585db0b9224761978706901b02442ed802b07320e6c49a880d05720aec6c288fd14d2320c3918f1709aa57942c448fd872e253447e891d12a62524205905905b2400a4a4c3970732448416c92ac923b0e6c272891d12920e641cd82d92012102c895494d87320e6c4a6895b09ca4cb420590a092b70e5c1cc930d081642024a6c397073225344a982db255a102c82c4953872e0e648d8840b203925361cd84e5123a0b6c4a4d0230836475248ec39907364adc205905e901b02441cb839b1272247427484d5128a0b6c4064945872e0e6c94984e5250924e66bf8a68926b02441ad85450bb617240ba857d0aee1604a5187070dc224d448e8a6b14c6297c3f38f170eda283c3cb891710e256641b88a20926b176c0158940923b0e5c1cd80b109d20b64406d26509ca49aa274c39707364624272918281630e5c1cd90f709ca43c2048c9210a8a24e448e8175012243a44fc409186b6176c0158399073624d44b682b9057636144fd80910a16141c09789fd015b0ca439195e4812313a409a859501ca24f40d180ad02ba20a4058880d09ce0242274c389009e274a048c397073641e404891b48163230c2ca84e509d202c249ac129126a0e5c4a284e52306499494280390e76512a4a2c39b2312396493540918122307a49ac39707320f3c49a491d9272248448e49398bb600ac2e487ab11fa1c1c49c89419e2e0ae249cc5db0b920e641cd870715ba27e449c84e520a2102c9434939872e0e6449ad2810816413a490c4ab005600641cd89212d4e5fa2490c4ab0bb61724b7a419983321f7a48ed4a313ed23f626a86848cbb17dc32e430d8e460c32457c2f3048a172400c93b085e70e6417980890a41153e0a1835085e70bcc2e480190a9e4ef22bfc20d2fa9153e2a7806b05e6086c4dd838d04221724a2f8269208e15fa2a7c2f30436087c1cb881d0a9e22bc46bd2e307a24bda457c2f30b92517a435d30f079a0f5c98b4863a36e0f448eb43878b2a164c247431f870e0c7a3d9c161034620ba2a7c35b07190bce1cc886b10c60bcc2a7932f08124da22a7d09b0736153c2a4855b0cee294a2a7d09b0a9e49e453e855514dd153e00c80270142426c1cd951f070229bc2a787b30cef040426c42f390c60224435854502e619dc49e80ad115e) (ReplayFast.packedGroup 6 0xab485c82db21d905762ef89eb2c0e278c2b185df13d6581c4f181a50dc2274405289d7026606dc0d881b302ba20b441494e310e20cbc5e095e713aa1c84acc89dd13c233842ba82db2319177e6bf89e70dd22742052c1b7036a02d44b585dd0b96274405294bd06a627ac3e5836b0722177c094891d0cef06dc0d88bcd235d177e4e886e9065e279a052c1b7036a02d41b789b1036206d4052824a8bb71a4c14945d7865e1c220bdc57d02f517463ce87b70f3517263f5972e8b4f2ac45558509155915ee30882192915154ea5d8f608a7b181c2f581ff0c5d071601b81c48a0300dc06681c5838a0e82157d13d2fd20aba275c0190efe1e0c48944e98aa615ac2af8e5489cf06942b1846322c509c6ae8827089af150c29e87790b19103e2f983a085e71fdcb13409184da0aca013c2ad17b900862af8cd48033008401380190122091405082f287371f9c2d3439986e20e421cbc3230fea0dcc1c8418989d60624a7f4389a11e5c62127c3850fd2093a179c8af2739093e34188de83c318a418d96ba83270c541ca41718bd2149430294d882bf42dc87082cf21d502d61b8854e813b0d94a61409180420bca015d731119d00868748d7f004202441cd802b09ae13642ed85c90e0e013e3fa94f080570274282804f0122139a010c04f013a0084015801914f602d452d81050325013e04e80210122176c2e4839b0a0214246bf8a5b1302135c26c80e5025e1c1c8ff8a73009e056e1ad943e809f2f0c41694e30fea1dac02789e90bb600ac4d594cf020e286408a832306165d64a404107862e103a04ec02101220e641cd8977013a294426b84d90dc203944fc80b514c6069408386ff14d615943f3836b3086297c6c28a212dce3214a4a82ad141d041e0108977013a294405a8a63034a0e6c04884d913f2039426b85db0b9229a43838a3b0fd647fc52f81350a9a041ca5f83672f5a2702083c4450712078434b40b58736024426b85db0b925784b038706813b024404e927914c50086048839b02b6041c0108a5126f6041c0ad80912bc2008405a806b14c6426c52f8a510a8e057c507899d13f20c5c0948091073612b4964415f80d6093a010c0912bc2056c84d81530042057c280850314de27f451c848300d605c4127cbc1009e533a0b8c9a301220e6c508831702e204a49644171873604a49cc402181220e6c78b937b012257840ad81530bb600ac01085c90ba2006452b9097141a141c519806b03ea266c0b883790702287c15d89f7277a26fc15681bb09d105c60ad80912bc2295c2838a332136294c12781710fce152c04883970c920f9c4a7844508e2069c51f80af22d2276a0b8c15b0122426c52995e114ae093c2a58507146601ac4cd8153212e17241cc8a592ae619cc914832f28be477c0fe92d6820f056c04881070bae05c40c984e7a4f2295a0c9c5d70122176c2e4839b0a0a5fa453d94930e0905c60ad85d70122426c2ed85c907361c2c0b8850514f629cca498a8930de4d7a0b8c15302bf425c0b889da82b702441cd8676820f29a404885db0b920e6c2bd8a512f36298c51a94930b6a29ac38281928123041c0ad809121d21dc46bf8a7b0a0a295c013801902be027a1c4c3970bbd056e0ad90e90ee214241c48d7f15010e2687487710a12139c6bf810721d21dc44ab850912bd041e083815b8122009c00c809f02ee4eda083c0270122006404f81070ee643a43b880910bb617241cd81730afa547c38288052fd228ca083c80d0ee643a43b880910bb617240138019072e0e641cd809f02a605cc2be951f0e0a5fa452c8a5d0ce6041c1f5815b071120363b990e90ee202440138019013e15f48ae8a730a0a294a402c50b30251dce04880270032027c0bb83f48ee31dc4b5180908ee31dc4048817714c61dcc1fa815e8ee70fd42bd4771812205dca22415f8bb617240b9858102bd1b2e26084ad25991a5e4a8845714811a160bc8195832a04aa2ebc5010a12296a2bdca510a1e29a205aca5121ca28d2048cd7f0122172400c93bd016a1684874806b147502d605a80910b920064a9893bc816b02d48748a62812302d4048452384f209d41b7824289cf0a7c0278d7f13d102d605a83970736041c205909f09ca41fa05ac41b081202d21c4ca3f0afa25ca05ac39707320e6c83b84e52109024687480b514c602445288389073a28d21c4c5b514ca22744a8415bacd611bc5ed40b58122294404ec50f1271024604885db0b9202741ad80b51afe29a40ad838912ee05d40af438994c629ac3f1839907361dcc6c28a21026620c44a8415b94d61f8c1ad85450afa15bc4bb8a5f0eda04d44a881a30126060c37489f8816b0d6c2a280270bae0e641cd87ab0b0215ec2ba84dd12ee298c52f80e5034a04d409097f3297e1fac0278a6906e60df44fc824313820cbc16782c1100902761fa8a69013a29ac2bd80b50fd6298a04ec3f5013a25dc04882ab0f1229a42ed85c9073227e4383836b0dd2413420592ec816b02744bb857b02b6298a04ec38907ea176c2e486848123176c2e4809121d2027405a89770712139c1fa868489cf0e241fa8a5114d6176c2e4839b14d21c14bcd850f146a298c2da8193832629921c4c5812a3e2944531850f09cd093e53e850114b902d604890e9013a02d412785010a0a0e22127c5230122027487480b5049e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25646bf895d014a06dc0d8844700d604a4a068946888f08840eec1bb1afe172c2e981dd2d3601ac32841dd836206cc0ee8932829f06dc0d88625029d06ee2238029053e06ec50944479afe007c014829f052e29fc4e5837d06de2a0c3d88a26814b007c01485dd0b960294224829f052e111c4e54449803e00a42ee85cb12b20a6449b844786fa35fc38340a59afe005c346801f0bba172c38380a50f4e11c435a876b12e90cb618c885882bb15dc1ff40a58bba172c6ec8706802f05740528017065a057400b844702ba005c226845f0b6a28ba223c44d08c6290a196c44d148d0c860d1856d22f105764a580a512b2005c224844712aa16d44a340a58d2e005e00b815d0642250c19680a512c200a449d81bb127e1ec44ae95cf053a24ca052c0a5126d0cb614c8028864300a414f801682bb005c014815d053e00a414c893682bb0dbc00f4017802e0cb40ae40178642005a196c017003e0dec190c7ff0ed6177a00bc01f0052256400b897d052e0dec4e54017802e29dc4ac801f00520a5c4e5837d06de2a0c500882b144d005e014801712b22644541829b28d2262c4d2832d0642289c53f8a130f6228024c5c01f00520dbc4c54991802e256401480a513170a5c4e54017a9ca005a4c4c3cf20f91c362fc870c9307017cb0e49818c8a18ec2f0423f810a19b411f430386061cba4bfd1af05a246024bdc0bd005925e60d39336816b1dbc05a42718aee09c24bbc21d286125d62e985cb0cad07de3e887cf03424e0c08a81132ca207da4b9c56f0b6118ce308821907ca1952318c6330b6e18c2309c61330750ed6304804d04fa0ed49e0968e8033006462f46f780321bda4b8c0192b0521e600c88788d2b006434a477d80321df24b7c0191ef5052600c814892db0064c12496b8032553a38fc0190e3d25a600c982a83a700640e94967803254d2043c019010d1a4600c869092cb0064b20470f80321c3a4b1c0191b5d257e00c92fe92b70064aac4957803253224a9c019296d254600c946e929f0064a1b411980320462089c0190225047600c811c805b006401645e1803217824a6d7e72f8124f649e939a92934f0c70297f530c12516bdb902a92830a1413a978a927b096c12e90b28ddf1bbc2ae87968f3b171c3ce4021834a0082058c5550161078638c81e092730d6c80f4725888a1c923d6c7790f5924d601c8bbe89bf00e426f46f98bee1be2498c7ff101524861088bac812301e4048491d81f23b02489c0f91f7523f607c8fb691bf03e479d48c581f23d6245bc0f91e4922be07c8ee6914b03e4745489d81f23ef2448c0f91f2921ce07c8fae905b03e47e0482981f23df2406c0f91f65201600c827b005253420acc31902b11e762e789c88f3758dc65c4773848a33ba151c24505451dc63f196188ed309b4bd7401fa87e007a382c7e7112119de07c8f6884e3051472b401f9b96007a05ac13322d5007e2ef82710bba06dc0d885cb07ea06ec3258707003e26b44d4898f0dd202d483a81290ced007e2e585dd0e0e06dc0d8870520ea007c0948a87304e2a0a00fc029036e06c40d990750252407c90486e918fe007c50b470580520a7450045dfad8e00a222ac38d028a04a40be41bb836e06cc841401f83b6457a00bc01f002e06ea05ac1b7036a0d841b58995016a2592138c7ff2bae09c2206c1173081074686482c3232100a60e88029081a177c3b4847a83a300a43b981d108aa1e6c22b876912b10746382802903a257ec812893283a31dcc3828029036e06cc0da95fb29ee0a2c3e787d5032e0d643b889a5132a0e4c4c781d12bae0df44b2882b13591dc63b880288f3710340d981b529ee291a3b9c5df00521c144d08771a04a57ea3b4c1b3036a53da382c029036606d4a7b8029081a1c143b4845512b2115c5234769836607e40d898291afe192a382c5df14ee0a9c4aa44558bbe00a4206870508aa2552382c5df00521034236845914851bae8c3919b0586430a22ac45512951b8e8fe92db03fe468a34bc44b08ca252a206c0bf0d3210320e8c2a503a1177e01481b52bf6177cae881b10d2d177e3e785b1036206d42ef8697849647b40e845df836206d4b198872861b26cc8d641bb8b6a01b20aed5d123d902961be81b1036a09ca014c1b7036600a484189d4805335fc0ae80a513ae06dc0d881b513ce00a44e882ad0f620c64931923122fe27ac1be81bb24e107763258efc8377094c4d8402993ce057401480a513ae06dc0d881b3062a0cac4e8898b055a1ec44f581dd13ca0ce44d881bb0ed2080c8ad41dd814a275c4f387b113d60ab44c5815d005206dc34e86250c961da493d81bb06fa26c2014c02902bb02944eb89d106be0d840ae89ea805327440ee89eb0dd2279c19789d103ba27ac37489e7005225ac37080a513ae06dc0d881b3061a41d44ea837b055a26c4b7889e50cea49c416d919083bb00a40aed44112d500a62ef89eb0fea0e5401485df13d6274405289d7036e0c8c19589d513160ab40ae81bb13620df40948c7e82bb06dc0d88129217100a601489e70bbe27ac4e886eb0dc602944eb81b7036206cc0da80e501ce0b9407582d105ba46048b8915b22fe0df4191832b136227540ee898a805306dc0d889d100520b9416882dd065e45fa014c9d102a602944eb81b7005206c40d9801702ba04141978bc113aa) (ReplayFast.packedGroup 6 0x6beb868267035e04a476541af8842099c0d782172e1a167c28c885913223b5c75485bf095e5cb40eb8ebb1d5a013430484dd0a7a00e4bb395ca88435c3409482671d96085c2cf89910b7e1394b968eba84cf06bc10b859f01ca217422382672e5a137421084e51f260b947714421842e06bc42e84b10b3216742cf8e131c5614f46f883e52d82108229ec59d0b3238acb868513065e38ba210c2170841099e13387dd0fa214f422286bb00d616642cf93848a7b085c2cc859f00d65afc23e842084cf099c223c2171fca0b94776426784ce1f4410b87db0eb603940d784dd134910867e182e51dd1099e10b873302e25c340cf81f912c239c402a8ed4842f05c4b86876302725c243d5821704ce108429e84470166012448185cb1dd63bb425b80370bd20e8443f8881277e20244c98ee32d9e170c32d45cb99d25c3229ec19304ce14f4b86442184ce05c43b181390f565c340c9842107b202cc223853d99d23b6a210c2672e1a33a47764267884202cc13383cb07a20f644ba42678842012405981ff0b9606e410b876302725c241338fc7096e252c6c042678842012405981ff0bd6172c10b803502e21d8c09c87ab2e12130c1d08d8110fe222444093bf108e202429e87310c5e3c342e196cf132a099c74889931d0918be2108049016607fc2e581931cf2592c7a64421842e00d40b8876302721eacb8697090326167c3ab85f930aa111c38384ab1e7e3d0c21086bf0bee0884b968a6d128e0f2cb2a45cb933605c210bc1710ec604e43d58fa32e1a064c2df84471d5d05c6b8685cb0c5e05c416f8e6882e3085c2e58049016618bc0ff8171035e3dac4d38f6d1ee612c41ec825d1b0118be0b8862f1de5196e7868731133118be0b882171dda172c02481af1dd602cc1ec85e90c5e00dc25883a110fe4efc4c98ee30b3e1674b5283e108263ba22e5c1710cb6172c776465b8f5e05c449d865b0956167cb9681af12ee00d416f8f6b1ece0f3c4c985f7084525de7758ee31de60f3c4c985ef006e108a3d7d70d02e224ec78081d70f5e3b6249dc2170ec604e432d84d50956167cb96970d02e206bc0c98ea91d963aec7638eaf079e00e42fb83a110fe4efc4c981d71d59196e10b85f92e1a1d5c0b881930cb63c040948eae8b97085c3b181390b9613547b682df1d95172e2fc970d0eae064c32d8f42842f05c410b8ef70b963dda499c4ad1b01172e16f85191dad085e10b81711dbe0b944d3421782e20b8417185191d51075e10b86111d7d06be3b1813909025c24b7d899082e305c40d7970d19d2106c7fc41af82e25c342cf821b19d2425475285c51ff2507c4bb4171a812161c17185cb1d0206bc78f81ad02e106be021970d0fba067c13593b128ae171410782911a9905c6a04858705c6075c2cd859d2e1a26840d796af2812161c1718f6b09721b04059821b212a170c0b896cf1ecd172ea04858705c6106c7b941d78cbe3dca0d7c1931e6e0b8c7574193832606bc16582c9058e075c4998edd2812161a0ebced71dee172c0eb493399d204a4754462f8ec604e42cc859b0b0e16fcb7184d5285e39b20d7c2ab032624ec16881af1ea23c046748f76835f24ec784893b059a03941558763027226ac05981af10b25c2402489331dd612c44d18ee30ec604e4b848eeb09621eac481859d0b3e5b3cb5285c30b9e0f2c01b85e907421c1c4408731101218bc0fc800693470f4c4d141af927626ac059890305a2032c0d787dd033e086c67485d9212a541c1478f330b863a944908071006e5b3c78d8f9304fa080c02681e29357502416680e505561d8c09c88590f561d5c2fc8707133639b41108a6d07ca1054774499b8ec604e43d585990b3605dc2c4493b8556064c3b18139134e24ec75985bf1352216475497090f5661543ab85f91d963b1c2558707007217dc155859f04425cb4536899b079626aa4d4d4090b7d24ee0c9893b135204a4a048edc8b973d942e58ef6935737840ce49a9859e1d8c09c8fa303265bca49dc76302723e8c0c981d7025224ec7b249a79d6e064c0948f50934b16642ce895d0aa623a64748c6c934713944c996292c1526862e581d6933f240cb40499dad9a10024cdcebb059a3ce24ccc2030c5d152e2a58b64932f00dc72349959fa23e3c4c9c4e5258d26462cd859d10b25abc42e8ec6931f17d416797a893171b043618eeb2d923b6a4bec2d129ad25de2048fac92eb1f5c7c24961840602ca4aec5990b3a154c62a4959adc63a424aac50b1c55252e74a825b1dd9251e79f84e51e71250e01d965700d924fe00d806c92770b3c76e41938fa2064a49bc32f025524ce7a182cd1dd921767ea82e51dd521663998ed71d520b3c75747338e663d3c1668ef68ec71d8c20b84071f511d8e2cd859f284e105c20c8ea08e37143ca56469786521c8c5e087630c2254b2325c52f1fd5177e38d97fe8bbb501417293428ba7020469c45cb8bf625da226c6c30bda1e3c32f86f511fe4eec42e8e88889302e405e895e888f17e43ab8f0c83bb4fcc6c240a58ac215546ce4017802e24ec052829b00510296052802903ba0a7c00b94e51401077600b893a814b263c00bc1dd302a029400b84710d1a1ae43ff80a483bb539405241bba03241a4167904a829f0b9487640a5814a06ec4ac8d7f12ba077422389330c96053a223c1dd0376)) (q (ReplayFast.packedGroup 6 0xa0c23e938510c119a633481de93bf1cfc9ce49dd88c62c9a3aac2cd24e1098e5ff8ffb04c643223a7c74f0eaa077a4edd3f32cdd276640e825b10c5275e4eb89d916660a9471e49d993b20a94b828d8c93b35b5c57749d7b07e275c5a982a51cc1275e376983f1b5a0a9457d44f582c60a42124cdcb04920914a01405f80be13d24eac07d0181274e1ec92a693a30f3c1ec92e4939f01aca0149cda786506a2c2d47f03510a8630c82a089af135c2c2425f82260682124c25f11d209224e4c01d12d90c360cb817c84b305b40d0424984b2092418649c79352430a4e1c4c30389097e12f825984b20974123924304b623a483949c1a5560b94881498b93164bca130d56518950926124826122f526fe0938762937b049c0d045d380fa174a4ddc2dd235d26e63b180a0936f25ac0d049b581aa00b20c1c1350eda060a4d9c0171363044c09549afaa9a25624d6c7cd0fb21ae24d5c2ed03c926a616c82dd23a1269e2fa80352d59269608e84f89347326428a49a1917e14524cfc62f025d266e01189709333020c03f86528def1c6437b4995a33607ec8fb49918402081c8b2498b85ca445a4c1c2e525f525fe2ce82b892ef51f45e0860d0cad05463bc815092eb6044c03496989d6077a317c62f0a26142c6ca49618ffe167a4aecaa705ca0b3494c495b92b60b6416090f492b7441c166926892b32b5c6658cc30a12331a4a7c5990059252e0a58147828e00b238ec75f0e3a0ae227ac4f52aa9249602081230ec6249404f81650a7922e6988930e8fdf549ca158fd88e471cc4c1f850f0aba4daa37bc1db06364f3a34bc11503411a4e19487230fde22e43af863b0c8a193c37b82eb0d261a5a4a3c1bd00ce25aa140c28112fe42f249dc96f2465249600b87630082258c04f41718ad605c2481c1170255017602e8059034123a601d82452e2d071e2fb81c691cf17cca7648c78996231ca29840e91671354b0844c7916612cc2639144916744fc8a9485d8102068242cc76f06ca125a413c14306e205e23efc2e52f490a161429258809301244c146138092184a2e9c0490ba50e9602483a48fbb0124473429580920a523edc0491b651f5e02488b28033012400c41878092061a3e8c04912d11ebe02491d28ec7012486346d580921b523a8c04930b11aee0248d548cb70124b4e465380924faa2dfc0492471167e024968a8b3b0124a9f459b809255a22ccc0492b4d161e024895a8a7b0124a4d45198092521a258c04912490fae024875085d701244a7425180924f5210bc04927d9034602480d083bf01243ef41a1809206820cfc8e918a905c63f182ea827304cc3b7818281670cac84c40498092104c20a8ea108065b6c7d44049809202cc1e5819e816701240b881df1f6a0f9405985e904a23f1cbe3876302723b2cb7185871d2a3bb40b9821684a301243b181392df63b2c3b181392e125b247f281af1e85077e024819fadee3ed2024c04904a2077c0cf84e51f62077c1e7876302725c24b7d96c91f863cf40d78ec280931f743e880490d6a5bfa024c76302720124b7d85bf016617a40ef83cf0961012602483eb016617a40ef819f09ca0f3c0b8876302723bac01c821702a605cc2df84c31c8d085e0b88763027216642cd8585014612ac1228c1e8093077c0cf84e50ec604e402485bf2dc65bec748404983be0f3c0cf84e507d6196c02480b302e2149444288f3042e146477b87370a7914660ef97030a490126059876302725c2402485191dd50fae05981df033e13943b181390b0e130c29288891102209c40483eb2e12012467496931eb90fae2c384c3006e02cc0b887d10fb61d6c1f58fd52d9252447a743eb82e2583a10bc76302723a44b8496c91d4a4e1c73c41df87d602cc1ec85e903be16747bf82170a323b8cb7f85870d3a00dc1d0888110125a4c4cf8f5519d23e4a2cec3eb0166077c2f483d90fae0f8432985191dd212c42c3451982e207fc72943eb8b3e5cb47bf82518b3e0f942cc8476842f1d8c09c8217095a14620cfc7af079e1aec1f58859033e09441f28ec3096217bc7df4251879e05c42ce8d6e833f0f3c35d83eb02e216740cf8d6f025201ac1f28f5b1f2e1cec7f996db1f8653e41284859816621642df96e30252217439f819e90bb3d5cb6d8e7c90b317a448183cf02e2130c29294a714ce21fa3d7c3cf02e216743ed8d6f00d62bc460b82a71b2e0bcc32480b304060122399c0550432363a128c1710ca63ba474682511e4d1aee0b8859d0b3e35f232dc7630272085c256970912b1194e3b18139042e12b4b848fb087d705c42ce859b07d6364a317cd730a1235ba2e5c5071c5d14f64c597228a335c247c044b182e21d8c09c97c71f625c24b648fc3035e3cf2257c83f1012591a223c50f0a0a3652210cd8b0a123622133c5c70ca5085e3b181390986130476b84ad2df63f520d7c5f32e1d067e0b8812e832709aca2b4171832606bc0b8970d0fba067c10d94090bb25b7c738828f1731064e13381d9033e1f7414881af042e05c4b8687d10b3216743ed821b28121764059875b03261ad4101827d180e30246028c030d4e14247f04193ae1a06bc4d0821703261f442ce87db0b363ca478e96af0436502426e80b30eb6080c4ae4267ae1a06bc4d08217032616742cd82671e9e5abca4c4267ae1a06bc4d084cb1351) (q (ReplayFast.packedGroup 6 0x13d627a8e0a8cd7175433589f3847e077a337c9530cdd27c65d58bb90f622ea24f6cbb71c2220ac6e949e39c222edc5308dd293c3020412145cb8a1a144c2e549c98b1a14ac26e49c7912a09d23ebc5990fad26a6b96840c86770cec0ef49958da2038a1a1c343056d264604183fa930b26444ca471b8fd61bb4667871a92d31d44b09493d927a25a4663851119e525a6286850f19950a5e3e9829692cf1a5cab794b492cb14640f8493d998233742898cd88f5f15843d7486b894a0aba428c14929711ebe2b68b668e3f5fac435449582361252305c967005a16644b246038e3e25a22a3c54717a90d16068859909b9095e0bb95168497044c01680d102550926be9824904ae45ca124d01904a640fa11fc60d0e5d08ee0978cb31ad907ae4e389a905b644ea0c3c535299502463068611030e0244a7b412d848a0924096860b047635fc34f823f0c06092c3278c772f22005c0f583450f52068403e80bb0482257c1b989e0868b180c11f939d0c1608ec1228d7f109a04b44c283950e761fd4a74893c83d70914124812d0c1608ec6bf869f047e180c125864f0cb231dcbc88017068a0c8c3d481a103d601f41204345872a04acaea8069022204541a24603825a182c11d8d7f0d3e091463b9791049259444288603064600ec2bd876905191ea60cd86bd0521182e1228c770ffe1ae409683e50c1608ec0968245049208fc4f1824b0ffe0e546bf802f083a193c3d780bf1391182e4f1823f048a35fc63b87ff0d7204b4124823b19d6092c305896103be0f9420e8a6d308a193c3d449e3825a091463b87ff0d720f9411d8249048a26ce01d976f0d75253601d806c8c9f0204bb14603807626ca1a2d85f12e108ee096823b068a08646f243458c0608fc1a2812d0c9e5394aec89e2868b54c41a24603848a31dc11d8017025a0924b2888510456019c089434584765394096823f068a091463b823b29ca04b41248219007601ac14686030ed10d1610c806b1bca278a11fc24526ae04b211dd5311afe04b4122935729ca092463b823b049608fc0358603129a278cc228345088606f4af8423ba9ca08ea4efc7eb2962574a4e4c477162a5e32277c4ef03bd19be33785e0892b125427c4783af0616223bfc7830efe26024b7c59f283125b62fd9428929b04b41228603273d23a62f985f70bde479a383c5f90ea21c1a41cc4c322a51ed63a886d509b91ea60de872e8ebf1f643e7875e852f19bc4b7412d852e04b412282b32ee512c663b86b4852f0a5c12282b398ee198214bcd7f025a09143d4894d06561dac3e687f509621ed41089439052e0accb6e83190dd217f4bdd47b5865626144ef95b48c1719ac30547a9825a08ee12482450076005c4a6832b0ed61fd425882b30dd208ec18c8297022a1d8c42889b084bb03644bf424d8bfa1d8211dc249048a08ec12696cb04ba48ec12391a284bb0974be2423ba78e01e41b8823a8ee734c468c8d330f623442305c3470479154e36a947e89eb373c6dc84f51ae50a5ebf2829689635ecc152829915c90acebfb978e8547429439c90a8852f2c0c14b8d1484c701241e3419f8aa6067a12dc05d03dd058e3d187a8825b091463b8245025a058ca01828f016e09146d5824a84730a341478059139105ee02c81f4825b058c122800718ee19840bd812d0646043ca3a9469072a1f34a3e82830d2e1ed404080dd12da01a401d803f13c505ee1228c77002219840b1800702f601b43b9803b007e096a0bdc2451afe31dc008866102c6001c13d8029049201a4426940304720dc4a20896b054651d441c86e911d2278449e810102f63ee412083e7016e27b211cc2451afe31dc72581630cc2227c426806904f600a412495b5054607ac1c187f5072a0e949ce812702521cdc131893d01da1e8430584b12eca0a444b880b701c6090424a85cd056507ae1518d7f048a21340348c77002209ec014824906e60cfc11c8345107227844b681130dd2257c071893d0256133c1c58b370b8607aa008c01b002127be8d2917f05a242ea4f4d3ff08f51d568d18755221d276600383e6939314640fa4163a9ca058a263c4c9098d1ca626384cb2951004600889c886770cec39485e08317062c273495d8e320c64bc0488b954e257444591da84b727644eb825b13130f644c449d787b20f3c8dc499b899642a245cc1a712f21ef4add44f58f62382224dcb3515de2ccc57f87b1161107ae13d802904720d1c01681df01c6125424d872e82c709140f5816309e9093691e824d25bd13d601f82111c460a320b1c1eb04f600a41248245133651a44f48de5007e13d49d88163033602dc05d85c30bfa0dccae783950f9a01ac1e2847d270a1acc43c895f09f622e462d89d7269127b63da847a93d756cc75a49e9842207aa4cdc99b03d5279e021971693371764124416384f600a49d885c502c6266c12044f5807e084427a93b093cb1664a3f47a98f52077a4a3d0610e6e4192430c40b22611cae807840920090ace01181110566038c0ef86d50e5d1c9e30983c48a6b1cac39385e083d709ec0148249048a0cac111946903d607a4035886113ca51a44f1824b04f600a412482450ed6019c3fa825f070651d44a385350f69097e13d802904720d1412f49e580765dbc0fb876a93c711f49c2978c93c31c244eb893c93bb11844ee4861817e) (ReplayFast.packedGroup 6 0x281c0308951301e0a2a4eec9dd21ea0b8c94849dd85920b2c89d444b93ba112a604c19702f11b7e146895105161f643ea880501aa1b7a1a7c805051d0bf617e82ff069e06640d04bb9abfa3024adf8bb898130dac1af8dd4964f0dac593430386ae0c0a603c2c921851856a4181ef0c2a01642214b33909e4fcc26c4b2786c22d724bdcd812185112e5998b2508962c9a05cc0b912f5287650e93e2980714442818e4897ab3c1c5ea456995d611b46b9416982d20682277ce190a5613bc2b446ddab2e4e8c36dc6db29b90d3e0d0834f15ad1b6600e96748ad31b54a4245678ad2159c5b6433b8f9a0cea1a9d6a10dba0d4c1a886d92ea12f660528da88aa32f642a88bd097ff0604a3b96e492ab255462d47d389ba4fcc140433b8fa61f6419d498b94f20ae24aac5cb12a921ae4358280922b262c48a455d8aba3e224c5c98b23a20b8c861477b8816106c99c45199612163214ac16d052905460f885190ef605420c3c5c30b9a173cb72818682a307c40f7825b0a32006c00e81508efb310c6178c492f122d7a2a1c77d0a851e96c1787a5025d2fe65588aa106322a7a5eec40921152ea639d873f2161072e00981cb083a0ffa3a0c7eb2e4e1fac3a046f58cf21bd229ac53528f9074e0e9949e90bb01f442e431797520c5c097831b191d0f061e083c30b9a59b25edcc770d712f5621681a080571f9c015839a979b149c2c14bc79842303c60d809716b1266e4cd900a94bb021452e4bc39786106420d92d69787419c20b9062977f11c49e14bb7a9ba5a84bfe454b8aca152a5d6c763013d128636a84a09757306c6108b592f12303a223c04329a51086097844708412106420938c8c4f189c67b464789aa191c12844f389e62792367c6cf24d1017e02f844297532fcc5f0831917bd2e96614831918d92e6660b812f0a12306a131c60f04c50c5e18e831719611086210812e812f359c4334095812e02545454b978d3202fc1494b658c2237025a8c5e90bde4b6a4d0c8850e6e26824a3c94720d11b3e96282cf2335191e367879f0e190d5e9f293a909ee13e430c864681bb03741ab49c19382465256bca7905751576232846115e9151e274855d0a8d057e0af8ad7059a0b9491a4b4f87b2473259fd1d922960b3494b4b35a4ea0b3488b498b85c25d2248ac98b234d1c96392891496671194bae4235846a14d2589c14913212c2e2e1948a9273435c89b81ff21850a0649c82808cd35eac3344b0982de0682254c4e109521372014c12d00512bfe16f9668939705ac0d049878b86539a050c09f1f3e0282014c029130e0a744e549d7806e53aa394cc252052311a263c4c70e51218e4eb886295bb106c9504ad7a2e245f2555c2cd05ca47ca554cd791ab25e245cb4aa783f6483254acb1311152a265f28ccb0c4a3322430d10d23420b34937472b8e56106c4304a87825a6032542cb0b152a2cfc4158b38950717aca9e938c95030df413c4a7fa182471c168918494fb04b41048d8094f74f7453cc0dd01b20682314c12f0a5a30443128d748a5b18a4c0f44a98a5a12a2366c1551a0919a63669020849b00fca69824d21291996332866894ef2a7c60e846d183529d62558d808c9b19342318461155d29ce2f5967c94e3035472d4a6b94d629be60e8a9f053e2fda535ca6b05360a9c6854a6b95ee225614e8ace887710f421d9565033622523c1c78309b929a65068e9c94cf0b94b074a65aa82298e1ec83cf25612986816841b23e106360c6820903f6481252fc4292c56406a3adc7f90eb52736ab289cc94bb05545264a5b8a4e162a52cce292ac9295ea3f82ae94a73be470d81de857b0d2cb2182bc94a3281ca3a90928cab17342e28654949f4524265936e949b162c293963084cf173c1334a4b97ba30ea524c1b501c2586c11b802c94834d9c1e89314947f290451f461f9c9e187a523c29f17f1290e521829d054e2b92522d36f0406489a521cb5105363512520ca41053a0a9c5714a419a860a6c5a74a3f955231c251ec691088121ae255886a947728ec16f82c721f928ee93d82cd223528e68e18a39183d28d62f48a349473470c94582cd225d28d6b7483a0938b15ac4e2444d8596113205ac3610169140625b85008ddf1f9c37742a9825a0aa23f7c61b0fdd231e01b88c692e357ec4b8484b8ada212a4bec4cb12f91e762ea879c92a3005c4a84a0f808a283a1a1c6db0685279e13589e690cf06944334a338072572a49ac12d126928be1f195f0945b005c01641e38356078a515c7e92b8505661af8158848f091c77d46e58fd21b92514c7e31749128e06f84a2944f0d84ac44a2586ca4e92425c365109527f6abc89fd178d288e16f82e12221115e22b97248d4b1a948538415268d288651084131fdd288695e8403258520e625d8838943f52844d84a1dad425aba337c0170cdd286e03e80810ca520e626088389433341414d8aee942f13742708577095128560f595f6942700ec04f893f802624fa4cac6d31329284613a8a0d0485283eb7285c72779283613a833f04f1282e2c685890a5a1372504c5292d5d280e1bb93e309fd28061bb824292ab255471c414b8046052c72f49f193e22e5a4fec5690ada38ea4fdcc2918de306c63687b1186927c64f88bb693f355ec88c91a9059a49da4fbcd411a2634fc68487b11a3527d63f186e90e85)))) (q (q (ReplayFast.packedGroup 6 0x2344467890b12022dc437494730f7a1db4a728b7b16aa0c74add89f52ef62ddc30e8b79022e57bc6e445d18ac21f9c5e68a8d034e16a446789010ce62fec1ad8bdd0ba2300c5c04bfb8d3a2fea601c6e916e12fee6e5889e97bb1a743fd876b113d2f362318a8c976f2edc3f6946a976f31ac3f48c6c845f197c1174b63882e486259ac0072a992b76217866095132b745448ab295bb1e2433093b71afe33ac54f8ab112a20dbc63b4a898cc25eb463b4a798036004c4244a4d8c1e0f7c6b044ef8d621abc2774a1b8b3238924aac1df05fe0e922e5c95518b6172c6014a17802a007403649f380a203023dacc2f16be2a944258c4881c7065c07145278886149c526447588ea4db2295c7eb0a55116e4538488868b0d1422d452b8fda33da22ec4e109ba1ed42c4852b092227ca22dccc908c2331a1a2c45b08ba33c208ec4e104b204741a24a0b9926333465287b11969078e13e804d03c527ae1339612933b32f45e649918712132c395479f8f7a1d0a37ec6fd0ec11b9e386879f04a114e6af984a32cdd0e9e1d386e7184106662c586148107110c0418539033108d611a86a72a15256ec0597d1190923dec1f971b19410d8e2ee92a523ce0b348ac435d86c60d746778b548a7314e41ff46eb85a24c0a2b1c323296a51f43e686d712ce0e421a5c34b12450d9e1b38bde861f27ac2b1430b86160c3c30c952c8c4f256c375435186a22a2447b862691f3571496d820923451cd629889908c9357043bd8bdc8c6f106c20c93728bff037c041853713391786089895f025515a68c7820d041227ba2b1cba70ac636a2159c5690565155e8ee9375059e4a6a273ca0d2c9e284223ad25726de113494a435197e623dc5f24081834229e404042f3966a461c60391a685672e842ab8d9c846b477c8a882cd2539038e0cd80e30171074e61b8bfb053e2a8a054c129015208d40e982b2846b02a400b823505671ffc0548bda846b1d64270858f11f21adc344868b0c820d442f041d3a81623e2054c0a907ca0aca054c0170152502c1be81d30cc102a611a87ff0b1e138400b80a905e60c8c31b42f388ea005c66f85ff039a541c9db42358c920bca054c4e109ba163c23a85890a5612445058f5f0ffe111434e84ab0796005c11a876b276e0c8c2df836f27e618dc09381a10152148439583890cde285c1688a6114362d8c4fd809309ce03acbaa8735176d286e530820313bf2b74829466f93be2e6414d8a1a846b138426e858f08ea16242958f5f0ffe1a3ca7081df0c8218dc11a866e85e757bc17946378d5e190431b847509c213743da8f5f0b12178433784910c0534460938d0b80762eb2337c6370c820d442c481f70cdd337e2c7866106a2254a66ed155083640324edd59513b5079e0f38de499a32b2c096974519ed32de02089b883bb07742c1417b9a1a05ec1464ca99952337466f8c970f6232da5ecd77f19b52f160968bde86cf2f8c5fa8be10f622fca1aec36706ba2d725dbc6071469286e50d812e814b02945ec4a5f8b2216542cb8e1e93ef082496e418b831620c20c3d52d030e580a4efc12f13ee142468347af8eae53a2052c0a50a92368a3c1c7af13be2db21a8c7830b19051e1a89667028d286e57a850915e127ae2b0856d1741277e2b18c6e93a30a6c684463f9436257a2acc63f0ab127261018eee857b4f0c5db408181020af24dac3e114bd113612a844c80b301644e8478b86e251da38dc4d5194d19ae0db89b48ccf1f8c3c541f78ef227220d9c1b303ed0a5e3ec82968c07199c33545598fee180a0c1c559030519fe287871a8b83144c4ef4551862a27aa2a3cbc50a8e154222cc67f0d0217021f4c3e92ff62b1c22c8cd099f7557c51f4cf3825a3234566829f19f133be1af8be281bb0ae406e82b699b304b467d8c9c8a4f31642938a50999f0caca40436396b22f7c1b18c0e94475f3456b49c180d226e24ddd6e5274604542cd49839382260c51189bb2179288e16b82d5219527064e08a23234a0b8c85d4cb9ab5230ee0348b2780ca00b24fecb2718760d7c5b645678ace27f25cfd73b173e5cfa659cbd508f52e7e39d873f26a12d9e23d844b1429260e16c82d305b6447a277c4d109dd248e53c82b490a3214443b89232189214688c8983235115a62a48563173d119e23385691ae910f60cb885108792d8e5b38b6b0a122d8a30ad3a921261852232d5dd08c9274614181ee91af274446b4cb1ace6173cb3a494f95d635d414f8d008a87174c4ea894e88d702e4220446788ce2bdc2348da488cf11ac2338af4829305242a14c9984662d2a217c05707c210ba642cdf70c4a37e2605c0b90d2a10f254cc71922e92a162cb95b09487290c6058c73053e2aca4a8caa115461ec45594061940e254403085c32f91285e5428a170a122a620eec1dd056d1e163c29630966b2cd416f82c721e9320e049815898ff410c5b54b53989241246214b1196b2306c61091f9181d2a6654c8b5310562c425a6cb0125f6453416492989697201414549dd93ba445c97982d124e92c361538c7e88cb4e2423284611631291e5238c2a96032c0417182d124ed2c0687c82cb2231285e5a58b4d16021ec45864345868a285a63fcb8d05362da263dc2a7053634f262fcb6b01262ac2277c6d509dd3166503858b212530a627183b2984b026404d802c92a3) (q (ReplayFast.packedGroup 6 0x3fc07d8143002e062405c859b037a044c09d899d06aa153c9c996672cd61f54a3382630a4d04ee0ba884f05721b743af85cf0b8e1b5c042813a8313005c0a18175031e0af40c4884f05721b743af85cf0b8e1b5c09dc2eb0275063e3fb818f06aa213c38e418f89d6519a0c4c143002e26741aa887b28ce1dfc23c413ba7e6213c15c834d0dae5794b3c411f94f60d62055c32f073102362ce82fc805700ac60d8bd709c100ae54f845f023e069c1c084e10b4a040446888b50056023461080ab08d2240a055c101182e177c606811508d204aa046c3cb023e2a7c22f84e10202069c1c085a511a222d4015808d025e233446180ab182e1c5c0c48c19028a15dc4c583ba81570f2c08f8a9f08be138408081a70702169446888b5005602343f3890b120604b45ef80ab021b001caca40ab862a04bc606972f0b1e18a2046cf17181a177c473402b82a61384255852d01e6207c54f811f034e0e040808481019a02ac015812f1796305c242808d1842123437084dc811b1bfc2c084da8057047c54f845f0702138429680ab019a054c25580f3103e229c0d385a511a2242c08087eb0056122c36085028057047c54f838109c214b44c6808d005502ae2408153095603cc40f88a7153e069c60c93e127be09c478986c706b6562c610408d821a063c0668153095603cc40f845f034e16944698819073e200c04680c6805751040a984e1095614b4079881f114e02ac9f0802a81572a7c22f811f034e0e042d288d1116a1c5c27683a90fd6138429680cd02a612ac07993d9110a2084437881f121623642c8898d073e14944018749015604ec18f88128a5b2f5c080811f0796306c1c091470e96141e0b6898a8a071b1424287451a6e305a015c15309c212ac079881f019a047c54f8381034e308424686c700551236453848d0eda00ae015958b0ce60d6c9db8c1c89c30e7460a43818ac215242ad8c211832305413883811789047e08f852d025d047e27087f90a0e1fdc1e58c152702140cb009533182e047c5e5840d0f3618d467387d68ff30f2c2838c152702140c3fc887b2a66305c5e5840d0f3611e421887d68a0f578c60d850711cf305c3c6c007081913861e5951f27021bfc2c0810109c114b62888513182a2f5c60d4469865e04bc1918c0d0e320c5454f8469034e5e9c2968339178916f680d871e8a87581c4ac44f7867613da1edc4cb11cd0f361eb878c84af08b4951800925220f6c1e68257232600c482b803517b90f365be91f3045a4a8c3038257232607fc0049291025a29cc3c6422d879a08b2247c889108e24d2208c3e32a190f3600492910822100c20a8b7a845b44042a1822d00124a442018415251a415c517972d000e10d403d8d71002e508a116c257232600249489285025a2df48f981fb079a3602004cb7d23e6095c8c98009107a24d2004cc03251a297412b9193254a17c45be91f303f604b49dd93b3114e5a3c9429623085248d401c865f2d662724116905725460024006942707be03c428f83c10b7a138c24792930a52105c94f4a5da54a29745bf4c0388124a9252ecb7d23e609f491a8079254a36ac1368a5d08124a325fdc26d28892df65fd92a316fa4a9412b919317f64a8c10485eb025a137c41f8809081256849469285180629f420d8413082e415c948929f085242fca138529055d300e5fd92a307960f5c70b929097f7043c2bd4bdd924a44025e6c219170701544a64b81a92a1962257c5eb095e22621d8c1292995095e1d88257254a09bc5bfc41b20ad095e1d88b7f20ae010c952841708124a7c12b928c96ff106c95243b187620e325bec6a725492dee82b929f217e4a3210ec21d29a51ed6294858a8a87130c94c43b18762502495143b184361ed40329299007e4a940d883b123e65b7c2e1810f1ce90ec600392850c0a1a9c2f28b7b009a080cb2388e127764efc9d989c90762264cb479235083e4a4c13d85428f6b086c003929916f64a1409692a5168e47cca0492a30bca080c3538be52c8e311447093bb27662724bd693b70b1e0dbc3da4b7b879e4a125bcc4c315fe4f6c07943db87b64a625bbc12d2d692dd602e985e967b5c44a418b3c96e703ecb444b6f822609625aad1990812468a546ca17057521062f8884094c31024879498b80761aea02fc19b00bd227ebb98007212513ce27981a0902b3b3c39f873b23c91b6609187d085fb0bf44c545d18b8e170c36c96728a7700fc10f950c844f4fccaf48d3a83b311cc9e9411faa0a1c845e5811f1ab5041e0ec9531020e2df20ecc10716fa227c0179802820f35fc5c08bfb16fe1ffc0838b8317ba0e4a083cbfb16fe1ffc54685d1179a089c2a2855b0a922ddc5bd877914c2041c347943f047207641b99475102a14ec284849116f12986113854916f6156c5bb8bfb16fe2a340d387eb179a55841918b79290214240ec85aa820f2dbc5b88a8d034e2d543f58bcd16e605440ed8a6116f21424a9c810694c32dcc5b880a30c421244af48b75056e0ab45304bfb951a17441538b548ba353943b58b7f0fea17445c142278fea1dac3f58bcd151a069c2d4889f276e0766466887111a2538c5b8837316ea0d6c5e694e52de233ac5aa831516e63384acc87192bf22de45bd822703b2076c3bc8b7716de15d424897650a7d2f763f5835b151a069c5e685610b52) (ReplayFast.packedGroup 6 0x2e9c6d48c211aae2bec6cd81a30fd61424b9286f7088a202c687408d825e187418a94e50ffe1b846cc85d70e0e29b4310867d0d1e1a342da8a5f153202345d38da915f6361c6cd81a308ad02363f18743120e57fc0af405980b202b404684450116163c9db836f001e35fc004861d2de20c54a7287ff19d600bc23980c102be052c6108afb0536343a0afccff181e0a6c574414b825e1f8c1c2876f0296304c54f8c0d16b22fdc2cb83210e321a1cb83414b829603ac573829b19f9052e576829b1a0503ae0758acf170a02bc0d18093105e0c82075c597025e1c643b783850fc61a1c3e488db0536228448595430ee22bcc4b9849a80b302b404684451afe002409794e519d611dc02c86151bca03040758ae7153e2b3c0c88af481d74edc045836f001e35fc004812f29ca33ac290851313a227ea060cc111a020a6c5754059815a0234357808b1afe0024a7287ff00b217ec9de94310cae072c4b0852f0c96030202cc0ad011a1ffc9db808b06de33ac35784450b1e003c00494e51afe5bc413a82250f0a0164073caa909e903062fd93bd2862195c00a860d0fb6131c11d90a2815b0f94046c08d0c821ffc35c868910164edc045836f2de25024093813100ca117a046d4e50ffe1ae4344868b1016022c6bf96f10cae17ec13a85d30a45022e096800f1afe002409793b706b65bc418a87ff19422adc04585b5193622e464b808d0d1e1c1c054408d801253944ba408b9afe00240978ceb191e2adca72808b17bd003e6bf8009025e53949db8ceb2f5a51041b9812d17be2adc6478b71192204cc007808b9926078464d802f12e9003e55b8d7f025e4edc1ad85b5101e326a004d6f102524edc04697ad29ca35fc3ff80090f4217e42cf865707ca2f6a004d6f1276e0234bd6837329ca35fc3ff8ceb17b61abc004800f10ba1ea408b86030479002604694412f5a5bc49db93c90ffe0dcc6758bdb0d5e0e94096810701821e24a72869d16ca057c051814b015a039c00480072379003e12083e5083900260d6814b001202b407582cd128a45bc8f3808b001d052e09685dd0bda197c33d88eb11e24eec42d822d02960b4416790b4845b2cac15481fb1289052e8ad8aab219d03069db808d2f5a0dcca20835b1afe1ffc67584450d5e0e94096810715762b2c55c82ad045a1bb456096070f5a2b1c56287eb2b324f9c726408da8125bc409487ff08d21abca7293b719d65bc422e83a5068625fc046859d067e052c00e8239018211c450b445da9ca001c6bf87ff08d21abc3838a9508d211741f284ab1afe1ffc23486af0e0e552c05684c3111511766bf87ff08d21abc383812d088a53949db8ceb2de21214054841d091611743748b1d188e332c14d836f0b1e34a44f6802f09e9117609687ff199a2c7c624858f053634ac017845c8917002405682cd23ce102453f8a79146d12166bf8469025a4edc67583e5198237ec6fc8db506de1ec46e64469a9ca35fc3ff8ceb2de24f4ca04812915f211a45368a171b320ae458a947888d31ffc9e98af92de2049c09494090d72202c6bf80170c8201a4032895308be1b443698b3708d226fc14a876488d31ffc45193d3135a005c234802d14a62dcc2a0445fa7a6202c35c845f137e11a642e827517b5117e00b89f30c150c0e3948c10810702540838093153501661e5841d14da11dc35e861128f62dd402c86152752217470285370606020a1e2c4fb09f2185c1e243bf80761acc03643bb8956295a1d4c279140209d21b6cb1b1a4e0a6c62242ef8ba24252121d15905de02b48ab836d229a456412190cb14fa104c41c913b081244cc25582af073f505429485d51bba1664253436da29a0f641b643998852406a1c0c0390bd604b410496fd2a7656821bac07b002e00ec5b78d7086db02b48ab4243815a455c12183d92299090e121940300d6090c63b812d015a0db43308cc886db02b48ab86a722b1090e12181f90422437c8ac80ad22ae181c2f286a70c5a23849dd93b3139243ac13582ee84874564121826f05df106c8084243a2b20e3484a93b7288a049c2e284130812105c89d91331966454a056c0ad2276104c8ac40ad85de08848a680ad224e240c51740ad85de087c865821921be24d441e93bf04860f3c056434d89ca37c2177c2431afe55f2121c24319d615ea121d159069a0f9435886af22b20db489390df05de17bc12195132195090e49f8609009a04b400b81fb0072137c078883d04f609f49df90eb0cda090c2ac914d079e311cb2d8d8085df1824026812d03f2087c11086390c86432c88884df081220f489993b303ca5ae417790eb04ae1674a4b436da2b20bd41a6c409226502b61f2847f08f2107cb6a90df0af602b41df431f879e1ddc49a42fd8582095a175d647232d0526009807b029109c65058cca84c7291c550418184fa5ac209fc07b1369047e00b8cb88203005c0be818100ee04fc01d8b268157040449b81010156049c1b68371024e063c342955129b902ae08f87530155047e080832f0256047c0c7c01706ea14cca50809b0225047e0808f17065e1d84a33812b0336047caa88826823f050c08f41898a921554637402b80563042080c12901f6050c080813b0ca601d43c5413b802e161a080c175020203fc07d8143002e2f0434b805d100a02e44ea873328ce5372080c1750202))) (q (ReplayFast.packedGroup 6 0x48aa198c331057a0ecc100841b206d0ece19882bd29190cc615e89250766080496d8b5106623bf40fc83cc866344341e5840925760cc496843b383f20af400391fb241a0ecc1e7980087670af477e81f923f60f34c00892521b648ac2f7833108124842198c4c307750af60fc820d04060cc415e83d907663bf48178925079a47f486885e5098610248fa83bb80f6109a1d9c1f904060cc410483bb202626fc09490b5000e0af41ec83b31e9210248b643b38bd2130c01b83a110fe4efc01d91610c0a109c03686bb008e238c1d9841f09c613942ff9166884f00ec00b83f180ca00b406483f0877707e4094800704060af41ec833119d20eec81d903920623ff426287370d4e181401b8a34877707e4674812904060af41ec89bf2a0e064c1dd82030d4e1894917920721ba0b8c20ecd7f025d0eee37d803f000e0eec064841d245e481c86e82e705c6529a20ec12d083a057c12190d5219a1cdc3c786050cbe23b4315441d89860fc60e281530ec90eee00b802d16960194004836c857b0cc4101812d03f21ee41dd857f025233a4a018a45206a489486c826b04de0f6c35391e924060af444143cd871a09bc4d943bb83f2001c10183d124150cc62138203041a0cc420d91fc86635b7c2e28203024e106c20a840b083248749099229063f3c1c5ea83f11379095610785d12779052e0a59327080e4d2a0f9cbff0eb9057e88e825502be015488e831f04220eec8008409066207cc88a43bb8836447218fd0bd063e446c0af911d0d4e0e04889861b0262102488a431f863e057c10c8055223a21f420d9000863f447412ac413222d057e869911d04aa446c303815f22260c7c85e8935081220f441f911527764ecc40489c9079a438cb119116863f447412a911b0d4e434c10185ef0662438c18f82e911c24eec9d989c88663447420d89e720010c7e12a83ba82bf4474353820307a2013420e815f04fa238487193bf11c6102420f833084ab434c1c682212232001c8898255281242f212ac609009a04b488e85ef007207ec18f80f1083e09f4204825486634f0c88a41f38cc6170c2e2833103e50eee1dd911a88af5ddc215857108ed1076ba6815e87770f6488c42bf85a60afc16a90b8873320547a3919c869b3a643b282788687276c50e4339a04a1982198ca07283d0c8603d8429013e11dc21f83fa85a31424c02411d80f614a4a0a839f1bba175408e42bd8cbe23bc5d742b188ea4bda154c3cb2a1a235a132c26b0cda296c7824255a22a4f0c87142418f6e1e7a11fc01100d908f69df8c2884731b4cb7a41918be222b4453884711fe06440e4422f80fe02e41fe422d81aa1d74b728175057a02e44dd417382e6593445941ad813e3a6405141918cf25e720bdc2e5006a03d4b0493d903f2210cb0a894280df102403740f3a6de0b8c97b406f80de1dec845406f8bde105c99a8925225e4cc4261819100de010c674821b024e4ceca838bad25d6054c0b682e313160f2c4cb406f93ce491c0bd865f0086249489793310986005c95d812b0226045403781ad01465cf4a62815325d6484416a80f3103e4eec59441ad84de0e320c8c925225e4cc426180370bde470c0d680a32c9a56e4122822d07960f3c984803b0eca0fb4a86806f00ee491c0fc938d107a21149dd9459045e0ccc03a89bd25760b64158960903224ca2116c245238644bc60f8d8114720b640fc92bb19623d220f0c3cf06990766b2681cb812259120d6c15302ee4bac13282df16f1064606593e3251504de17285ed0d8212e409b88ad114e211c47f86f5119505ee12282552e7a4baa0afc5e92b41052e2098b6282630f841cc405f8fb2017a075c37310bd02b61f1853a815300ec605408d83f22c3202cc6470e35003e1988760801300243ff84b119d64edc6bf94e500121ffca7086610d1a003cb788129024e02a4056833906de023438496df0b8e016406082af0776605cbe740c18936286414d877280b333ac9db836f2de2002433087ff29c2049c6bf94e50d1a003c09480a9015a0234b6f85c706721c242c78245151203042da8a17127e01641dd8ef9189e3154285852081831c240cf8bc7305e31fc04990a88153198434687ff29c202a4056c763007627cc4e5809e815319843ff94e109621a241b7808d02625814b6f80a90b8e285c25486ba811b0dbc4e3408b93f614246138c610f6230ca02ccbe5067200be1b78302801f0024af7954d00122b7435b40098116163cb788ceb1afe002400793b706de023402c802f0123045c685402f99d64edc3ff94e52de235fc004800f01160dbc2c7808d00b209b404880890c3a0d6c18a80ad0b6a0764536841d018208fc0758595005e19f435c81df088a59343c397b526fa154c1578d9102963572075cc1715e20a6c68340ad825e02b4075867d0d7211140af8d5f15e22e746d38d9482bf04bc0af89fb13a22bd20afd725034a069c54840eb825e2a640af859501d50246347809102f5057e6af8b9d1b2a0e143b781330e0903ae09787e301d6303c6a48d6319fe142437b40eb825e1f8c54c95ff120e19bc3a4402f99d600246bf812f1532022c2c793b706de003c30e96f1062a53943ff85b5005e0764060815f0322305c6af8d4f15e235f422980ea83231f8c2858749120e57fc6078d490dee33fa0afcd5715f6366c25e8d86815b) (q (ReplayFast.packedGroup 6 0x64416d81291cf50d4e27d83531d1e13ec10994091d363a4c25a8dc3115222f42ca859109d10d4e27d84d10a460d4c2998e8686a713ec73f84d1098a164c2c885290f6a38b46f197771ce60d4c73b86d5066a16b46ef453389f614be2048e9e898b084c29784c50a662472262c4c5101914be2978213113a13ec4528537115e14ec4398409112214a43da9415116e17541298e19123a232c42294590a72054c720453b8b26102409b8891217e247229bc4fb114a06c42978213113a14cc48e853710e614e40a9816d02ee14f433b878f12fa237c07086950812224229cc4091ae2224229bc0431b86229c20488ff1122500403d867704de4422299c4fb124a2292297c89d0a5b105c47e44fb89f6149e20d889c8a47035cb5444fb883613ea248c5970b22297c2488e148a0f165c2ca97208a0716542c883d30e6e268c64a44fb842600cc7ef84ed08163fc47d3840f05ea3e32207c213098216542c883cf2d8a103a27cc3e51fe113b626084c689d700041d744c78b2a164426344e98e6e0f6428a44e588323f5c1e78f8686770cecabf44e187a2103c26dd3b51929131e1ec89a1081d12f635f8de2891b0f4464a43b588ee37142d6872684273fdc109882d08123eac21483b5097a3bd42cb8591085e02b41f08ff51bd61a9c2468dec876b084c25e8ef5015a3fd41ec8fe284273e4410983b507a23fd21dacf9104260f2c25e8ef50b2e16542fd841b1d464d5c5e696df04d63c647b18f3104020ed2109c4c7097a3bd441685970b2a249412184db10fe4efc1d792c7192a011c78c8ff5042621f226dc0370bde20b41d08409082e12ac25b8fab1fda0e7c7e944bd897a131e20d8ea2897b00ec41684bd002e10247d5807b1ae2105c7f6985b27f204747ba82431fa62bfc25b883d114e2f4a25ec24504a65c5c79843818d4e0e0214ac16d0a7a0a520b5c0f3281207e40b480f3002e0c5425e84c7007605ac20886bb0a7a0f942428985004602a4004844a898f08041039013083645b225ec315071912e61f2847e8963249404d81ae890b01a4032896313610ece3d787a707650ee620d91a284a309441dc8708878f0f1c21a81bc83930a9c57d40ef806a03bc0e4416f9afe1c220b4d83324f2121407f80fb096205a4402816f0b6a3caa258c123090b35fc93c85730afa1214258816f0b6a547c400839507264e9c191966b02ee04b4654977312922642242cd7f090a49e2258c06b02dd05060bc8141023d05be004946902de049c09492790ae6511458487590d6611e46ee889e82df0dec0b7803f24f254c4258418d898612b48a0416fa8d204a493c95310a0e14cc03686bb00aa05bc25c96df0b8a06344f08276897349e4a9886bb02de12c62838278893758cc13a448d8ffa1ad2245c01700ce018c4db44858afa547c38444758346060a060cd7f00120302239c3151f3d03066978ad9025a0a9c6408c0101825eb41958dcb1a5a34cc6828f9f06de2e247318d18818304b4a3494452a623204191836f18020df40604469822e10a4216853903410eae3f283aa877327ac3f88968859b0b341dc414f93de053c12182cd04ad053e167814e88bf117c20a841b2439117e81c84132065117622e81fd041648aa22ed1e3040a45b2226c5472b7a13a471a85651c6510ee2b281a5193e50845a2415983460562213c2db04850fc60968c7d157a0a7c66443c19982330c7978cc4877700f43ae42cb85920b2c12143b392de1e843d7433180260cc215ec8cf0eea233443882bd16890d0e42e824a8663008c64c431f86de372a15ed509102d0ac621483c0847f0a1c511418d807e06320d7c017143d063650b823f16961f3c2ec839281e706341988129057a03cc0d5ca4f03271304261824281e70cc409482bd01e6337415e81f9066204a4079890f2292001c89283cf22aa00fc86d8609035606341218271002e26fca838193063e446c87380650cbe113401690fd01c245043608835132503ce0c681f9066204a415e8007035e26fc1d987b924464db4a83819301e60ac492b834304fa1374366806e876706bc01d818d03f20af400383bb07960f3c036931d07660144a83819311ae0a2c17183cd801229aa1ddc1af066226fc01d818d04e2005c1f8831f807607e450b800906da2d2c0c9831e86db07e41b6431f83f2002450b803b1bca08fc5a583bb17f631da0d7cb5b057a51c40fc8007057a0cc40c696df079a171409387810c9206bc18f8636835f19241388037074221fc9df9037216241f485781af1326105c4ed909d141242aa0d7c1af13bd0f361e69471079e106c98d43cd93124292138c5e32dbe1be20c6c33119d216ec138818d04ea09e4204836f0f0a3d220c6c33103f209c4bd68d7f1f720024674818d0b76001c1f382bd024e04a41e68273288a0fb423d810117aa01ba1e6c9bf06f61d92138c33119d2063409389c116b506360fc8007057a0cc467483b30f720f3c0968009031a2af41538cc8831b07e41988ce904e20f34197893f2f5a3ee429182752abe06321e6c1f9142506361988ce903f25eb400382bd07661ee41e78271177206341368b5a84e307e450b833106464f741978009000e0af467483b30f720f3c0968369288209c41bd983304e61e141dd847f08750db61b682a715a90eee9c2847d30510ece55391b886630af419892db0402) (ReplayFast.packedGroup 6 0x3fc42fc833a866b01642c880f90836165c5de8595179e0ac405583b5066a11fc11c83cb076e14a47698f8d164205ec27c433580b2106c20580f90b22165c5de83b508e20d4c5d9422d8b2e16445de8093164903e6158822d01f20de42bb80ab076a01642c8840b08363e9c76984290a523e3459083351be90de61da80590b261644701840b08360d4e7d384291f1a0cd61e78fde81f302ac02c800d0b26164407c841b04723b4c2c58f2d06a61604a7a87ab1c66377c7b88b2109860cd47a04353aa1e16442c985951c8600342c184cf2cdd03e611c85790aee08b41da84710796151402c84290a52106c055800d0dc203e43e387c10f7616447698f8d164205ec71b8e3b0d5a510c3c9422d815601642cb85930b223884116841b056214a42bb8e1516423b4a116c5930b22165c71080ab00b2102c1a98ebd0aee38542618f9a81570164055822c86a7016420584191f3908e602c822d8816106c7d341f382d224ba055c0ab0561033e2ca859103e637fa055c38f001a0ed4116842b047216b43a8846f165a135405583bd019d08e60068b2d09aa01642ca859107a20ed41168429001a2cb4b37422d8156003426a8b2d047259bc1164239876a1cd402c8049149a106c067c05900663f3c7a58fdf1fe2033c2569503048d08b61da80590b2e164c2ca8e1d14be384c2b9839d06a637a20f9c5950b220e7471540ab876a016400685950b2206dc42786d32dce02ac0f982b1165a08b40098379047210a423795ad07a338ac20d8fcf095a3f7a11cc73507fa4f0c2e2823929e50de60068b2d0b2e16541bc93e51bd10de60068b2d0b26165421684292b5a37f429886968563016420d84191fd107ce00685970b2616542c884d509a657a49f28e431c3a11bc6fe40ab801a213c1da805907960f4405584d327ca0ac427240ab801a0f4401e96e70da61d740f9837901561c221e8c6d3036e135401e822c877b1c34b0984570dcd0ed62938058871f106c02c43878b2616445e8809316810dd6214805707690d4e2cb859508de2eec0498b22829b164c2b78bb101262c5a09bc431037904c6237857307f502b627b83bd2cb901f62db838f1175016609b80171d2604c473388a5001a01f4741814d07960f6474d803d05ea04a40918057085e5cb4a8680ad1d0e01642188219107a39fc1a18e6f27763544739414d9d26164c2ca83531d3617a41ba88bb117e229c442814d1d1e12b41d08005091105360988e67029a00321bac00d0262399c74985950b22145c2568e8f029b1b446f1814c86a701f47418e930262399c452800d0b2a16442fc83df0c1e0d4c46085170a3612b43988e8f09de19421a9c1311cce211c01e80ad914a01f474183df0262399c0068129085e02b4a868e7b00b239ac0fc8e7f05a6197203ece930262399c45285970b2a0f3c01e807d11764efc2838c95075e39bc74d80470432212203ec1311cce04a473d8e93079e0e8c00684d5002e16542c885170a3612b439f8e8f1d3658ec36880d7094617e4aa681bd1bc604ec03e8296819f1b240678386826314bc7438137006e04c425588a5001a133c7478e9317a622ac44282471d363a7c2f784b50741091e1ec85e9074104c60988e970b2a164474984bf006e091c74d82938bd20f64b6283a0848f22941f28e9302623a5c25f8591048e3a0c1e792791be9091e45282f5029b14bc74341318262130c7494131806e04c4741814d1d3d084e1e8817b89b614920a6c8a50bde1024743814d07960f941d084db1d3505362cb85930b223a4c1e78de71be637d429485312c0205341fb4131914a10bc2cb85911d3e102474381310852185c70a8dc50b5a077a006c00d042638c40bd800d048e0a4c4928ecc852700347f484c5042600dc2048f9d00f626d47c384e11fce0f945e68f0f0a0e4efc43f83db079e3f5a123c4c5048e00dc20b82931fe23f7c2078f8d05ea101c7d34293842600dc20b84ed1fbd091e0bd8925082e3b4a0c0c9251da105ee00684fb026f3a7c20b8e96823b165c2ca8591079e145c45d88bf277e2214275400d842617cc09b84c5007604741e5892503b6078426083d9079e091c7d38ebd1f423de45e680ad145e5cb420884311e063b9408b81f9091605ec4dc89a707da0034122883d1e464eec0c04247924a091c129c4091da5091e01d84c5042610247f88f8d179a02b4517972d082210c478a8ef1022e122c1f682471e5907867ef84091f35076e6b8837502d210b423b4191924a3b2208ec11d1fbe131409b80170076084c4928ec9006e376c2048fc503223e6a08ec137124a076c769811d08123af208ec2130982131409b8017007601ec6b889b5023a3ae426e8ec5134a140c0f083e51da1076e10984c10b2a1644b6283da832304746b84137898a13ec1098e9f0322399c01b84cb08123a1c74984c71d3604dc29487b52eee377473982f503b63a0c73583cf04a61f7a0edc5fb098a13ec2c983e5015a087cb6f8e83168e25dc1e78e6f052636dc62081db1a4504de27d82131cce00dc2658e93098e3a6c74f85931d1e376c09b83cf1cd602b4741419189f60d4c7358e9309f6084c26081911d1e3a7c2f681291cf61cec16d84e9110a23cc20486f3097a3a1a274c4fb042600e426084c71d363a7c262840914663a1c25ac3cf05ea3a0a0c8c03909f63a7c10984b51b86))))) (q (q (q (ReplayFast.packedGroup 6 0x1fd43e78d7f28d20e3400b8ab1155a2acc54f816512a22a8c08a882b15163e7c54d8299153a4dfc00c416586de0dc454d94fb1515055e63a8c2d063230820a6c4ab13ca0aba09fc56118c504de378823a824b298487f411d882e104c8e540ffa882028a070c42d13e5036616c842680b7016c3d583732c49016e06c8c7700b651041dd811d05fe0c2409540d98da60ddc15d80d92dce1e9c3d080e112aa04aa070c6d306ee0aec06c8023056e03842e285fd01fe09d41d48285047d03863698377056e03840db86930e1503866bf80e0823b0dccb0b40e181c21b4c3d5811d16661c2a08ec0e10da60ae401187ab044e171407f83ff21110386369956f0f561e9c070811d00b60bfc1848307026e17e438185fd094a4f2c092944101fe0c441dd813f0b62172a09fc4a5000604fc9ce81071982324c07683c0827f218c40e8a4122460b640ab8b9b080a041a092c11d00b60c2417f8377024904de3d586d30e1604dc07080ff025a150c851411da04a04743698a8c826f0ddcb738a0281c31cb402d959527ca4f8c3d586d301c204dc25397d72a4504de36987a70f425654309872d00b606dc381869120350496b73812a823b0ddc63b40ffa88203fc1bb80a281ff1b4ca2095b681f30ffc29040db824632da067c1250fa100060008666815b0004aff40ab800255b204ac001106d01f600088dc80e7000441d405b8f4e1e840ef404993324222020d38f124a0c32006c0ff136d002e04a8093020d00161e283c28003012400280011f06203409f81e0800b003400580051225002e024800b027e0104002c005098600dc2ca8591052501060068fa108123fc2006c0490076002c00280e5082228bc08b822a801700040068f5300820f2c02483d91f162f3477f801700760014261820100b6018c10f8ee10bee0b6449a9609107a032444b802d0d2a01e4005405b80020034020804907b23e2c4148017007600140728a791361003602083cb00020f647c5800d04421d5c02cc0090cb101060008005098600dc2ca85910a2e22fc44283a10bde3e32005cf2100e63de2002c049001a0014368800b09a6521402c81730092010400684d3002e035c0f9802c80b30164024800d002e035c9d68041000201d405c802d0922016c25d93f91f0d0166024804100b201dc0b2809e80b3003426986d1037a5212005c0011d722474002804907c2015c0058ed10c1e13c41df400b809224740008eb900ae0f8401d8017000a00342ca859107b2002c25581d912d605a46ff813708ed002e1ec85e9123a000475c83e1001a16542c88517001622fc75388e519d22d1c7588e271d5500162c985950b22033c76284ad00fa3b441ec80590a2e001422d88ba80fb24740008eb905ea094c75e400b8b2a164400540598b2a164425685170b26165445d88bf114e221424385b90741002eb628a3280030164024800100160602000c07d079e002c2ca8591091a223c45f8001123a04a4462873f0a3500060058001009202ac4928ec4815701f41e7848d277e21fc44788bf001600342ca8591015612ac2698a330a2a3a9c39f8ce91d6102ae24693bf11c2181403e800b015602b40678eb10e7e0834af540ad8092003467489251d4d02ae024848d277e238443f860500fa0f3c0058a330976036c05589bf025202b420480491fd24fe476940db8e7e082caf540ab801601244928eb080fb02ac005c059000201f47e2880d1fba084c25584c9001610247ef407d8b2e16542c883cf0986145c03e811c80b3016444e83e500b23f7c1e780490b2a16445e68f150a0e223c45f80cf1da6130c28b40cf924a012202cc0010092016443983e508123e6420b81db1f91016600686d100b2102444880cf099e14b2067c0491ae2510403d801700760e8c00685e70ea61d3443d92330cca26040674059801a1b4400b85f90746012402c80db2c9a35c41f6947f052e553206dc0490746003436883e501f20534b2280db0456285a0a6c049029a05ce03a80770379053600b8049007600342fc83a3246624eca2087212cb903e600b803b290a085c43c93f702ca48cc02884f2815b012475e839f1d99016602483e5179a000400684ab099e17bc20b80591fae3c3c01b83cf0846141a02cc059001a3b142678ecc80b3003426a84d31f91002e0248fd7073e3e6a000c5970b26165402c84ad079e00042448487000a002a000c5970b2a22a4455888d110a0eb41d785b700010166024800d00b212dc2598ec902e63f5a02cc05917a602ae0c8804880b322a44468507091a01244068f0b1fba0f945e6404980b2012420d8fde809302ac024817b00b200cc2cb85930b2a12b41e780ad0912121c005c00b0b72108c1d740ad809205ec1e780ab095a016401985970b2a22a4455888d110a5a7c1d640ab809205ec00683b504720ac40a680ab1d8a3f142618213079e3f341f285f9015901261da8239056203e42d684290e6a371402483e10e4d05362948ddd143502b607c83b5056216b402c8593015a37cc9ff814c815b03e41588239001a16542b785710a5228c40568df082f7016420d8f8c81f305ec07c838700b105ee19a80f9076a01642c8840b0836024c0bd822d08e20d4c58c417b80b20cd4049841b056203e405583b5001a16542c88017045a2ce423f83cb076e08e47698f8d0a520fcc590817b165e) (ReplayFast.packedGroup 6 0x1d045158be7058a2954503407d8106025c09680291536002c5f79847119a21c434e8a8708da2134bb98c770f7a1c5c38c8beb17c2548403e8133027a041c5f6944117ea289cab08be881070ccc04b869d150e00a4096835d06c2020a03ec029025a025c34e884d0e322f843de87111536002c5f79847119e2404468890b119a2a1c0d387e900fa51045fa86e906c21e540558b77062a1d1a03ec333119a069c1ae8323015500a6005812d012e0a9c563869d109a1894bb9802918ee2adc18e80c7159a1ba40a8810700fa1d1c488890711aa21940678ab9064605fa067c12d0e321ec455d93a706e20da40a1838d0556575417b80cf030a05f42a2839a80fb04b404b82a700162b1c34e884d2ee631dc284850f0a2601f20a8c12d012e0a9c0638acd156e1a74426831d00162b1c312977318ee32fc656867f0a1201f655e807d021a2b0a063c12d012e0a9c55b869d109a0c740058ac70c4a5dcc63b94410fea47ac0838395157619fc191807d15720e941968abd018e14240e08ac2818f025c34e884d0c4a002c09682a7158e0c74a2081070cfe01f48f58abb0fea0e541918ab9055a50fc7329295158a0ecc3d64083a8822fd2005c083012e002c1539469062a5114400869d025a21343128323278a59ac2d88ab71572111455f85450e321a0c66b8acd06e615c455d824f1589020e04b800b054e5114a3488010d3a04b432c835101e6213455e83231572054455f84510106249c56140838e32142c449400b825a031c5fa809717e61fa4a22835b02d22a6c5ef81070dd2020cbda8bed001611d2041c12d018e2fd45f9946917be05a4083944506b60c5404b8be901da15ac80a808302c1031e0968bf3288a51a4a208373020e2f8c5ef83232c0e2a6c0058be102b2064204bc12d012e00245f8409783b20c8c0db81d9071635fc0968097001233dc64e831d06e2041c1b98cf9195e1c6456481a3030619641a88cc901e627d40a8891119a6206c05784530126031a0c1c12d012e00240ec8d7f036e0784bf88371020e2b240d1838b19ee0dcc67c87e3193a1ba41ad93c52cd616c42228cd30a8a02bc049818319da25cc66d80ed0f6507860968097001235fc0db8ac92ee633dc64e831d06e2041c1b98cf906b631dc6568cbf117233242848cdb038233920eccd7f025a025c0048cf7036e327418e8371020e0dcc67c8c7728d233c46568cbf199214242878ce519b60434bb941b79afe04b404b800919ee563c657831b18ee06dc67c81d906d2041c1c981e12ee61f2c9d48355032e0a420f0c12d288a33c41c98c9d0f9a32fcaa6850919c90766155812d001206dc67c8d7f19ee563c657831b288a33c41c98c9d27e61f34374946319ca55249e6873c836f47ac04bc009025a025c08394411afe33dc65d8cf9036e32743d88323195d06de0968cbb012e041ca208cf91afe33dc64e87b1195e005c63b977302ff4dfc36c951a812f00246bf8c77025a5dcc4268cbb02fe33c40db83e903b2025c28785090a26336c6728cc9021b04340e041d9825a2b2418a83951b4e1fd467c41c1822e001c48d8069092a25c20dbc00714a105fe0968ac9034632ec0a99469288a0c8c5438383195e581c6418190812f04b456481a31afe213467883e90fd616ac46894e3121605fc1ca87f5012e33e20bfcd7f109a04b41918a87195e172410195f882a305449d4817f14a105460db944102a105fe30a837302fe281c0dbc1f104b60d244b2417f8cda193c1a385be80fb04b45ec4019822e0cbc27e89a90b5d0036006804b124e522c2e786190b8615ec84a86fd002201f4210861e801b04a40068019072a1fd42c64019825205d41c6400d80aa00f403681290246005c0db800d003212144b5818700ea0dc40bf41b78252048c02a83bb036e0c2c0f741b78776015401e8129002e09ec0db887904960d5c0cb8283051202fc0878d7f072a0e345b2948b0f961fd42e185cd0c02201c1ac853f212a0e0c2268401048a07049b59355265e49549b486c10bda215a0e0c19f084246341048556836f0eec091805510ba02dc08789288323002409687f52f5a1dac484404b822a012a0b9c3df0cb103d610382d9038101f66bf812f072a1fd43e687e1071a0d6c0049469131a2a7c60e8a771842306c0d3816516b20a942b28c9f17be233446788d506de21c43ba8901181e2c445a2809d070a1dbcaef8671011e4cdc3cb82ab0d86032c07a94cb103e240c22c8a9900f900461ca87f50f9e35fc1c680092a360044a748987291603cc0b9817baee60dbc0ef41738e020a42008d51b1afe0e34004946903c200441b78173067e281c0db4011872a1f3c0f0951b0fea35fc1c69469032205cc7cf817b03b22964222801082e7500c0b94191aa3606420f0d51b071a0024bb9836f072a1fd46bf819102f6077e1318a3f14861ec40e941d9801251a4625951b072a1f3c3fa838d036e3e7c1b7819100230044095819b02220a3c148870f044a09a49d48069152a1df20dbd40316cd0646380892282f70e543e78d7f28d20e34004870102f50606a049095161603ca0bdc181281205ec02a80f28303053c2b4957d000e0c740f584411cb905eea048269125203ca0b9c14f025a0c5a0b2c165072a1fd41c6835b1afe51a47cf8371025a2fbc5fa8bf306ce2f8c08a876f12f2551c5f44165872a)) (q (ReplayFast.packedGroup 6 0x43140e2887681df12ac02484c301de21440e2d4410bad03be0b481530aba03bc8e44197828601241bd802b2942047c04d801700ca00b406483cb276e09140b481970aba307c8e797972185065e122837b06024edc01583cb1f3e012408094a1023e026c00b8065005a03240a18175024e0a5419583232c0605b40d08153032e07fc0e288e913d65d2a0ffc15f03fe24544f5893883ff104c20190c921ba44c417081ff1c3610dc121825122a9065e122837b06024edc01583cb1f3e012408094a1023e026c00b8065005a03240a1817506560c8cb0187d30b0253a40794175865601240b481530c9a29bc48a817528823c342eb85e3095607144bd414386f600ac7cf832b0646580c1e5824507ca0f840a181972882012414080f31b010a0625582e30bae276c140419782860dec01583e52e960124a508f9f024e040408f816d034203841f0809b002e019401680c90796054ca2083930f9a55341718197038a102486442e38956175c4354197a182270c8e0414386f600ac1f28f9f06560c8cb0193b701e629ba09ec59b124500ae7cf837b276e0c04024816906560c8cb16847f08ca04f40ba81430056267c49380f2827b285c1bd813d056a065c413809b0d7505d64ee960505e5059e0b3927b05c6095a0b3c2c90dd503eeacd947c809304a407d838d02ea059c09d892500910b5ead9855100050b5663b866129ca25b20a4c0cf10a50096012814881eb04b407a42c589a2148a0cbc1970695061e094818683c718240f142c388ba1b8a0a4c01b02910af61e585bc857312ac1d34147803e051a158c193133506d60da863e855b0b1416e90b88473090c12b82c3029d06ee0dd80cf047240aa14ccacb06322ae20ccca070332379205ac001055a31d414c8c6d02d200245588b6b18e2068c3f2812f06d60ac462a80b510d230e2158c7e5053231b40b48b6b1562068c400897318ce19cc62f8b42855b0a6424e8c6c8533002414c82ad19f62fca156c0092f7d0a6661c85a100122ac414c8b6b02662edc418835f025d0a66000858f147e04bc2c78c710532510463a955f18721dbc1b08ab1034e0a962b095668533118c55842978fce5df2149c19b012e1c0212dc9872035072ea348212836719cc1d54075835253946bf80750eca01dc0b28d71039602440d941cb862a51a20d9c47f08ca172c26b91ee80eb06e405181a902ca24941a6831500ea088ca7284dd09fe35fc0ec40758372028c0d48765007624941a684dd09b201dc03a87ab1afe1dac4c381b282cb35c40d4825b0eca0884a728165039628820b2c3e502c9096e12d876500ee01d44de806f25b5098e1428d8084b71d9403b8075137a18740d48a2100d60ce40e5d53108fd06a60518765127e0f2c03a80770ca609146888d712c9a098c12d8c1f09560b9c0e581a8850b000c261807284b7091412d42639a221d94142893f00ea01dc3298262850b35c4adc8925129a001c10383cb0812104c1498fcb22420a14894429388124c84983828587ca0e0403742638796028c1228d710eca01cc003816507ca01bc10486a7095e1024956425b8796001c12d82c101b20b6410390ff1b02276c36984ab0b09096e1e581b91442000c03983e5098623e46c0425385ba0b6c86441b78bd206da127c989103908fe13a93c3211108ee7078b1f053e34aa11cc2c5202d077e0ef83cc845b24a4145422b825a3342109c00908fd080e06786ce83e709d400041f1a882124a081c36f06fa27c204bc0170206257c07e809683df1f8cbec8796837f1dbc0df809c83d70af443341e191ee5d0a0eccdc71b31050e2338142838f057cb9a82d9058646020e0c4490e0106de1ec8e272ab6091a0c8c99912bd062608a9714830b0194034894a83070cac000417faa3a3832098c709307e090a053c2d705aa090a001c003026205fc053919d1e6a5bc431992d125a60e0495783e11c2e4fd2053c03f014d05fe79a817f0262000411194e528d212e20bfc13100065b72098c90525a605fc20b84091e6a4b3c95c8d7103b604c45df849a82ff4b4c20492b9120a35c413784b0826305fc9698409082e3cd448292b9259e01ec6b8813103b505fe00b8f3508fe4b4c4828409257201ec2428d7082cb01ec510415988c638da0a8d425087e509c0bc40c78b9a171406341438c5219649a240058862001209fc189027e31a209ec2b50db60ae2086c2df05c2090a067c2db05f9031e32b94e50ca102ae1218193038d025e42e834e8107401c20d913880fb00fc0d88999049501ce887841b1ffe00ec0398409220a01ec5828d7130b606ba039d10b082e443a014c33102a9002e03580019afe025c34e8c77025a002cbb9884d00522fbc00085090a1e144c5f58be9021a2f92000c029025a01cc5f1807d005204b454d800b17de069c04b869d109a2a1c236895d17c21ba40008323071a05941ad8497020d0006096802900e62f8c04b869d150e002c5f78a9b08da069c42687bd000247ac5fa97812b920c540b2810680031f0c3df87bd025a00a40398be3012e2a6c0058bef308e234448588cd0d3a21345bb800100fb47ac5fa4073812e04b40148a9b00162fbc34e884d0fd2020c039876f17ea51040838133106101ce03e8083070a025c09680291536002c5f79847119a21c434e8a8708da069c42687e92ee601cc35086a30d06) (q (ReplayFast.packedGroup 6 0xbc019804104360e34019802f008209bc10d81cb0f210106a048b4701e600fc6bf806d2f5a0074028856300820e34134804680832d1c01f806d00a2158c29e8057003a42542e397ad1afe5024079812900821764023c36f1696077a020d44507261f34aa6814d187e12a44ad936e806700bc01f803304de09ac03590951afe5eb4032838d0726170c2e383230f961f3c06e818103ea0a340a381de806700bca04803300d635fc0c08065212a170c0fa80470252171cbd68041007e06c400383e7088a014ca22839304ee1f343e582250ba655340168079030a557c1aa89bd27e629c44ea842d09ae422203cc2b7175601345a6405380d600bc0198d7f0302019484a85c303ea5eb41b781df066205541c4404d816a022c5cc4047af5a0e341ca826906de1f3c14681de806700bc03590950646043c02585c7071a0354a80402fa6ae5d043b09469001e002c5a3803326de04b44ac9711005d00ce3538031825a053a017d469025a053c1a286a726a24b74916847d1bca0fc411597e3005e0a7c14c8cd8805f2ad463c82f10b81003e9b8800f005e00cc01883cf263e015c52683888067011c007812d0066479c9b88d8105ce5e6425d838913324ddcb5585d51bc5011e017803323ce01340fc820703f64b7c917857b03ae00245c04031a6a60f549b8402fa6f24dc41ec800f2166013401793530d6e5d5c0628b1a805f4de4026802f0c0e1814917931f000e08540e5402f8066479c00790b326f20824018812d009a2a0c39882d7030609e419597ad064600ba007c03b009a003c49f80a10066479c026800f170648bc0fd803b00da01440298047000e4c7c096812904860b9c166825711d200d40fd8609025a03c444c827b04fa20f493093b313560202007c12d0066479c9b881f9001e04a4110824326f205b401a8899108a221c1738246801f018c01991e7009a4b7c03c8bcd001e0b5c03e803b042e19ac067812e80f3249401994e525be479c38080d900f231dc1488cd880f335fc01991e725be03649b887010076013403e80a704da01e40d78764814f48bc930828b04fa3404a3485131a1101f606c812e8067013409694090156086c96f82d70ec205d4665812f006642cc492826f014e4c12019c04d168e48bc9b894090156086c3b082d702ea2c740318033018a102c0be9353267a0b9c4cc815501c201f20bad37128120f649bc408784d2021a055c04d168e48bc9b8940926f2181c079803f000e01b40558129263e011c00e80512dbe26f412182e707a6171c01b8247187a21fc11e84a881574de496f820502e9013605591e7281202ac8f3817902524b7c49290b300664de4106818f26a60f849b882d702ea4c7cb0682110c0a238491793b3036e01341c484192d725e649bb87b524c1063e0bc8925082a42ca0bec21b043e4b7c0db937882f305e4055940923cd05e60bc806b26f24b7c106817482f3090c01b80ab23ce5024ba0937926e20b9c123887f277e4ecc0bc817d04ae4de4917860700ca01ac05591e7007e0f2c0798007263e01344c981e52d724d941768a4924c105f60bc922f0156479c173940904e25d04121803700d60f2c06594a705964c1413785d901e642cc930800700e2078c98f41798156479c9b88243006e50249bc82e7048e21fc9dd96df0b8a5d041228271024e00fc1e5892104aa09ec12b80cb294e0b2c98285d9140e4984486933d0fba0ff2055c3cb037205f496f812926e2063c0bc80ab245e075c12b418fa6f205f496f812907960b9c53e417d831e081c18a806b02ea0f940be418f862a01ac0c79379041605d20c7c24307964dc47e581fd245e012c2bd417d924a1e420bcc3cb23ce04a4173848f146505d616b8761016905b62f897c2829f060c0a7946919e1053e0c1816d020e510467c87e70b42000464e806b029e01245648cc9068a240c0d395d319ca233443895cf071a1dac67b835b06e21f344ae8717197632bc056810f2e660aac644827f306d05b656480011afe0cac1c6852b06b6062a0a7c0011afe33dc289806b1991051636782032365050e0a7823905b60ab20a0c1a3012606ca09fc1412882151493c81410a8a04fc0a2804902fa0dec0004141828256143c14141af5a000209ec37d0001047e095806503210406024814081df510438440bd8a1256aca5782d081373e7c195809b2c0a01067cf832b01360c8c1bd93b7009205a400b80c908f603bc0808041181202f42168663184a29c42e3944103b904067cf8323009204f40c7892281df03241bd93b702d211ec04d8f9f06460cac02480ef03aa040430a40ef81de03241bd93b702d211ec7cf832b06460c04a20836901e637940ef410186f6281c0cc8265028a05e2077c0c906f64edc0b484b881933e7c195809b005601241bd94a1023e111c4ec409b9f3e0cac01583cb00920deca5093b7060209140b48101023e05b409381a1013602fca20839304e6112c23d93c30f9a001caa680c9122a46fc9908193183d0326a748987089d026e024837b0056528408f809b002e01940168f9f024e04040b68301032e12ac06485e311d2265438540c9832e09141bd8301276e00ac1e58f9f0092528408f809b002e019401680c9028605d419583232c0605a407781c50aba44d449c8193288253a20e2c04906f6057c2558f9f03fe07140c941ff8092) (ReplayFast.packedGroup 6 0x3044a34881120f62d4a062cd7f004e000403a8067154a0a7c5fe955f2f5a0c0a03ac0270002019c6bf836d054e01d4aaf97ad01c901d61918067054e009c000836d2abe2c1ca3488111f3e2c6458f8a9300ea0894189886c80eb3e7c5498811163e51a458c955f160e281c9c2882b15d5019e0968b1b029e009c6228d7f06da557c6e88067140e5eb4707807528d23e7c70393851b4e2ed203ace0d1aea1ec41918dba80cf04b40a780672f5a383a033cb1b025a053c0138c4506da557c6e882250056212c5da4027a9ca03ac3b587f51b9635fc096802707e2332c05f81e7140e282c033825e804f03ac3b587f50fc2372c1ad9531065635fc00b8f9f06de04f406281e72742281c081822504d2039407380751c1e38446de8dd508da051c01340e788ce039a03ac0e5034a005c03a8dd11ba636c4236814712b901d62b280171056038c0a3807481cb2bf458e8aeb160e1ec458f40c59afe08ec4a7814b029a20ac0d2856500ea06fc37487b101ca04e4062804b15f904f67038b1909ea0a7c0f38d2481d71dac3fa95310656372c6bf9385027a3e7c1b780eb0476253c0a5814d1056381c58c829f1a4905365498bb5053e2e1a0a5cdd1160e0a7c68b40eba70a0cac7cf87f506de03ac3f0801703f209ecab193a1020613d40d281470b56234446694e31136052c58f8e0f1b7a37bc6bc8dd51e220c64afc8ce12ef1052e0d2814b1b76352c6d88e6315f9052e2d588cd0e3225746b58d75150a35620a3c50f12ae36d46e68d6d0f6237ea09ed531270a11f43b587f50f9a0cac6bf812d07e2324c6638abd199a332c19b9563034e329418c895d258a096c4d74131969e472208dc51f2f72152c2a68b6c820b007408d83c481e317949dc884080e301c4aae96b281db00f433540eb93c63822071c1a503d501060208a6481c307448d140dd85b20b0487f40c9805a21745a540c7802e02fc1a18b96817300f40948017133210b412540af8326222a055c66d0bb502a60bd83cc814f5d3c14640a18ff61fd40ec408b87724062012c009004902163f58743295e16a2040c4cf073d011e23d804680fb35fc04280011c7a363403e8bc92f5a38fc045955f0102375c41587b11c6e56946df408b810a0064598829b0181021601880852f5a38fa042c08100fa2f2459895311b9638dc1b78da71bad020e42e8274810354bc0ac8b3080fb04b404d8cda80f3064c81340778f1204c2002c92f0cb6041406b800480eb05fc58e4053a70a0af40968b9f1995011e225814a804b010401283e50eb10106b169469004b010402384b9004a000404d8052804b00ec11080a100f6052c01281770719009610f803b0442028403d91bf0296028c40885890b1a249403b85f9099e009431e807480ef1634255821f00f646fc11081f9025a285403b83cb1b0101de2c4807b00ee4c840fb8d7f1aee267a029cd71035250248df40419afe12e4020822120ba087c334941b008e0864029899900fe0214041828b04ea0b6466c405389720104a0d902500d6031c39296ab07fa3c1c0318221002e1a94029860f078d014e72284410382172a020c4b9002e506c392807900a600540118d7f0d3e3c1c1fe96ab2aca0004020821d137a04a450880e2808312e4a0d872500f2014c0118d7f0d3e0ff41338a17003a005c24280810b1a01f42fc804081032044000407d8b1a06447af407987c628bc32a8659127e5aac5e5405387ba014c6bf826680a712e4a04941b00a615ec22f80790c8a18eca4b81f280f312e4a0486a5008e1a7c392941b1e0e19a41e5801700d201e4117905d0ca607f47e5808280a712e4a04866900a61ccc4e681f280a72f0425c87252836005c34f8f0700a601e6034822f1379014e34f84b908be1a9400b905d03fa02d439d85350bf21e42023c4b9089611941f195650e6601ac034864d008e0874029845f03f619a2029c01708961194034804700ca0f8c25c806b1afe1a7c21e89bd017234440648228808f119403283e3089612e400b8053008e12e482e846500d6193425c844b07c65594399820108bd014e232806b0c9a019403484b908960f8cab28733002e01244d88023015205ac82e4047ac9a02a2020c1c11479008602482f8803301e40238c53155e068c6bf80b5003230dc0208c6b0abe246446787750042307200cc0411afe02d40238c53183a1bb4076801918ba141455781a302a631ac5db855f123202f44688319116230ac26683970902120c21c8c648033010455781a3008e314c635855f00a631cc60e80190f1a02d45db89190dda2344467890b0eea1fd466a8c3706e60e5c1c88c2b062a5d4a00ccc6b008e314c286850f188a006405a4053983a31ac3f3804718a6157c08b8aaf03460dac02980b51796103424083a300fa143462284fd189a312c057959d193e1efc46789010ddd01f643388751389014e0238c5301da0dac2af8aaf03462464467877501260582023c05318e601e4023836b1839011e0238c6b00a631cc03c87e703162aba03cc00101362da2029c13d07ea51045b48047176e30740298079155e062c635407986be03ac61b4053a8822da40238bb7155e31ac2ba8c65026a056c418404782d22da4020c001288a200455781a306b60df41b78c73183a30dc6bf80b50f6230ac19181150b6204ac2a280e5037d00ce024875c805f)))) (q (q (ReplayFast.packedGroup 6 0xa7c63c405384320a42023c06b0059006e4a38ba90545005601682228027021400a8931004a00640428013000e0412009c01b002a00040428231044a004c5d589fd00020214118869b00c200441c5832301fd005600d8001010a08c46bf804700124f8ca74826702e60aecb7289db055e005426e94d30ace30c462b8b6118a2067c07140478002021400d8231044a11145d589fd055635fc05a80470032001c0298c6f010e14244ed8c6080a700640008085003608c41128445175627f40098d7f016a014c61a8b5d0aca327cae488d50d4e044403083150021014e6bf80b5003608940008085046211145d586e9176e27f400982ab0ede60dc43889170f2e1514029822700c2012a043cb6d149631ba030c085007a19ac06a9597010e07b419180fa808f6194042401b810a000400d94f7008e09d409e96f0808f004c3b2401b810a281c009801b00c20f2c23d80191afe04b402394e90e1229d4bb54047810a281c0008275008e00646bf80b5025a023415c8d812ed61a7ca0f80f6811b312c00c93530ce603d49fb8b67184101860428a071afe009c32c806108fa1c7a023c2730001008eaaf86ab07de0e3200dc0011afe33d4042801300360a2c05d80ed2abe4f8c01784dd0f49006e04280010036557c00e401b827a35fc67a808503da006c14482930f4a00ba00dc13d010a5d3c1474013810a0004009801b004602dc198823312520c1449f83cb008e4ef42e3955f0575011e04280b7000208cc6868a070026006c011870f066204b44a0827300f611ec02380f714ea1462042c009017a51146bf8a3f004a0214000809b2f5a290c535808d0032281414f8a8b06d6007c9c586a72b9102360468323004a580c079408d817a0e32042c085017a4eda042c113017a51140428c7b15bd02166bf8a3f022602f4000838d01365eb418a8323148629ac374808d15c22a3c5688625034a0dac2b28719003e0214a7486a92609023605e83930f9a000453597ad14860e3418a809b1afe28fc08982a7011a32fc2848b351a69044e05e8d7f000202d454e8113180a002400c846d14d60e3404d97ad062a2d5c5218c9f06d657242b288d50d4e0442089d445017b02f41e641118dd2244448f824128e502f6004811100020dec1be836f148602f40898a8f053a2a5a089cd7f147e1ba408c829d161e1ec45818323161e51a459e8b4902262cea08cc6e915a61ec4568832328d22cf456f8adb0227142442c40bd9afe28fc374831d054e0a6c0468d1d0f6234540d1829b054e35fc51f87e3064623eca348d3518f6159405e41118002044c004801906f60442089c0091afe00041be836f02f6290c1918d7f016a1ba40e9801928d22cf45028e630b4e2162088cb57053e2a2a082c44504c1007615a82b7003a5a1207fc923050e0e9207bc3c9237d028e051834d01eb34441bd818281cf0024b164017802e30ea064c0170191038600b811e81bb005c0c840d7802e1212066c0170bc1030600b81868173005c58940a9802e257a053c01712ad021e00b811280a7046c634854b18c5014600c8c21153e2d640a08c0e809f1d5406e80e08087448c1e783d9224900b6021838d168e50240798043005a00fc10d8ce92dbe35fc7a28a170b8e1aec0048393287e00bc3e687a52a9a12a2021cd7f005a00fc5a380432e82086ca0485d9142e03cc5a5800900960dbc1be81de8087010ca04802d0e02065401f8017001251a409586bb037a0e5408887cf009e4ec4043803f005a1c04a04800928d2065435d81bd025604441ca87cf009e4ec41bd87f5008611fc02889872c3e039a028cf5f0e49013e00b85c30bfa0734b0f847f08d6014a016c03f168e04a43b3940901e60024016806d039e4ef4126804f00a209a42e3828b12ce02a2016c0630ece04a4492803f002e029c05c872528360b144cc802d049610d408283c2817304a40e540a7804e04a4a04871f00c600240248925002e4094a34876b08fa1fd405c9089088611242c6409f89a6022606b80208103057c00f91ad07b2130c53e4045808a00ca021c26f01fe09bca2b821128aa171416a80432d9602040178769014e33cc66c86e90455020613795cf28ad00a60bb8164803f4c04014841b003e41c2014d30108264bba00fd30100de105c97e814b2602105c97e806f00f64fe40af80370bde04b4044801f2606020404f92f5255212dc1d08889108e03d401491aa803f007c3ef91aa813f4c0420b92fd00de01ec70d8e010e9e1d94a2087091f720572014d2fd00f64fe40af8089003e4c0c04092f50086027c0a9802907961402014c32111ae009a00fd0712602279c920892502be132c02186e100de105c03d97b125fa027c70d94dd003e0b740b392a9027a00a4902827d018215dc1ff8ddd0baa2b5a00fc07b013e054c0af84cb0be6007c07b842d04b204640a588c713ae49ec066961b25e9052e1e581da81ef054c0af8037284e054428f852908ee4bd41e580f6828f4d241e79312827b083c17740f7896e033407b89d682071dbc0b840eb8d0224aa073c71f004d03960358026818b071c15f807305be0b248bf40758da6062409540678bea05b2015c4e704ea08dcb2940278012019c013800100ea2a9414f8bfd018a039405a95a50fd2000414f8bfd2abe00ac6088c43185e2d7c099835f10610396aaf8301064a) (q (ReplayFast.packedGroup 6 0x4e009810e807f00fc026d7ad001500fe25581530b1a000c28787310abe012c02b804d0ce600fa026c1f90099015e02580570392308202bc73109561c243918002809b00bc09680031942308457d80931b960d6c1b795871ad1012e0ae812d029e000c0258119009a04e41b7837b028e369c0a6404d800604b40a7804b0232372c09c80852abe051c6d3809b0299012e09697ad029d000e0258003062a01344088da8809b01345d0813715ea0a7c0a08d092abe358a026c4730007000c60d8137054e2bd2001c32b1afe008c09780030c5e240c0118d73009a362c00b8051015206d410b824904ea326a028c0030046015c031805914c501360118d73095635fc0308002809704b464d402faa5e057200dc0c7003500b68a589332285006e6bf8d7b292615c400d846f004a51143d5802f00ca00b40b1806b0542012c07a8017008d012e6ee83f9015601a200dd493004a005c6bd9607288a1eac3d181050036240c05e809108d2011a00dcd7b2926041401280172c0e511401681630f5615c43f9951f09420abc025812b1afe045402f825d2c72050c0978b9b15de024c00d404b9af6524ca22802d1afe049c07a8105004a005c0b187ab008e2f542e685d500961cba016c04d002f005c016404da88a0df46bd949301fe1f64a2287ab2e7a00943ad80478e5614841c4812114ce1922022c04704ed00fe384983f26ed00de01e8699017e3794068805d0e1d00be00b802f07321d840358011025d00be017803703561a9c1734037805e008c06c812d0ec204bc0338023040e03640e1883f10120f2c16b81ab2c8e1cfc39c931908260f8403c402f804603641e58e5880470f2c011802f00e600dc5198889108e04b413188cb004a27dc01b802f079604b413180250046005c60f81f90002001c10483e710c20264506804b2c2d00de01f81f9005e01cc01b80230796005c8d185ef074222044048413004a466c8d083e10d4e0baa01fc017008a00fc8cd40459afe1114022802f0e0227642fc815902a203ea022c025002e0f2c0178073006e008c8d185ef0742221445f80030ec2205428e85a1008a038c8cd4045802e00fe8d1809908364062017c03d0046005c1e58065024604b401791a3183e00fc96f82cf24e200cc33580e10ec64af42059066807f00bc091803f01c2135495e840725ad00fe01783cb002e008c8d1809f259628cc43f88a7025a3604024803d00060eec32d9271033a582c95984e307c61fbc161402f802e01ac017808b013203da017c12300ca00f401780cd0ec6038482d402f805e24945e18d7f0e121c6ca40402f804600f4019807d124a0f2c0118017005e106c0dd402f946622144798889108e307c41186752096263c8344023800612ac142802301121b2a011c285000612b404f92cb0836249482f401781da273c011804d04ee011400b802f06fa01ac6bf803e809b011400b8269005e01acbd683f5007f012c01f4045825201ac00b8045049a2044087802f007f021c3d2401780a2005c03281b4802f0144134803f00ca0e3400b85d31459005e0288269002e0e3426e849f01be26f40118269020201aca048225000e02146bf83e704620a0c22280f3288a5eb4087802f009a2c045d540178f3a29c40288017046e0aea028c11d00a229c405b836f28c102de0288a71004600fc0358065015203745079055100a0212028c051016e0322028c05101f301ac0424051807e014410881cd0dbd014603280fd015220141a780510fb20ec2064c06b0e020214032828f045a1f64a6540b7807e086c04281650252049c03284dd2dbe170c011810f005e522c0648331093205542e280f90e6e02da0b2c21b1afe043c04380b4823b008c13b40f781ee42fc08e407b80f650546b8866d1b5605dc02341618afa05842d94051810a0cc411989288013002402840418012010203ec00900f90066004801880630024018402f801200ba0a7c009029d058600489e882bb00242ae415b801218a20acc0091955054600494aa829b00245d1414b8012354a0a3c0091ac904f60048d828273002457b41378012369208fc00915c1046e0048d1c823300246d64117801234f2089c0091719044600489fe820b002423c41038012367a07fc00908565ddc2b8847a81f70a4404240d784f2002a05cca0d05f60072023c2730047011c042826b04de198c2e185c70d56008c1c9810f0f9e61b203fc0d904a6479a034c06900ca02e44de981700fe005a04cc00901f603fc23f80d70132000207fc16901f706a46b88b5481db01acb0240e585ca01ca071c0092825031e094946880ff01fc4de40bdaa0a1e6c1f540bb86ca040a03bc4ab00ed02de2fd8648812305a404840a186ca04e2046c4610549021e0fc818080c30f2c09b402b84ea03fc015400b83060004ae780090015014e31180e4802b144c072400b80c2014c63b8001025a51a4043800b002a256449e81e9022e025c3594087825a053c029925b001611fa030c053000204b403580270012053ca3485a31afe5f8c679822b0a26188c339936c80a7000409694e5029e51a43b58d7f0f9a014c399822b2fc651f403580270a26000c0308cd880a7021c0008c770336014a043cd7f0b4600043b5946929ca31dc09686b3007a01ac10c8063018e009c1a2847d0142025cb4681e1028d018609682990632) (ReplayFast.packedGroup 6 0x4fcc255832901de06b2014c1b9004a5d2c002812d0006000401a82df1132211441f8887101200a4353801905d2085490184c3048d00a604092f88043003c0108029004e0094021832b000d00a601380250076001400182df06560aa2010c003000a006c03982df004e274c012801e803b002400ac925001f00140dc80d68013001409680030002043400483cb08663602004c005000604340dc8009004e039c00f83d910a1001600a8129002a003c00283cb025a000c00081b90046033c6c084ab124a01ac00580211afe0214069871b2aa600dc0264015800a06e41e5800f002a0094096800300023604255801d003235fc09f8ca7046900760358004802b04b400180010039003e00781290051003e00283cb025a00046c084ab001e03d400a82b108360b9a00ac05b02dd001600280f500060014094801501ce009c018802f000e106c127402f8656001200ac0050372002c073801501ea28345349617064e285a00ac0051afe002c09480f50372283413a80470f0a085405c4005837200a401f81230016009c00a8d7f000a1c6c492802e800b0124091803d000606e4067814900a20f540668145000a000c0678040807f00a400181b9009e104c0e58626805306e4007812300520054005402981aa00f401980a90276015402e400f80ea000c0dc80d9001e01cc20b82e525b200a420d9068806306e459f83d9285900760dc801c805f031c1098724803b02bc6c0401b85a600ba00ac217010500061048d7f000607e40dc801b00b203cc02a806d007a00441919603002a000200dc02501e635fc0fc81b9000202141038023002b04a419197ad2abe000c00e8e75130e463a009c0852a6235fc00980310029004e02f80130035005669f803f0029006e6bf804b025a006c00a8053190e053c6468ab502d20504083401580620052029c085009604b4a98809b0036350456f811702822e2a00dc01b010a0cac0598ccf1022041c1ad8c87029e2ad409987ed1061012e6bf8d1f0062346ca988084802b00546a34031802a00fc025809b1722021418f8d21026600c43f5832b071a0d6c418404b807e00540968c8c807f1fd43b58084806300540428ae5025a2ad41be8cce802b0054018812d156900c600a8ae30006047c23086732b92026c5474015807e005404d812d1915005601f8015013600c200ac0850096234448580530029012e23681a7052d00560428015007e000c3748747062a3e7c005403f834e012c5c7811308da03e45c38623007e015c3e2945a8097069c042846301260a5c096843b119e2404030804b19160c7c68f404b8ce615940254061810a00c418f811a80bf04b4643405d86826144acb40578a261d02026d089047e31dcc35404b9452000a01fc6e9000500be16c815e801f01fc8d180e525bd00264c180038012000c01f802f02d20534007813d08de009c40080930b620cf400b802528d20cac051815b215e01bc1ba824e801f0024007807d0096000c400802f083e058493c814d0a8a15bc08180b1026a232441998532be9012e001801b00ae308408c82a7005d003e001833d003612ac384812f005e5114a34835b24f215140048111023200c43f1983f06f60dbc0a68147034654c419183850ede04cc05d80a1144a02140a58ce31202030c047827b01d20254007810b00e100260018169000600bc15394450036002ca98836f001100fe3ac8002805f00bc19e8002805f000c00d8afb005e05a42b68a90805f00bc191804c805f015c54f8139112a000ca22800328d204bc02b8a9f15ce0c6c38c81390c4a012c001880100362bec01f802f06de2bac0738ae901e61dbc9d4805d15de60fc28881ee80bb20044b9875918b2042202bc32b009b51a4001404bb0a6000a017c1390006006c57d87e5005e59ac5768673084a1a0c57986ad12e623d4bde8aee807f04b455b400380165eb4026800b0006557c009c36f1b960212001c01315f6012c0018a91034a2ba43b783650119004e025829f0016004c01f97ad1a1d013604d800a807f004c042800b0136372c1b78013000600fc025802f053e2e1467f856500bd004e009800b0a8a01341bd944108aa0292026c54500160c3c15987792da5004e005804d00ba015c030809b00250186153804a80bb558c02bc00b00ba015cbd68d5680af0174005805701362e4a02bc00b0006012ca1e805d00c2233c4808775119a09ec0d387ed005e557c6bf8dcb1a9204bc1ad876f00ae2d143cc9789125a1c54389892a80c3012c1538c0c80bb002c02e80612f5a012c1538c2080c3002c02e809b009601841538b5880c30174005955f0006012c13d803f005e017c1538c0e80bf50f446789010eea233443881a70fda2d143cc809d2f12577c04780cb2d66209442a405790e21fb45a2876f2bbe1e64056836500ad0176005955f0006012ca1e88cf12021dd4466827b034e026cbd695cf0ed6372c195812f27420d6c38c80a710e200fc001804b0fda00bc6c88b9b1aba2d143b795df0f3202b402bd7890dca519436180ea807f015c000812d00ae2adc01f81070956012c0018dcb06b60dfcae7837119420784ac98c9080af015c01f84ab0096000c04d8a91170a069caaf8b951afe5eb40978ba719461dbcac8835b071a0c54191918a80af00fc0968057156e026c5484057853e012a01fc03f0839))) (q (ReplayFast.packedGroup 3 0x3e007841b06c5000600081308027025c009401b84f6030200ac00110c5003e0008944801300040904005a3ae000600a80050372006c001802113f20f2c00480c5004a28ec007803b025a00040148d811266057c25584bb058e06b487d812521ee07c4a0a401b803a006c04f803d00661354b7395e901aa001400780db042e012402297ed0275006e0018005025a000401083cb004a003c00d801f05be45240168d81082e0634037807b229d006e00180050036008401183cb025a0004014802d0d4e00e426f8d81107e202431880f10e6201da016c01d0042003c01d8003000a006c01183cb025a00040dc802d1b02) (q (ReplayFast.packedGroup 2 0x1246bf800f0046000c004881100d60194a34838d072a0dbc3e6800d01e651f400c80b5174a055c5fc8c7f063211b44158c22801b0e543e794690246006c009800c801f04a4004c009000601ac0084009802e002404d8d10801309d413c838b06de2a04001832306560cbc032802b001e261c0fa87850011) (ReplayFast.packedGroup 1 0x58003004e35fc001800100b2001c0044001802e009400180050002009a002c32b0006072a000c00107aa0f5c0024009802e0052001c0250012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37159 : (runProg 6 (evenMask 217) (s37159,get4 s37159 0) p37159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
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
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h38 h68 h72 h76 h88 h90 h96 h102 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s37159 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R u96 Z3300 96) 127),Z6890,(R u1 Z3 1)⟩,⟨(R u24 Z975 24),(R Z4410 u90 90),Z7346,(R u24 Z975 24)⟩,⟨Z1923,Z5215,Z1923,Z1923⟩,⟨Z2594,Z5777,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z237 65),Z3633,Z7008,(R u65 Z237 65)⟩,⟨Z1155,Z4724,Z7597,Z1155⟩,⟨Z2083,Z5320,Z2083,Z2083⟩,⟨(R u63 Z2811 63),Z6060,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u76 Z498 76),Z3847,Z7106,(R u76 Z498 76)⟩,⟨Z1375,(R Z4834 u72 72),(R Z7730 u118 118),Z1375⟩,⟨Z2243,(R Z5421 u90 90),Z2243,Z2243⟩,⟨Z3005,Z6260,Z3005,Z3005⟩⟩,⟨⟨(R Z723 u80 80),Z4184,Z7216,(R Z723 u80 80)⟩,⟨Z1546,Z5086,Z1546,Z1546⟩,⟨Z2393,(R Z5562 u90 90),Z2393,Z2393⟩,⟨(R u127 Z3164 127),Z6580,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3413,Z6910,(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),Z4492,(R Z7386 u118 118),(R u68 Z1016 68)⟩,⟨Z1983,(R Z5234 u90 90),Z1983,Z1983⟩,⟨Z2658,Z5828,Z2658,Z2658⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3684,Z7026,(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 Z1194 24),(R Z4771 u72 72),(R Z7630 u118 118),(R u24 Z1194 24)⟩,⟨Z2130,(R Z5339 u90 90),Z2130,Z2130⟩,⟨(R u24 Z2863 24),(R Z6096 u118 118),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u79 Z557 79),Z3879,Z7137,(R u79 Z557 79)⟩,⟨(R u96 Z1425 96),(R Z4876 u72 72),(R Z7798 u108 108),(R u96 Z1425 96)⟩,⟨Z2300,Z5453,Z2300,Z2300⟩,⟨(R u127 Z3050 127),Z6315,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4238,Z7235,(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5111 u90 90),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2454,(R Z5579 u90 90),Z2454,Z2454⟩,⟨Z3210,Z6619,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,Z6937,(R u65 Z66 65)⟩,⟨Z1074,Z4628,Z7441,Z1074⟩,⟨Z2028,Z5272,Z2028,Z2028⟩,⟨Z2685,Z5852,Z2685,Z2685⟩⟩,⟨⟨(R Z349 u72 72),Z3732,Z7045,(R Z349 u72 72)⟩,⟨Z1290,(R Z4792 u72 72),Z7670,Z1290⟩,⟨(R u34 Z2150 34),Z5375,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u49 Z2920 49),Z6143,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4000 u72 72),Z7160,(R u79 Z646 79)⟩,⟨Z1479,(R Z4894 u72 72),(R Z7821 u118 118),Z1479⟩,⟨Z2345,Z5505,Z2345,Z2345⟩,⟨Z3092,(R Z6431 u108 108),Z3092,Z3092⟩⟩,⟨⟨Z885,Z4292,(R Z7267 u108 108),Z885⟩,⟨Z1812,Z5171,Z1812,Z1812⟩,⟨(R u49 (R Z2524 u33 33) 49),Z5636,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3239 63),Z6651,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,(R Z6977 u108 108),(R u65 Z130 65)⟩,⟨(R u24 Z1091 24),Z4678,(R Z7488 u118 118),(R u24 Z1091 24)⟩,⟨(R u38 Z2044 38),Z5302,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2717 49),Z5872,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3793,Z7069,(R u65 Z452 65)⟩,⟨Z1306,(R Z4810 u72 72),Z7697,Z1306⟩,⟨(R (R Z2188 u98 98) u108 108),Z5403,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z2965,Z6199,Z2965,Z2965⟩⟩,⟨⟨Z696,(R Z4046 u72 72),Z7179,Z696⟩,⟨Z1507,Z5066,(R Z7840 u118 118),Z1507⟩,⟨(R u38 Z2362 38),(R Z5527 u90 90),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3121 u108 108),(R Z6488 u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z939,Z4350,Z7289,Z939⟩,⟨(R u68 Z1851 68),Z5195,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2540 113),Z5700,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,(R (R Z6684 u108 108) u118 118),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3320,Z6895,(R u1 Z8 1)⟩,⟨(R u24 Z983 24),(R Z4420 u90 90),Z7352,(R u24 Z983 24)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z5220,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u49 Z2610 49),Z5784,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z247,Z3641,Z7012,Z247⟩,⟨Z1174,Z4732,Z7608,Z1174⟩,⟨(R Z2105 u33 33),Z5324,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u127 Z2834 127),Z6072,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3859,(R Z7113 u108 108),(R u15 Z524 15)⟩,⟨Z1383,(R Z4842 u72 72),Z7773,Z1383⟩,⟨Z2248,(R Z5427 u90 90),Z2248,Z2248⟩,⟨(R Z3014 u90 90),Z6272,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z731 15),Z4192,Z7221,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5095,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2398 u102 102),(R Z5566 u90 90),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3177,Z6588,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,(R Z6915 u118 118),(R u65 Z31 65)⟩,⟨Z1031,Z4504,(R Z7393 u118 118),Z1031⟩,⟨Z2004,Z5243,Z2004,Z2004⟩,⟨Z2667,Z5836,Z2667,Z2667⟩⟩,⟨⟨Z300,Z3699,(R Z7030 u108 108),Z300⟩,⟨(R (R u24 Z1204 24) u32 32),(R Z4777 u72 72),Z7640,(R (R u24 Z1204 24) u32 32)⟩,⟨Z2135,Z5345,Z2135,Z2135⟩,⟨(R u24 Z2875 24),Z6104,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z3883,Z7145,(R u76 (R u68 Z605 68) 76)⟩,⟨(R u76 Z1430 76),(R Z4881 u72 72),Z7805,(R u76 Z1430 76)⟩,⟨Z2326,Z5471,Z2326,Z2326⟩,⟨(R u127 Z3061 127),(R Z6332 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4246,(R Z7243 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1774,Z5117,Z1774,Z1774⟩,⟨Z2478,(R Z5583 u90 90),Z2478,Z2478⟩,⟨Z3219,(R Z6624 u118 118),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,(R Z6944 u118 118),(R u1 Z101 1)⟩,⟨(R u24 Z1078 24),Z4640,(R Z7466 u118 118),(R u24 Z1078 24)⟩,⟨(R u38 Z2032 38),Z5276,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2690,Z5858,Z2690,Z2690⟩⟩,⟨⟨Z406,Z3741,(R Z7051 u118 118),Z406⟩,⟨Z1294,(R Z4796 u72 72),Z7674,Z1294⟩,⟨(R u34 Z2154 34),Z5379,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u49 Z2932 49),(R Z6151 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4012 u72 72),(R Z7164 u108 108),(R u79 Z657 79)⟩,⟨Z1483,(R Z4898 u72 72),(R Z7826 u108 108),Z1483⟩,⟨(R u38 Z2350 38),(R Z5509 u90 90),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3096,Z6439,Z3096,Z3096⟩⟩,⟨⟨Z889,Z4300,(R Z7273 u108 108),Z889⟩,⟨Z1817,Z5175,Z1817,Z1817⟩,⟨(R u113 Z2528 113),Z5648,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3247 63),Z6659,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3577,Z6981,(R u76 (R u68 Z182 68) 76)⟩,⟨Z1107,Z4688,Z7571,Z1107⟩,⟨Z2048,Z5306,Z2048,Z2048⟩,⟨(R u113 Z2743 113),Z6032,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z466,Z3800,(R Z7080 u118 118),Z466⟩,⟨Z1311,(R (R Z4814 u72 72) u90 90),(R Z7707 u108 108),Z1311⟩,⟨Z2198,Z5407,Z2198,Z2198⟩,⟨Z2978,Z6208,Z2978,Z2978⟩⟩,⟨⟨Z704,Z4128,(R Z7183 u108 108),Z704⟩,⟨Z1518,Z5070,(R (R Z7844 u108 108) u118 118),Z1518⟩,⟨(R u38 Z2366 38),(R Z5531 u90 90),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3125 63),Z6507,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z949,Z4364,(R Z7302 u108 108),Z949⟩,⟨Z1871,Z5201,Z1871,Z1871⟩,⟨(R u49 (R u34 Z2544 34) 49),Z5762,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u63 Z3269 63),(R Z6695 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,Z6900,(R u65 Z19 65)⟩,⟨(R u68 Z999 68),Z4456,Z7374,(R u68 Z999 68)⟩,⟨(R u38 (R u34 Z1935 34) 38),(R Z5225 u90 90),(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R u113 Z2624 113),Z5788,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z261,Z3649,Z7016,Z261⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z4754 u72 72) u90 90),Z7617,(R (R Z1180 u88 88) u95 95)⟩,⟨Z2110,(R Z5328 u90 90),Z2110,Z2110⟩,⟨(R u127 Z2846 127),Z6080,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3863,Z7117,(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1392 u95 95),(R Z4847 u72 72),Z7779,(R Z1392 u95 95)⟩,⟨Z2256,Z5436,Z2256,Z2256⟩,⟨Z3018,Z6280,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z737 15),(R Z4200 u90 90),(R Z7225 u118 118),(R u15 Z737 15)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5101,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5571 u90 90),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3197,Z6599,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,Z6923,(R u1 Z41 1)⟩,⟨Z1051,Z4562,Z7411,Z1051⟩,⟨Z2010,Z5251,Z2010,Z2010⟩,⟨Z2672,Z5842,Z2672,Z2672⟩⟩,⟨⟨(R u15 Z315 15),Z3710,Z7035,(R u15 Z315 15)⟩,⟨Z1259,(R Z4782 u72 72),Z7657,Z1259⟩,⟨Z2140,Z5350,Z2140,Z2140⟩,⟨Z2902,Z6123,Z2902,Z2902⟩⟩,⟨⟨(R u15 Z620 15),(R Z3980 u72 72),(R Z7150 u118 118),(R u15 Z620 15)⟩,⟨(R u76 Z1440 76),(R Z4886 u72 72),(R Z7809 u108 108),(R u76 Z1440 76)⟩,⟨Z2330,Z5492,Z2330,Z2330⟩,⟨Z3071,Z6347,Z3071,Z3071⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4254,Z7257,(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1788 u33 33),Z5152,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R (R Z2503 u80 80) u108 108),Z5588,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨(R Z3227 u118 118),Z6632,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3517,Z6965,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,Z4652,(R Z7472 u118 118),Z1082⟩,⟨Z2036,Z5294,Z2036,Z2036⟩,⟨Z2694,Z5863,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z434 65),Z3760,Z7056,(R u65 Z434 65)⟩,⟨Z1298,(R Z4800 u72 72),(R Z7679 u108 108),Z1298⟩,⟨Z2169,Z5393,Z2169,Z2169⟩,⟨(R u113 Z2946 113),Z6159,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z669,(R Z4028 u72 72),(R Z7168 u118 118),Z669⟩,⟨(R Z1494 u95 95),(R Z4902 u72 72),Z7831,(R Z1494 u95 95)⟩,⟨Z2354,(R Z5516 u90 90),Z2354,Z2354⟩,⟨Z3106,Z6452,Z3106,Z3106⟩⟩,⟨⟨(R Z912 u90 90),(R Z4314 u90 90),Z7277,(R Z912 u90 90)⟩,⟨(R u34 Z1821 34),Z5183,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2532 113),Z5669,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3251 127),(R Z6668 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3589,Z6989,(R u1 Z200 1)⟩,⟨(R Z1123 u88 88),Z4700,(R Z7576 u118 118),(R Z1123 u88 88)⟩,⟨Z2062,Z5310,Z2062,Z2062⟩,⟨Z2764,Z6040,Z2764,Z2764⟩⟩,⟨⟨(R Z481 u12 12),Z3817,Z7098,(R Z481 u12 12)⟩,⟨Z1350,(R (R Z4820 u72 72) u90 90),(R Z7716 u118 118),Z1350⟩,⟨Z2230,Z5412,Z2230,Z2230⟩,⟨Z2986,(R Z6227 u118 118),Z2986,Z2986⟩⟩,⟨⟨Z714,Z4152,Z7189,Z714⟩,⟨(R u96 Z1529 96),(R Z5074 u90 90),(R (R Z7848 u108 108) u118 118),(R u96 Z1529 96)⟩,⟨Z2377,(R Z5546 u90 90),Z2377,Z2377⟩,⟨(R u63 Z3136 63),(R Z6527 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z965,(R Z4376 u90 90),(R Z7330 u118 118),Z965⟩,⟨(R Z1897 u33 33),Z5205,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2548 49),Z5768,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3292 127),(R Z6703 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,Z6905,(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),Z4464,Z7379,(R u68 Z1006 68)⟩,⟨(R u38 (R u34 Z1942 34) 38),(R Z5230 u90 90),(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u113 Z2635 113),Z5821,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z281,Z3672,(R Z7020 u118 118),Z281⟩,⟨(R u24 Z1186 24),(R Z4766 u72 72),(R Z7626 u108 108),(R u24 Z1186 24)⟩,⟨Z2116,(R Z5335 u90 90),Z2116,Z2116⟩,⟨(R u127 Z2852 127),Z6088,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3874,(R Z7123 u108 108),(R u79 Z550 79)⟩,⟨Z1398,(R Z4864 u72 72),(R Z7790 u108 108),Z1398⟩,⟨(R Z2266 u12 12),Z5447,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u63 Z3025 63),Z6291,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4224,Z7230,(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5107 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5575 u90 90),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3201,Z6607,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3465,(R Z6930 u118 118),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1063,Z4576,(R Z7429 u108 108),Z1063⟩,⟨Z2022,Z5256,Z2022,Z2022⟩,⟨Z2680,Z5848,Z2680,Z2680⟩⟩,⟨⟨(R u79 Z341 79),Z3724,Z7040,(R u79 Z341 79)⟩,⟨(R Z1285 u90 90),(R Z4786 u72 72),(R Z7662 u108 108),(R Z1285 u90 90)⟩,⟨Z2146,Z5359,Z2146,Z2146⟩,⟨(R (R Z2909 u88 88) u118 118),Z6135,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z632 15),(R Z3988 u72 72),(R Z7156 u118 118),(R u15 Z632 15)⟩,⟨Z1469,(R Z4890 u72 72),(R Z7815 u118 118),Z1469⟩,⟨Z2341,Z5500,Z2341,Z2341⟩,⟨Z3086,Z6416,Z3086,Z3086⟩⟩,⟨⟨Z864,Z4268,Z7262,Z864⟩,⟨Z1797,Z5156,Z1797,Z1797⟩,⟨(R u49 Z2511 49),Z5613,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3233 63),Z6640,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,Z6973,(R u65 Z126 65)⟩,⟨(R u24 Z1087 24),Z4664,(R (R Z7481 u108 108) u118 118),(R u24 Z1087 24)⟩,⟨Z2040,Z5298,Z2040,Z2040⟩,⟨Z2698,Z5867,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z446 65),Z3764,(R Z7063 u108 108),(R u65 Z446 65)⟩,⟨Z1302,(R Z4806 u72 72),Z7684,Z1302⟩,⟨(R (R Z2184 u98 98) u108 108),Z5399,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u113 Z2955 113),Z6172,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z692,(R Z4038 u72 72),(R Z7172 u118 118),Z692⟩,⟨(R Z1499 u95 95),(R Z5059 u90 90),(R (R Z7835 u108 108) u118 118),(R Z1499 u95 95)⟩,⟨Z2358,(R Z5522 u90 90),Z2358,Z2358⟩,⟨Z3115,Z6467,Z3115,Z3115⟩⟩,⟨⟨Z917,Z4332,(R (R Z7285 u108 108) u118 118),Z917⟩,⟨(R u34 Z1832 34),Z5189,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2536 113),Z5691,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3257 127),(R Z6676 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3596,Z7003,(R u65 Z226 65)⟩,⟨(R (R Z1128 u88 88) u118 118),Z4712,Z7584,(R (R Z1128 u88 88) u118 118)⟩,⟨(R (R Z2079 u72 72) u102 102),Z5314,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u38 Z2773 38),Z6052,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R Z485 u12 12),Z3830,(R Z7102 u108 108),(R Z485 u12 12)⟩,⟨Z1366,(R (R Z4824 u72 72) u90 90),(R (R Z7725 u108 108) u118 118),Z1366⟩,⟨(R Z2237 u108 108),Z5416,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2994,Z6244,Z2994,Z2994⟩⟩,⟨⟨(R Z718 u80 80),Z4172,(R Z7197 u108 108),(R Z718 u80 80)⟩,⟨Z1536,Z5082,(R Z7852 u118 118),Z1536⟩,⟨Z2384,(R Z5550 u90 90),Z2384,Z2384⟩,⟨(R u127 Z3153 127),Z6571,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z970,(R Z4400 u90 90),(R Z7338 u108 108),Z970⟩,⟨(R Z1918 u102 102),Z5209,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2569 113),Z5772,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3296 127),(R Z6712 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,Z6892,(R u1 Z4 1)⟩,⟨(R u24 Z977 24),(R Z4412 u90 90),(R Z7348 u108 108),(R u24 Z977 24)⟩,⟨(R u38 (R u34 Z1925 34) 38),Z5216,(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R u49 Z2595 49),Z5779,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3635,Z7009,(R u65 Z238 65)⟩,⟨Z1167,Z4726,Z7601,Z1167⟩,⟨Z2084,Z5321,Z2084,Z2084⟩,⟨(R u63 Z2814 63),Z6067,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u76 Z500 76),Z3848,Z7107,(R u76 Z500 76)⟩,⟨Z1376,(R Z4835 u72 72),Z7731,Z1376⟩,⟨Z2244,(R Z5423 u90 90),Z2244,Z2244⟩,⟨Z3008,Z6263,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z726 15),Z4188,Z7218,(R u15 Z726 15)⟩,⟨(R Z1551 u90 90),Z5087,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R Z2395 u102 102),(R Z5563 u90 90),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3165 127),(R Z6583 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,Z6911,(R u65 Z28 65)⟩,⟨(R Z1018 u88 88),Z4496,(R Z7389 u108 108),(R Z1018 u88 88)⟩,⟨Z1989,Z5235,Z1989,Z1989⟩,⟨Z2664,Z5832,Z2664,Z2664⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3686,(R Z7027 u108 108),(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 Z1195 24),(R Z4772 u72 72),Z7631,(R u24 Z1195 24)⟩,⟨Z2131,Z5340,Z2131,Z2131⟩,⟨(R u24 Z2866 24),Z6099,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z3880,(R Z7140 u108 108),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z4877 u72 72),Z7799,(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2317,Z5468,Z2317,Z2317⟩,⟨(R u127 Z3051 127),Z6319,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4240,(R Z7236 u118 118),(R u15 Z760 15)⟩,⟨Z1765,(R Z5112 u90 90),Z1765,Z1765⟩,⟨Z2475,(R Z5580 u90 90),Z2475,Z2475⟩,⟨Z3213,Z6620,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,Z6939,(R u65 Z67 65)⟩,⟨Z1075,Z4634,(R Z7442 u118 118),Z1075⟩,⟨Z2029,Z5273,Z2029,Z2029⟩,⟨Z2686,Z5853,Z2686,Z2686⟩⟩,⟨⟨(R u24 Z356 24),Z3733,Z7046,(R u24 Z356 24)⟩,⟨Z1291,(R Z4793 u72 72),(R Z7671 u118 118),Z1291⟩,⟨(R u34 Z2151 34),Z5376,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u49 Z2921 49),Z6144,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4002 u72 72),(R Z7161 u118 118),(R u79 Z647 79)⟩,⟨Z1480,(R Z4895 u72 72),(R Z7823 u108 108),Z1480⟩,⟨Z2347,Z5506,Z2347,Z2347⟩,⟨Z3093,(R Z6432 u108 108),Z3093,Z3093⟩⟩,⟨⟨Z886,Z4296,Z7269,Z886⟩,⟨Z1813,Z5172,Z1813,Z1813⟩,⟨(R u113 Z2525 113),Z5637,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3240 63),Z6652,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3566,Z6978,(R u76 (R u68 Z175 68) 76)⟩,⟨(R u24 Z1092 24),Z4680,Z7567,(R u24 Z1092 24)⟩,⟨(R u38 Z2045 38),Z5303,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2719 49),Z5886,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z455,Z3794,Z7071,Z455⟩,⟨Z1307,(R Z4811 u72 72),(R Z7700 u108 108),Z1307⟩,⟨Z2189,Z5404,Z2189,Z2189⟩,⟨Z2969,Z6200,Z2969,Z2969⟩⟩,⟨⟨Z697,(R Z4048 u72 72),Z7180,Z697⟩,⟨Z1508,Z5067,Z7841,Z1508⟩,⟨(R u38 Z2363 38),(R Z5528 u90 90),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3122 u108 108),Z6491,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z940,Z4354,(R Z7290 u118 118),Z940⟩,⟨(R u68 Z1854 68),Z5196,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2541,Z5703,Z2541,Z2541⟩,⟨(R u63 Z3265 63),(R Z6687 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3324,(R Z6896 u108 108),(R u1 Z9 1)⟩,⟨Z985,Z4424,(R Z7365 u108 108),Z985⟩,⟨(R u38 (R u34 Z1931 34) 38),Z5221,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u113 Z2621 113),Z5785,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z249,Z3642,Z7013,Z249⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4751 u72 72),Z7609,(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2107 u33 33),Z5325,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u127 Z2837 127),Z6075,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z529 15),Z3860,Z7114,(R u15 Z529 15)⟩,⟨(R Z1388 u95 95),(R Z4843 u72 72),(R Z7774 u118 118),(R Z1388 u95 95)⟩,⟨Z2250,(R Z5428 u90 90),Z2250,Z2250⟩,⟨(R Z3015 u90 90),(R Z6275 u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z732 15),Z4194,(R Z7222 u108 108),(R u15 Z732 15)⟩,⟨(R u96 Z1645 96),Z5098,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2399 u102 102),(R Z5568 u90 90),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3182,Z6591,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,Z6916,(R u65 Z32 65)⟩,⟨Z1032,Z4508,(R Z7395 u118 118),Z1032⟩,⟨Z2006,Z5244,Z2006,Z2006⟩,⟨Z2668,Z5839,Z2668,Z2668⟩⟩,⟨⟨(R u15 Z302 15),Z3703,Z7031,(R u15 Z302 15)⟩,⟨Z1235,(R Z4778 u72 72),Z7642,Z1235⟩,⟨Z2136,Z5347,Z2136,Z2136⟩,⟨(R u24 Z2878 24),Z6107,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z3884,Z7146,(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u96 (R u76 Z1437 76) 96),(R Z4882 u72 72),(R Z7806 u118 118),(R u96 (R u76 Z1437 76) 96)⟩,⟨Z2327,Z5472,Z2327,Z2327⟩,⟨(R u127 Z3062 127),Z6336,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4248,Z7245,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1784,Z5128,Z1784,Z1784⟩,⟨Z2479,(R Z5584 u90 90),Z2479,Z2479⟩,⟨Z3222,Z6627,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3500,Z6959,(R u1 Z103 1)⟩,⟨(R u24 Z1079 24),Z4644,(R Z7469 u108 108),(R u24 Z1079 24)⟩,⟨(R u38 Z2033 38),Z5288,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2691,Z5859,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z414 1),Z3756,Z7052,(R u1 Z414 1)⟩,⟨Z1295,(R Z4797 u72 72),(R Z7676 u118 118),Z1295⟩,⟨(R u34 Z2156 34),Z5380,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2935,(R Z6152 u108 108),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z658 79),(R Z4018 u72 72),(R (R Z7165 u108 108) u118 118),(R u79 Z658 79)⟩,⟨Z1490,(R Z4899 u72 72),(R Z7828 u118 118),Z1490⟩,⟨Z2351,(R Z5511 u90 90),Z2351,Z2351⟩,⟨Z3097,(R Z6443 u118 118),Z3097,Z3097⟩⟩,⟨⟨Z902,Z4302,Z7274,Z902⟩,⟨Z1818,Z5176,Z1818,Z1818⟩,⟨(R u113 Z2529 113),Z5650,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3248 127),Z6660,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3578,Z6983,(R u76 (R u68 Z187 68) 76)⟩,⟨Z1108,Z4692,Z7572,Z1108⟩,⟨Z2049,Z5307,Z2049,Z2049⟩,⟨(R u113 Z2744 113),Z6035,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z476,Z3810,Z7081,Z476⟩,⟨Z1314,(R (R Z4816 u72 72) u90 90),Z7709,Z1314⟩,⟨Z2212,Z5408,Z2212,Z2212⟩,⟨Z2980,Z6212,Z2980,Z2980⟩⟩,⟨⟨Z705,Z4130,Z7185,Z705⟩,⟨Z1519,Z5071,(R Z7845 u108 108),Z1519⟩,⟨Z2367,(R Z5543 u90 90),Z2367,Z2367⟩,⟨(R u63 Z3126 63),Z6512,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z950,Z4366,(R Z7305 u118 118),Z950⟩,⟨(R u38 Z1873 38),Z5202,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2545 49),Z5764,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3270 63),(R Z6696 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3345,Z6901,(R u65 Z20 65)⟩,⟨Z1000,Z4458,(R Z7375 u118 118),Z1000⟩,⟨(R u38 (R u34 Z1936 34) 38),(R Z5227 u90 90),(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨(R u113 Z2632 113),Z5817,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3652,(R Z7017 u108 108),(R u38 Z262 38)⟩,⟨(R Z1181 u95 95),(R Z4758 u72 72),Z7622,(R Z1181 u95 95)⟩,⟨Z2112,(R Z5330 u90 90),Z2112,Z2112⟩,⟨(R u127 Z2847 127),(R Z6083 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3866,Z7119,(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1393 u95 95),(R Z4848 u72 72),Z7781,(R Z1393 u95 95)⟩,⟨Z2259,Z5439,Z2259,Z2259⟩,⟨(R u63 Z3019 63),Z6284,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4204,Z7226,(R u15 Z741 15)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R Z5102 u90 90),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5572 u90 90),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3198,Z6600,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3458,Z6925,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1052,Z4564,(R Z7421 u118 118),Z1052⟩,⟨Z2015,Z5252,Z2015,Z2015⟩,⟨Z2673,Z5843,Z2673,Z2673⟩⟩,⟨⟨(R u15 Z318 15),Z3716,(R Z7036 u118 118),(R u15 Z318 15)⟩,⟨Z1260,(R Z4783 u72 72),(R Z7658 u118 118),Z1260⟩,⟨(R u34 Z2141 34),Z5351,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R Z2906 u118 118),Z6124,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u15 Z621 15),(R Z3982 u72 72),Z7151,(R u15 Z621 15)⟩,⟨Z1447,(R Z4887 u72 72),(R (R Z7810 u108 108) u118 118),Z1447⟩,⟨Z2331,Z5493,Z2331,Z2331⟩,⟨Z3079,Z6348,Z3079,Z3079⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4256,Z7258,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1789 u33 33),Z5153,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2504 u80 80),Z5596,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R Z3228 u118 118),(R Z6635 u108 108),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3519,Z6968,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1083,Z4656,Z7473,Z1083⟩,⟨Z2037,Z5295,Z2037,Z2037⟩,⟨Z2695,Z5864,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z437 65),Z3761,Z7057,(R u65 Z437 65)⟩,⟨Z1299,(R Z4801 u72 72),(R (R Z7680 u108 108) u118 118),Z1299⟩,⟨Z2172,Z5394,Z2172,Z2172⟩,⟨(R u113 Z2947 113),(R Z6163 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z671,(R Z4032 u72 72),Z7169,Z671⟩,⟨(R Z1495 u95 95),(R Z4903 u72 72),(R Z7832 u118 118),(R Z1495 u95 95)⟩,⟨Z2355,(R Z5518 u90 90),Z2355,Z2355⟩,⟨Z3108,Z6459,Z3108,Z3108⟩⟩,⟨⟨Z913,(R Z4316 u90 90),Z7280,Z913⟩,⟨Z1826,Z5185,Z1826,Z1826⟩,⟨(R u113 Z2533 113),Z5670,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3253 127),Z6671,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3591,(R Z6990 u118 118),(R u1 Z213 1)⟩,⟨(R (R Z1124 u88 88) u118 118),Z4704,Z7577,(R (R Z1124 u88 88) u118 118)⟩,⟨Z2064,Z5311,Z2064,Z2064⟩,⟨(R u38 Z2767 38),Z6043,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R Z482 u12 12),Z3823,Z7099,(R Z482 u12 12)⟩,⟨Z1362,(R (R Z4821 u72 72) u90 90),Z7717,Z1362⟩,⟨Z2231,Z5413,Z2231,Z2231⟩,⟨Z2989,(R Z6228 u118 118),Z2989,Z2989⟩⟩,⟨⟨Z715,Z4160,Z7190,Z715⟩,⟨(R u96 Z1530 96),Z5075,(R Z7849 u118 118),(R u96 Z1530 96)⟩,⟨Z2378,(R Z5547 u90 90),Z2378,Z2378⟩,⟨(R u63 Z3140 63),(R Z6528 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z966,(R Z4384 u90 90),Z7331,Z966⟩,⟨Z1911,Z5206,Z1911,Z1911⟩,⟨(R u49 (R u34 Z2549 34) 49),Z5769,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3293 127),(R Z6704 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,Z6906,(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),Z4468,Z7380,(R u68 Z1010 68)⟩,⟨(R u38 (R u34 Z1943 34) 38),(R Z5231 u90 90),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u113 Z2636 113),Z5822,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z290,Z3680,Z7021,Z290⟩,⟨(R u24 Z1188 24),(R Z4768 u72 72),Z7627,(R u24 Z1188 24)⟩,⟨Z2119,(R Z5336 u90 90),Z2119,Z2119⟩,⟨Z2855,Z6091,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z551 79),Z3875,Z7125,(R u79 Z551 79)⟩,⟨Z1403,(R Z4865 u72 72),(R Z7794 u118 118),Z1403⟩,⟨(R Z2267 u12 12),Z5450,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u63 Z3037 63),Z6292,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4228,Z7231,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5108 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5576 u90 90),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3202,(R Z6611 u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3467,Z6931,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,Z4584,(R Z7432 u118 118),Z1070⟩,⟨Z2024,Z5257,Z2024,Z2024⟩,⟨Z2681,Z5849,Z2681,Z2681⟩⟩,⟨⟨(R u79 Z343 79),Z3725,Z7041,(R u79 Z343 79)⟩,⟨(R Z1286 u90 90),(R Z4787 u72 72),Z7664,(R Z1286 u90 90)⟩,⟨(R u34 Z2147 34),Z5360,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R Z2910 u88 88),Z6136,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z3994 u72 72) u90 90),Z7157,(R u15 Z633 15)⟩,⟨Z1470,(R Z4891 u72 72),Z7816,Z1470⟩,⟨Z2342,Z5501,Z2342,Z2342⟩,⟨Z3087,Z6423,Z3087,Z3087⟩⟩,⟨⟨Z875,Z4276,(R Z7263 u118 118),Z875⟩,⟨Z1798,Z5166,Z1798,Z1798⟩,⟨(R u49 Z2514 49),Z5614,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3235 63),Z6643,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3551,Z6974,(R u65 Z127 65)⟩,⟨(R u24 Z1088 24),Z4668,(R Z7482 u108 108),(R u24 Z1088 24)⟩,⟨(R u38 Z2041 38),Z5299,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2699,Z5868,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z447 65),Z3765,Z7065,(R u65 Z447 65)⟩,⟨Z1303,(R Z4807 u72 72),(R Z7685 u118 118),Z1303⟩,⟨(R Z2185 u108 108),Z5400,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2956 113),Z6184,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z693,(R Z4040 u72 72),Z7175,Z693⟩,⟨Z1500,Z5060,(R Z7836 u108 108),Z1500⟩,⟨(R u38 Z2359 38),(R Z5524 u90 90),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3118 u108 108),Z6468,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z922,Z4344,(R Z7286 u108 108),Z922⟩,⟨Z1835,Z5190,Z1835,Z1835⟩,⟨(R u113 Z2537 113),Z5692,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3258 127),(R Z6677 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3613,(R Z7004 u108 108),(R u65 Z227 65)⟩,⟨Z1129,Z4716,Z7585,Z1129⟩,⟨(R (R Z2080 u72 72) u102 102),Z5315,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2775,Z6055,Z2775,Z2775⟩⟩,⟨⟨(R u76 Z486 76),Z3831,Z7103,(R u76 Z486 76)⟩,⟨Z1369,(R (R Z4825 u72 72) u90 90),(R Z7726 u108 108),Z1369⟩,⟨(R Z2238 u108 108),Z5417,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2997,Z6248,Z2997,Z2997⟩⟩,⟨⟨(R Z719 u80 80),Z4176,(R Z7200 u118 118),(R Z719 u80 80)⟩,⟨(R u96 Z1540 96),Z5083,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨Z2386,(R Z5559 u90 90),Z2386,Z2386⟩,⟨(R u127 Z3154 127),Z6572,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u24 Z971 24),(R Z4404 u90 90),Z7340,(R u24 Z971 24)⟩,⟨(R Z1919 u102 102),Z5210,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2571 113),Z5773,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z6884,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,Z6893,(R u1 Z5 1)⟩,⟨Z979,(R Z4413 u90 90),Z7350,Z979⟩,⟨(R u38 Z1927 38),Z5218,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2597 49),Z5780,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3637,Z7010,(R u65 Z239 65)⟩,⟨Z1168,Z4728,Z7604,Z1168⟩,⟨Z2095,Z5322,Z2095,Z2095⟩,⟨(R u63 Z2823 63),Z6068,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z510 u90 90),Z3854,Z7110,(R Z510 u90 90)⟩,⟨Z1381,(R Z4836 u72 72),(R Z7732 u118 118),Z1381⟩,⟨Z2245,(R Z5424 u90 90),Z2245,Z2245⟩,⟨Z3012,Z6264,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z727 15),Z4189,Z7219,(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5088 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2396 u102 102),(R Z5564 u90 90),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3166 127),(R Z6584 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,(R Z6912 u108 108),(R u65 Z29 65)⟩,⟨Z1023,Z4500,(R (R Z7390 u108 108) u118 118),Z1023⟩,⟨Z2001,Z5237,Z2001,Z2001⟩,⟨Z2665,Z5833,Z2665,Z2665⟩⟩,⟨⟨(R Z298 u102 102),Z3688,(R Z7028 u108 108),(R Z298 u102 102)⟩,⟨(R u24 Z1198 24),(R Z4774 u72 72),(R Z7632 u118 118),(R u24 Z1198 24)⟩,⟨Z2133,Z5342,Z2133,Z2133⟩,⟨Z2871,Z6100,Z2871,Z2871⟩⟩,⟨⟨(R u76 Z594 76),Z3881,Z7142,(R u76 Z594 76)⟩,⟨(R u96 Z1427 96),(R Z4879 u72 72),Z7800,(R u96 Z1427 96)⟩,⟨Z2318,Z5469,Z2318,Z2318⟩,⟨(R u127 Z3056 127),Z6323,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4242,Z7237,(R u15 Z762 15)⟩,⟨Z1770,(R Z5113 u90 90),Z1770,Z1770⟩,⟨Z2476,(R Z5581 u90 90),Z2476,Z2476⟩,⟨Z3215,(R Z6621 u118 118),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,Z6940,(R u65 Z69 65)⟩,⟨Z1076,Z4636,Z7461,Z1076⟩,⟨Z2030,Z5274,Z2030,Z2030⟩,⟨Z2687,Z5854,Z2687,Z2687⟩⟩,⟨⟨(R u24 Z369 24),Z3735,(R Z7048 u108 108),(R u24 Z369 24)⟩,⟨Z1292,(R Z4794 u72 72),Z7672,Z1292⟩,⟨Z2152,Z5377,Z2152,Z2152⟩,⟨(R u49 Z2926 49),Z6147,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4004 u72 72),Z7162,(R u79 Z648 79)⟩,⟨Z1481,(R Z4896 u72 72),(R Z7824 u108 108),Z1481⟩,⟨Z2348,Z5507,Z2348,Z2348⟩,⟨Z3094,Z6435,Z3094,Z3094⟩⟩,⟨⟨Z887,Z4297,(R Z7270 u118 118),Z887⟩,⟨Z1814,Z5173,Z1814,Z1814⟩,⟨(R u113 Z2526 113),Z5639,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3241 63),(R Z6655 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3572,Z6979,(R u76 (R u68 Z176 68) 76)⟩,⟨Z1094,Z4684,Z7569,Z1094⟩,⟨(R u38 Z2046 38),Z5304,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2738 113),Z5902,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z459,Z3797,Z7075,Z459⟩,⟨Z1308,(R Z4812 u72 72),Z7702,Z1308⟩,⟨Z2191,Z5405,Z2191,Z2191⟩,⟨Z2976,Z6203,Z2976,Z2976⟩⟩,⟨⟨Z702,Z4122,Z7181,Z702⟩,⟨Z1510,Z5068,(R Z7842 u118 118),Z1510⟩,⟨Z2364,(R Z5529 u90 90),Z2364,Z2364⟩,⟨(R Z3123 u108 108),Z6492,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z941,Z4358,Z7291,Z941⟩,⟨(R u68 Z1863 68),Z5198,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u49 Z2542 49),Z5705,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),(R Z6688 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3325,Z6898,(R u1 Z12 1)⟩,⟨(R u24 Z988 24),Z4444,Z7367,(R u24 Z988 24)⟩,⟨(R u38 Z1932 38),(R Z5222 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2622 113),Z5786,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3644,(R Z7014 u118 118),(R u38 Z251 38)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4752 u72 72),Z7611,(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2108 u33 33),Z5326,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u127 Z2840 127),Z6076,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z530 15),Z3861,Z7115,(R u15 Z530 15)⟩,⟨(R Z1389 u95 95),(R Z4845 u72 72),Z7775,(R Z1389 u95 95)⟩,⟨Z2253,(R Z5429 u90 90),Z2253,Z2253⟩,⟨(R Z3016 u90 90),(R Z6276 u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4197 u90 90),Z7223,(R u15 Z734 15)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z5099,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R Z2400 u102 102),(R Z5569 u90 90),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3194,(R Z6595 u118 118),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3454,Z6919,(R u65 Z34 65)⟩,⟨Z1046,Z4512,Z7396,Z1046⟩,⟨Z2007,Z5246,Z2007,Z2007⟩,⟨Z2670,Z5840,Z2670,Z2670⟩⟩,⟨⟨(R u15 Z308 15),Z3706,(R Z7032 u118 118),(R u15 Z308 15)⟩,⟨Z1236,(R Z4780 u72 72),Z7652,Z1236⟩,⟨(R u34 Z2138 34),Z5348,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2880,Z6108,Z2880,Z2880⟩⟩,⟨⟨Z618,Z3885,(R Z7147 u108 108),Z618⟩,⟨(R u96 Z1438 96),(R Z4883 u72 72),Z7807,(R u96 Z1438 96)⟩,⟨Z2328,Z5490,Z2328,Z2328⟩,⟨(R u127 Z3063 127),(R Z6343 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4250,(R Z7246 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1786 u33 33),Z5136,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2494,(R Z5585 u90 90),Z2494,Z2494⟩,⟨(R Z3224 u118 118),Z6628,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,Z6960,(R u1 Z104 1)⟩,⟨(R u24 Z1080 24),Z4648,Z7470,(R u24 Z1080 24)⟩,⟨(R u38 Z2034 38),Z5289,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2692,Z5860,Z2692,Z2692⟩⟩,⟨⟨(R u1 Z415 1),Z3758,Z7053,(R u1 Z415 1)⟩,⟨Z1296,(R Z4798 u72 72),Z7677,Z1296⟩,⟨Z2159,Z5381,Z2159,Z2159⟩,⟨(R u113 Z2940 113),Z6155,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4020 u72 72),(R Z7166 u108 108),(R u79 Z659 79)⟩,⟨Z1491,(R Z4900 u72 72),Z7829,Z1491⟩,⟨Z2352,(R Z5514 u90 90),Z2352,Z2352⟩,⟨Z3099,(R Z6444 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z903,Z4304,Z7275,Z903⟩,⟨(R u34 Z1819 34),Z5177,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2530 113),Z5665,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3249 127),Z6663,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3579,Z6985,(R (R u68 Z190 68) u72 72)⟩,⟨Z1110,Z4694,(R Z7573 u108 108),Z1110⟩,⟨Z2050,Z5308,Z2050,Z2050⟩,⟨(R u113 Z2745 113),Z6036,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z478,Z3811,Z7095,Z478⟩,⟨Z1341,(R (R Z4818 u72 72) u90 90),Z7711,Z1341⟩,⟨Z2214,Z5409,Z2214,Z2214⟩,⟨Z2981,(R Z6216 u108 108),Z2981,Z2981⟩⟩,⟨⟨Z706,(R Z4136 u90 90),(R Z7186 u118 118),Z706⟩,⟨Z1520,Z5072,(R (R Z7846 u108 108) u118 118),Z1520⟩,⟨(R u38 Z2368 38),(R Z5544 u90 90),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3127 63),(R Z6516 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z960,Z4368,Z7324,Z960⟩,⟨(R u38 Z1874 38),Z5203,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2546 49),Z5765,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3272 63),Z6699,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,Z6902,(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),Z4460,Z7377,(R u68 Z1004 68)⟩,⟨(R u38 (R u34 Z1937 34) 38),(R Z5228 u90 90),(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u113 Z2633 113),Z5819,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3656,Z7018,(R u38 Z263 38)⟩,⟨(R u24 Z1183 24),(R Z4762 u72 72),(R Z7624 u108 108),(R u24 Z1183 24)⟩,⟨Z2113,(R Z5332 u90 90),Z2113,Z2113⟩,⟨(R u127 Z2849 127),(R Z6084 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3868,Z7120,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1394,(R Z4860 u72 72),(R Z7787 u108 108),Z1394⟩,⟨Z2263,Z5440,Z2263,Z2263⟩,⟨(R u63 Z3023 63),(R Z6287 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4206,Z7227,(R u79 Z747 79)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R Z5103 u90 90),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5573 u90 90),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3199,Z6603,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R Z6927 u108 108),(R u1 Z43 1)⟩,⟨Z1053,Z4568,Z7422,Z1053⟩,⟨Z2016,Z5254,Z2016,Z2016⟩,⟨Z2678,Z5846,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z320 15),Z3719,Z7037,(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),(R Z4784 u72 72),Z7660,(R Z1282 u90 90)⟩,⟨(R u34 Z2144 34),Z5353,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6127,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z622 15),(R Z3984 u72 72),(R Z7153 u108 108),(R u15 Z622 15)⟩,⟨Z1452,(R Z4888 u72 72),Z7812,Z1452⟩,⟨Z2338,Z5496,Z2338,Z2338⟩,⟨Z3083,Z6407,Z3083,Z3083⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4260 u90 90),Z7259,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1791 u33 33),Z5154,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R Z2505 u80 80) u108 108),Z5610,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨(R Z3229 u118 118),(R Z6636 u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3524,(R Z6969 u118 118),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1085,Z4658,(R Z7479 u108 108),Z1085⟩,⟨Z2038,Z5296,Z2038,Z2038⟩,⟨Z2696,Z5865,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z440 65),Z3762,Z7059,(R u65 Z440 65)⟩,⟨Z1300,(R Z4803 u72 72),(R Z7681 u108 108),Z1300⟩,⟨Z2181,Z5395,Z2181,Z2181⟩,⟨(R u113 Z2952 113),(R Z6164 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z688,(R Z4034 u72 72),(R Z7170 u118 118),Z688⟩,⟨(R Z1496 u95 95),Z5057,(R Z7833 u108 108),(R Z1496 u95 95)⟩,⟨(R u38 Z2356 38),(R Z5519 u90 90),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3110,Z6460,Z3110,Z3110⟩⟩,⟨⟨(R Z914 u90 90),Z4318,(R Z7281 u118 118),(R Z914 u90 90)⟩,⟨(R u34 Z1829 34),Z5186,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2534 113),Z5671,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3254 127),Z6672,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3593,Z6991,(R u65 Z221 65)⟩,⟨(R (R Z1125 u88 88) u118 118),Z4708,Z7581,(R (R Z1125 u88 88) u118 118)⟩,⟨Z2073,Z5312,Z2073,Z2073⟩,⟨Z2768,Z6044,Z2768,Z2768⟩⟩,⟨⟨(R Z483 u12 12),Z3827,Z7100,(R Z483 u12 12)⟩,⟨Z1363,(R (R Z4822 u72 72) u90 90),Z7720,Z1363⟩,⟨Z2235,Z5414,Z2235,Z2235⟩,⟨Z2990,Z6231,Z2990,Z2990⟩⟩,⟨⟨Z716,Z4164,Z7191,Z716⟩,⟨Z1534,Z5076,Z7850,Z1534⟩,⟨Z2380,(R Z5548 u90 90),Z2380,Z2380⟩,⟨(R u127 Z3151 127),Z6531,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z967,(R Z4392 u90 90),Z7335,Z967⟩,⟨Z1912,Z5207,Z1912,Z1912⟩,⟨(R u49 Z2550 49),Z5770,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z6707,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,Z6908,(R u65 Z25 65)⟩,⟨Z1011,Z4484,(R Z7381 u118 118),Z1011⟩,⟨(R u38 Z1948 38),(R Z5232 u90 90),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2647,Z5823,Z2647,Z2647⟩⟩,⟨⟨(R Z294 u72 72),Z3682,Z7024,(R Z294 u72 72)⟩,⟨(R u24 Z1189 24),(R Z4769 u72 72),(R Z7628 u118 118),(R u24 Z1189 24)⟩,⟨Z2121,(R Z5337 u90 90),Z2121,Z2121⟩,⟨Z2859,Z6092,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z555 79),Z3876,(R Z7126 u118 118),(R u79 Z555 79)⟩,⟨Z1409,(R Z4866 u72 72),Z7795,Z1409⟩,⟨(R Z2268 u12 12),Z5451,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u127 Z3045 127),Z6300,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4232,(R Z7233 u108 108),(R u79 Z753 79)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5109 u90 90),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5577 u90 90),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3203,Z6615,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3488,Z6933,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1071,Z4588,Z7433,Z1071⟩,⟨Z2025,Z5270,Z2025,Z2025⟩,⟨Z2683,Z5850,Z2683,Z2683⟩⟩,⟨⟨(R u79 Z344 79),Z3726,Z7042,(R u79 Z344 79)⟩,⟨Z1287,(R Z4789 u72 72),(R Z7665 u118 118),Z1287⟩,⟨Z2148,Z5361,Z2148,Z2148⟩,⟨(R (R Z2911 u88 88) u118 118),Z6139,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z3996 u72 72) u90 90),(R Z7158 u108 108),(R u15 Z634 15)⟩,⟨Z1471,(R Z4892 u72 72),(R Z7817 u118 118),Z1471⟩,⟨Z2343,Z5503,Z2343,Z2343⟩,⟨Z3088,Z6424,Z3088,Z3088⟩⟩,⟨⟨Z876,Z4284,Z7264,Z876⟩,⟨Z1799,Z5168,Z1799,Z1799⟩,⟨(R u49 Z2515 49),Z5616,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3237 63),(R Z6647 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,Z6975,(R u65 Z128 65)⟩,⟨(R u24 Z1089 24),Z4672,(R Z7484 u118 118),(R u24 Z1089 24)⟩,⟨(R u38 Z2042 38),Z5300,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u49 Z2706 49),Z5869,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3773,(R Z7066 u118 118),(R u65 Z449 65)⟩,⟨Z1304,(R Z4808 u72 72),Z7686,Z1304⟩,⟨(R (R Z2186 u98 98) u108 108),Z5401,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u113 Z2958 113),Z6188,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z694,(R Z4042 u72 72),Z7176,Z694⟩,⟨Z1505,Z5061,Z7837,Z1505⟩,⟨Z2360,(R Z5525 u90 90),Z2360,Z2360⟩,⟨Z3119,Z6472,Z3119,Z3119⟩⟩,⟨⟨Z925,Z4346,Z7287,Z925⟩,⟨(R Z1843 u4 4),Z5193,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2538 113),Z5694,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3260 127),(R Z6679 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3620,Z7006,(R u65 Z232 65)⟩,⟨(R u24 Z1130 24),Z4720,(R Z7586 u118 118),(R u24 Z1130 24)⟩,⟨(R Z2081 u72 72),Z5317,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨Z2806,Z6056,Z2806,Z2806⟩⟩,⟨⟨(R u76 Z489 76),Z3841,Z7104,(R u76 Z489 76)⟩,⟨Z1370,(R Z4828 u72 72),Z7727,Z1370⟩,⟨(R Z2240 u108 108),(R Z5418 u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3002,Z6252,Z3002,Z3002⟩⟩,⟨⟨(R Z720 u80 80),Z4178,Z7201,(R Z720 u80 80)⟩,⟨(R u96 Z1541 96),Z5084,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2387,(R Z5560 u90 90),Z2387,Z2387⟩,⟨(R u127 Z3162 127),Z6575,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z972,(R Z4408 u90 90),(R Z7341 u118 118),Z972⟩,⟨(R Z1920 u102 102),Z5212,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2576 113),Z5774,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3298 127),Z6885,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,Z6894,(R u1 Z6 1)⟩,⟨(R u24 Z981 24),(R Z4414 u90 90),(R Z7351 u118 118),(R u24 Z981 24)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z5219,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u49 Z2598 49),Z5783,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z244,Z3639,(R Z7011 u108 108),Z244⟩,⟨Z1171,Z4730,Z7606,Z1171⟩,⟨(R Z2104 u33 33),Z5323,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u63 Z2826 63),Z6071,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z512,Z3858,Z7111,Z512⟩,⟨Z1382,(R Z4839 u72 72),(R Z7771 u108 108),Z1382⟩,⟨Z2247,(R Z5425 u90 90),Z2247,Z2247⟩,⟨(R Z3013 u90 90),Z6268,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z730 15),Z4190,Z7220,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5092,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2397,(R Z5565 u90 90),Z2397,Z2397⟩,⟨Z3175,Z6587,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3420,Z6914,(R u65 Z30 65)⟩,⟨Z1025,Z4502,(R Z7391 u108 108),Z1025⟩,⟨Z2002,Z5241,Z2002,Z2002⟩,⟨Z2666,Z5835,Z2666,Z2666⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3697,(R (R Z7029 u108 108) u118 118),(R (R Z299 u72 72) u102 102)⟩,⟨(R u24 Z1201 24),(R Z4776 u72 72),(R Z7638 u108 108),(R u24 Z1201 24)⟩,⟨Z2134,Z5344,Z2134,Z2134⟩,⟨(R u24 Z2872 24),Z6103,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z3882,Z7144,(R u76 (R u68 Z599 68) 76)⟩,⟨(R u76 Z1428 76),(R Z4880 u72 72),(R Z7801 u118 118),(R u76 Z1428 76)⟩,⟨Z2319,Z5470,Z2319,Z2319⟩,⟨(R u127 Z3057 127),Z6324,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4244,Z7241,(R u15 Z767 15)⟩,⟨Z1771,(R Z5114 u90 90),Z1771,Z1771⟩,⟨Z2477,(R Z5582 u90 90),Z2477,Z2477⟩,⟨Z3216,(R Z6623 u118 118),Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z88,Z3496,(R Z6941 u108 108),Z88⟩,⟨(R u24 Z1077 24),Z4638,Z7465,(R u24 Z1077 24)⟩,⟨(R u38 Z2031 38),Z5275,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2689,Z5857,Z2689,Z2689⟩⟩,⟨⟨(R Z375 u4 4),Z3739,Z7050,(R Z375 u4 4)⟩,⟨Z1293,(R Z4795 u72 72),(R Z7673 u108 108),Z1293⟩,⟨(R u34 Z2153 34),Z5378,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u49 Z2929 49),Z6148,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4010 u72 72),(R Z7163 u108 108),(R u79 Z656 79)⟩,⟨Z1482,(R Z4897 u72 72),(R (R Z7825 u108 108) u118 118),Z1482⟩,⟨Z2349,Z5508,Z2349,Z2349⟩,⟨Z3095,Z6436,Z3095,Z3095⟩⟩,⟨⟨Z888,Z4298,Z7271,Z888⟩,⟨Z1815,Z5174,Z1815,Z1815⟩,⟨(R u113 Z2527 113),Z5643,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3244 63),(R Z6656 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3575,(R Z6980 u118 118),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1095,Z4685,Z7570,Z1095⟩,⟨Z2047,Z5305,Z2047,Z2047⟩,⟨(R u113 Z2739 113),Z6031,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z465,Z3799,Z7079,Z465⟩,⟨Z1310,(R (R Z4813 u72 72) u90 90),Z7706,Z1310⟩,⟨Z2193,Z5406,Z2193,Z2193⟩,⟨Z2977,Z6207,Z2977,Z2977⟩⟩,⟨⟨Z703,Z4124,Z7182,Z703⟩,⟨Z1517,Z5069,(R Z7843 u108 108),Z1517⟩,⟨(R u38 Z2365 38),(R Z5530 u90 90),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3124,Z6500,Z3124,Z3124⟩⟩,⟨⟨Z948,Z4362,(R Z7292 u118 118),Z948⟩,⟨(R (R Z1865 u98 98) u108 108),Z5200,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u49 Z2543 49),Z5761,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),Z6691,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3326,(R Z6899 u118 118),(R (R u1 Z18 1) u33 33)⟩,⟨Z998,Z4448,Z7370,Z998⟩,⟨(R u38 Z1934 38),(R Z5223 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2623 113),Z5787,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z258,Z3647,Z7015,Z258⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4753 u72 72),Z7615,(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2109 u33 33),(R Z5327 u90 90),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z2841 127),Z6079,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3862,(R Z7116 u118 118),(R u15 Z531 15)⟩,⟨(R Z1390 u95 95),(R Z4846 u72 72),(R Z7777 u108 108),(R Z1390 u95 95)⟩,⟨Z2254,(R Z5430 u90 90),Z2254,Z2254⟩,⟨(R Z3017 u90 90),Z6279,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4198 u90 90),Z7224,(R u15 Z735 15)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5100,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨Z2401,(R Z5570 u90 90),Z2401,Z2401⟩,⟨Z3195,(R Z6596 u118 118),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z35,Z3455,Z6920,Z35⟩,⟨Z1048,Z4558,(R Z7397 u118 118),Z1048⟩,⟨Z2009,Z5248,Z2009,Z2009⟩,⟨Z2671,Z5841,Z2671,Z2671⟩⟩,⟨⟨(R u15 Z309 15),Z3708,(R Z7034 u118 118),(R u15 Z309 15)⟩,⟨Z1248,(R Z4781 u72 72),(R Z7655 u108 108),Z1248⟩,⟨Z2139,Z5349,Z2139,Z2139⟩,⟨Z2891,Z6120,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z619 15),Z3886,Z7149,(R u15 Z619 15)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z4885 u72 72),(R Z7808 u108 108),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2329,Z5491,Z2329,Z2329⟩,⟨Z3068,(R Z6344 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4252,Z7247,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1787 u33 33),Z5137,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z5586 u90 90),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨(R Z3225 u118 118),Z6631,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3506,Z6962,(R Z113 u4 4)⟩,⟨Z1081,Z4649,Z7471,Z1081⟩,⟨Z2035,Z5292,Z2035,Z2035⟩,⟨Z2693,Z5861,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z426 1),Z3759,Z7055,(R u1 Z426 1)⟩,⟨Z1297,(R (R Z4799 u72 72) u90 90),(R Z7678 u108 108),Z1297⟩,⟨Z2168,Z5391,Z2168,Z2168⟩,⟨(R u113 Z2943 113),Z6156,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4024 u72 72),Z7167,(R u79 Z660 79)⟩,⟨Z1492,(R Z4901 u72 72),(R Z7830 u118 118),Z1492⟩,⟨(R u38 Z2353 38),(R Z5515 u90 90),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3101,Z6448,Z3101,Z3101⟩⟩,⟨⟨(R Z911 u90 90),Z4312,(R Z7276 u118 118),(R Z911 u90 90)⟩,⟨(R u34 Z1820 34),Z5179,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2531 113),Z5668,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3250 127),(R Z6667 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z194,Z3582,Z6986,Z194⟩,⟨Z1119,Z4696,Z7575,Z1119⟩,⟨Z2061,Z5309,Z2061,Z2061⟩,⟨(R Z2750 u118 118),Z6039,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z480 u12 12),Z3813,Z7096,(R Z480 u12 12)⟩,⟨Z1343,(R (R Z4819 u72 72) u90 90),Z7715,Z1343⟩,⟨Z2229,Z5410,Z2229,Z2229⟩,⟨Z2984,Z6220,Z2984,Z2984⟩⟩,⟨⟨Z707,Z4140,Z7187,Z707⟩,⟨(R u96 Z1528 96),Z5073,(R Z7847 u108 108),(R u96 Z1528 96)⟩,⟨Z2375,(R Z5545 u90 90),Z2375,Z2375⟩,⟨(R u63 Z3128 63),Z6519,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z964,(R Z4372 u90 90),Z7329,Z964⟩,⟨(R u38 Z1879 38),Z5204,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z5767,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3291 127),Z6700,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3393,Z6904,(R u65 Z22 65)⟩,⟨Z1005,Z4462,(R Z7378 u108 108),Z1005⟩,⟨(R u38 (R u34 Z1941 34) 38),(R Z5229 u90 90),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u113 Z2634 113),Z5820,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3661,Z7019,(R u38 Z267 38)⟩,⟨(R u24 Z1185 24),(R Z4765 u72 72),(R (R Z7625 u108 108) u118 118),(R u24 Z1185 24)⟩,⟨Z2115,(R Z5333 u90 90),Z2115,Z2115⟩,⟨(R u127 Z2850 127),Z6087,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3873,Z7121,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1396,(R Z4863 u72 72),(R Z7788 u108 108),Z1396⟩,⟨(R Z2264 u12 12),Z5444,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 Z3024 63),(R Z6288 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4208,Z7229,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5105 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5574 u90 90),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3200,Z6604,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3462,Z6929,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1057,Z4574,Z7427,Z1057⟩,⟨Z2019,Z5255,Z2019,Z2019⟩,⟨Z2679,Z5847,Z2679,Z2679⟩⟩,⟨⟨(R u79 Z340 79),Z3722,Z7038,(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),(R (R Z4785 u72 72) u90 90),Z7661,(R Z1283 u90 90)⟩,⟨(R u34 Z2145 34),Z5356,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6128,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z630 15),(R Z3986 u72 72),Z7155,(R u15 Z630 15)⟩,⟨Z1468,(R Z4889 u72 72),(R Z7813 u118 118),Z1468⟩,⟨Z2339,Z5499,Z2339,Z2339⟩,⟨Z3085,Z6408,Z3085,Z3085⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4264,(R Z7260 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1796,Z5155,Z1796,Z1796⟩,⟨(R u49 Z2509 49),Z5612,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3232 63),Z6639,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3525,Z6970,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1086,Z4660,(R Z7480 u108 108),Z1086⟩,⟨Z2039,Z5297,Z2039,Z2039⟩,⟨Z2697,Z5866,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z441 65),Z3763,Z7061,(R u65 Z441 65)⟩,⟨Z1301,(R Z4805 u72 72),(R Z7683 u118 118),Z1301⟩,⟨(R (R Z2183 u98 98) u108 108),Z5397,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u113 Z2953 113),Z6168,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z689,(R Z4036 u72 72),Z7171,Z689⟩,⟨(R Z1497 u95 95),Z5058,(R Z7834 u108 108),(R Z1497 u95 95)⟩,⟨(R u38 Z2357 38),(R Z5520 u90 90),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3112,Z6464,Z3112,Z3112⟩⟩,⟨⟨(R Z915 u90 90),Z4322,(R Z7284 u108 108),(R Z915 u90 90)⟩,⟨(R u34 Z1830 34),Z5188,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2535 113),Z5690,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3255 127),(R Z6675 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3595,Z7001,(R u65 Z225 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z4710,(R Z7583 u108 108),(R (R Z1126 u88 88) u118 118)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5313 u90 90),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u38 Z2769 38),Z6051,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z484,Z3829,Z7101,Z484⟩,⟨Z1364,(R (R Z4823 u72 72) u90 90),(R Z7724 u108 108),Z1364⟩,⟨(R Z2236 u108 108),Z5415,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2992,Z6232,Z2992,Z2992⟩⟩,⟨⟨Z717,Z4168,Z7195,Z717⟩,⟨Z1535,Z5081,(R Z7851 u118 118),Z1535⟩,⟨Z2381,(R Z5549 u90 90),Z2381,Z2381⟩,⟨(R u127 Z3152 127),Z6532,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z969,(R Z4396 u90 90),Z7336,Z969⟩,⟨Z1917,(R Z5208 u90 90),Z1917,Z1917⟩,⟨(R u49 (R u34 Z2551 34) 49),Z5771,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u127 Z3295 127),(R Z6711 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,Z6909,(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),Z4488,Z7382,(R u68 Z1012 68)⟩,⟨Z1977,(R Z5233 u90 90),Z1977,Z1977⟩,⟨Z2652,Z5824,Z2652,Z2652⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3683,(R Z7025 u118 118),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1192 24),(R (R Z4770 u72 72) u90 90),Z7629,(R u24 Z1192 24)⟩,⟨Z2122,(R Z5338 u90 90),Z2122,Z2122⟩,⟨Z2860,(R Z6095 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z556 79),Z3878,Z7127,(R u79 Z556 79)⟩,⟨(R (R Z1415 u12 12) u32 32),(R Z4867 u72 72),(R Z7796 u118 118),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2295,Z5452,Z2295,Z2295⟩,⟨(R u127 Z3049 127),Z6308,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4236,Z7234,(R u79 Z755 79)⟩,⟨(R u38 (R u34 Z1725 34) 38),(R Z5110 u90 90),(R u38 (R u34 Z1725 34) 38),(R u38 (R u34 Z1725 34) 38)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5578 u90 90),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3209,Z6616,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3489,Z6934,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1072,Z4624,Z7437,Z1072⟩,⟨Z2027,Z5271,Z2027,Z2027⟩,⟨Z2684,Z5851,Z2684,Z2684⟩⟩,⟨⟨(R u79 Z346 79),Z3729,Z7044,(R u79 Z346 79)⟩,⟨Z1289,(R Z4791 u72 72),(R Z7668 u108 108),Z1289⟩,⟨Z2149,Z5374,Z2149,Z2149⟩,⟨Z2912,Z6140,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z645 79),(R Z3998 u72 72),Z7159,(R u79 Z645 79)⟩,⟨Z1478,(R Z4893 u72 72),Z7820,Z1478⟩,⟨Z2344,Z5504,Z2344,Z2344⟩,⟨Z3091,Z6428,Z3091,Z3091⟩⟩,⟨⟨Z877,Z4288,Z7265,Z877⟩,⟨Z1808,Z5170,Z1808,Z1808⟩,⟨(R u49 Z2518 49),Z5635,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3238 63),(R Z6648 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3563,Z6976,(R u65 Z129 65)⟩,⟨(R u24 Z1090 24),Z4676,(R Z7486 u118 118),(R u24 Z1090 24)⟩,⟨(R u38 Z2043 38),Z5301,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u49 Z2707 49),Z5870,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3774,Z7067,(R u65 Z450 65)⟩,⟨Z1305,(R Z4809 u72 72),(R Z7687 u118 118),Z1305⟩,⟨(R Z2187 u98 98),Z5402,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2961,Z6192,Z2961,Z2961⟩⟩,⟨⟨Z695,(R Z4044 u72 72),Z7177,Z695⟩,⟨Z1506,Z5063,Z7839,Z1506⟩,⟨Z2361,(R Z5526 u90 90),Z2361,Z2361⟩,⟨(R Z3120 u108 108),(R Z6476 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z926,Z4348,(R Z7288 u118 118),Z926⟩,⟨Z1850,(R Z5194 u90 90),Z1850,Z1850⟩,⟨(R u113 Z2539 113),Z5698,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z6683 u108 108) u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3632,(R Z7007 u118 118),(R u65 Z233 65)⟩,⟨(R u24 Z1133 24),Z4722,Z7587,(R u24 Z1133 24)⟩,⟨(R (R Z2082 u72 72) u102 102),Z5319,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u63 Z2808 63),Z6059,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u76 Z496 76),Z3842,(R Z7105 u118 118),(R u76 Z496 76)⟩,⟨Z1371,(R Z4831 u72 72),(R Z7728 u118 118),Z1371⟩,⟨Z2241,(R Z5419 u90 90),Z2241,Z2241⟩,⟨Z3003,Z6259,Z3003,Z3003⟩⟩,⟨⟨(R Z721 u80 80),Z4180,Z7215,(R Z721 u80 80)⟩,⟨(R u96 Z1542 96),Z5085,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2390,(R Z5561 u90 90),Z2390,Z2390⟩,⟨(R u127 Z3163 127),Z6576,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z974,(R Z4409 u90 90),Z7342,Z974⟩,⟨(R Z1922 u102 102),Z5214,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2593 u98 98) u118 118),Z5775,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z6889,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37159 ok37159)
