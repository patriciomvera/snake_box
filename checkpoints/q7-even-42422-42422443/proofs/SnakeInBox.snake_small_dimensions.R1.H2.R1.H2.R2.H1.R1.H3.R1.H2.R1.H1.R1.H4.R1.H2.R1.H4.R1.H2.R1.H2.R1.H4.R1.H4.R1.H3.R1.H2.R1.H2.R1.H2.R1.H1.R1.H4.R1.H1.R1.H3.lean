import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s20353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131952334995520) (lf 57349) (lf 57349)) (node (lf 95668720124038) (lf 909804096918732812) (lf 95668720124038) (lf 95668720124038)) (node (lf 53332287348761) (lf 118758396592166) (lf 53332287348761) (lf 53332287348761)) (lf 2023647)) (node (node (lf 9740061028098481635332) (lf 10469212184) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 94905178124558541550600218) (lf 12819251250) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 9002983988851651575868) (lf 1876069) (lf 1876069)) (lf 3260715)) (node (node (lf 720655664502898824) (lf 1135030259721961512) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 58829979639883) (lf 1004421477716131914) (lf 58829979639883) (lf 58829979639883)) (lf 16175177957) (lf 3473761)) (node (node (lf 10478020867438799962132) (lf 119861129461846) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1728595) (lf 118756651761676) (lf 1728595) (lf 1728595)) (lf 1675407238955302996) (lf 1597464))) (node (node (node (lf 1335431) (lf 954876381639639118) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 1004400583371014164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1843419) (lf 97867943788586) (lf 1843419) (lf 1843419)) (lf 17248952545)) (node (node (lf 11476787339) (lf 14630469656) (lf 11476787339) (lf 11476787339)) (node (lf 12685107357) (lf 14966997074) (lf 12685107357) (lf 12685107357)) (lf 16443547845) (lf 3522875)) (node (node (lf 14161436819) (lf 963886880033259604) (lf 14161436819) (lf 14161436819)) (node (lf 1663173) (lf 1062972122102333528) (lf 1663173) (lf 1663173)) (lf 16175194347) (lf 3342701)) (node (node (lf 188431) (lf 8855446078252865290324) (lf 188431) (lf 188431)) (node (lf 48933972369477) (lf 127553281785876) (lf 48933972369477) (lf 48933972369477)) (lf 2105589) (lf 10939187240))) (node (node (node (lf 4630683653) (lf 1135030262339436640) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852390) (lf 778276) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 778319) (lf 129754989428796) (lf 778319) (lf 778319)) (lf 3375377)) (node (node (lf 95118293082253) (lf 1080949679992602652) (lf 95118293082253) (lf 95118293082253)) (node (lf 11806492703664705601568) (lf 1004418177570586674) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 15503777959) (lf 3211591)) (node (node (lf 1237015) (lf 16912449590) (lf 1237015) (lf 1237015)) (node (lf 1062963874826322060) (lf 91268592222216) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 13577380161132188991568) (lf 3375485)) (node (node (lf 8191210140627507527822) (lf 1004393985495842824) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14295916693) (lf 1098969576328445988) (lf 14295916693) (lf 14295916693)) (lf 16980599003) (lf 123156846370912))) (node (node (node (lf 10134560903) (lf 1134986279256391696) (lf 10134560903) (lf 10134560903)) (node (lf 2007219) (lf 129749620613156) (lf 2007219) (lf 2007219)) (node (lf 942183) (lf 127556905664586) (lf 942183) (lf 942183)) (lf 3522845)) (node (node (lf 11745222791) (lf 12482723880) (lf 11745222791) (lf 11745222791)) (node (lf 14295801989) (lf 1099000917779185732) (lf 14295801989) (lf 14295801989)) (lf 15906726059) (lf 3162451)) (node (node (lf 1269787) (lf 16912449600) (lf 1269787) (lf 1269787)) (node (lf 53331750412305) (lf 8560226073697495678984) (lf 53331750412305) (lf 53331750412305)) (lf 7718199347) (lf 89619861667856)) (node (node (lf 1335331) (lf 1062954524547579912) (lf 1335331) (lf 1335331)) (node (lf 47834326425623) (lf 1062957271447273508) (lf 47834326425623) (lf 47834326425623)) (lf 9445872513900345131196) (lf 927843788759089210)))) (node (node (node (node (lf 548869) (lf 13826023502) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 1004418175020449804) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101272279) (lf 7453286337776762372134) (lf 15101272279) (lf 15101272279)) (lf 9445859000902036996286)) (node (node (lf 79174032212100) (lf 11543248920) (lf 79174032212100) (lf 79174032212100)) (node (lf 138001260044443) (lf 13154902084) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047258149) (lf 8560235113882099269700) (lf 7047258149) (lf 7047258149)) (lf 3440943)) (node (node (lf 936836693155233928) (lf 12483657786) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12175328513094792527882) (lf 1004418179583852624) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16175177901) (lf 3162467)) (node (node (lf 86322065875085) (lf 123159932829786) (lf 86322065875085) (lf 86322065875085)) (node (lf 102158438020456222141603906) (lf 7969840193544191967244) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2007269) (lf 89620667088924))) (node (node (node (lf 1335443) (lf 1080977171206242382) (lf 1335443) (lf 1335443)) (node (lf 130304812884139) (lf 1004411578487455764) (lf 130304812884139) (lf 130304812884139)) (node (lf 1794205) (lf 127554758180906) (lf 1794205) (lf 1794205)) (lf 3227907)) (node (node (lf 1155085) (lf 10469310492) (lf 1155085) (lf 1155085)) (node (lf 16980091053) (lf 15570821224) (lf 16980091053) (lf 16980091053)) (lf 7047274535) (lf 3440961)) (node (node (lf 15944596496389) (lf 1080983768879988826) (lf 15944596496389) (lf 15944596496389)) (node (lf 1663117) (lf 630578717038575624) (lf 1663117) (lf 1663117)) (lf 16040943823) (lf 3457393)) (node (node (lf 1319055) (lf 1826879) (lf 1319055) (lf 1319055)) (node (lf 46734814781461) (lf 7969876226739257507860) (lf 46734814781461) (lf 46734814781461)) (lf 17248887001) (lf 1597480))) (node (node (node (lf 13221568645) (lf 9663873040) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260774) (lf 122608700391460) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827023) (lf 114362363281476) (lf 1827023) (lf 1827023)) (lf 3178773)) (node (node (lf 6346382602072256233604) (lf 117658213859356) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 614467) (lf 945859282216828988) (lf 614467) (lf 614467)) (lf 13282160193960349040680) (lf 3244363)) (node (node (lf 5838675991) (lf 123157785346106) (lf 5838675991) (lf 5838675991)) (node (lf 100949364644900102929432590) (lf 107761266884616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507057856721) (lf 3539325)) (node (node (lf 4362346525) (lf 14966390792) (lf 4362346525) (lf 4362346525)) (node (lf 14564368581) (lf 13153894436) (lf 14564368581) (lf 14564368581)) (lf 16846250203) (lf 13087653934))) (node (node (node (lf 13355835527) (lf 954842291477413904) (lf 13355835527) (lf 13355835527)) (node (lf 2007189) (lf 14966636582) (lf 2007189) (lf 2007189)) (node (lf 1925349) (lf 127557308317776) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 1187857) (lf 116553870213160) (lf 1187857) (lf 1187857)) (node (lf 12027736550504854511682) (lf 945864779774967878) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16846250155) (lf 3211609)) (node (node (lf 6107127827) (lf 1135039055815114816) (lf 6107127827) (lf 6107127827)) (node (lf 1513262256791076880) (lf 8707836055084459556872) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16577880275) (lf 89619861864464)) (node (node (lf 417827) (lf 666609717040283660) (lf 417827) (lf 417827)) (node (lf 119311441748119) (lf 1062977062656868388) (lf 119311441748119) (lf 119311441748119)) (lf 1007711) (lf 1008908582051905594)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14631067738) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1062926485121916940) (lf 1400875) (lf 1400875)) (node (lf 12765696389844703002650) (lf 7453367402570055188518) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 8658067521)) (node (node (lf 9664798852) (lf 102258876825624) (lf 9664798852) (lf 9664798852)) (node (lf 9224227824150619963546) (lf 14966898758) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564549) (lf 9003074071839315427408) (lf 7852564549) (lf 7852564549)) (lf 3162419)) (node (node (lf 5570207763) (lf 131952938975296) (lf 5570207763) (lf 5570207763)) (node (lf 15772278987) (lf 1099000918584492112) (lf 15772278987) (lf 15772278987)) (lf 16980484269) (lf 3211625)) (node (node (lf 103914386137229) (lf 138553498501216) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211795902611) (lf 1098959680723779604) (lf 118211795902611) (lf 118211795902611)) (lf 2023667) (lf 927831143905607708))) (node (node (node (lf 872488965) (lf 1080980469741125716) (lf 872488965) (lf 872488965)) (node (lf 129754989961386) (lf 1004418175557320724) (lf 129754989961386) (lf 129754989961386)) (node (lf 2072789) (lf 127555295051826) (lf 2072789) (lf 2072789)) (lf 3318163)) (node (node (lf 9887580933094851559428) (lf 11544002588) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 516155) (lf 15838576735) (lf 516155) (lf 516155)) (lf 16040927463) (lf 3547567)) (node (node (lf 10182981044251920580612) (lf 119858445107246) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14027366541) (lf 81372987424776) (lf 14027366541) (lf 14027366541)) (lf 16040714415) (lf 3178869)) (node (node (lf 1269903) (lf 134155384815679) (lf 1269903) (lf 1269903)) (node (lf 64327403610133) (lf 9003056024455457079316) (lf 64327403610133) (lf 64327403610133)) (lf 1153056760913527000) (lf 11544059958))) (node (node (node (lf 882786900221427845) (lf 85771570872336) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1466419) (lf 122609103093796) (lf 1466419) (lf 1466419)) (node (lf 106390194929471083827036192) (lf 129755526299716) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3375385)) (node (node (lf 5301739535) (lf 138548935098396) (lf 5301739535) (lf 5301739535)) (node (lf 1663171) (lf 936856481008582724) (lf 1663171) (lf 1663171)) (lf 131957033582820) (lf 3490127)) (node (node (lf 117657878806662) (lf 8265105217603160948794) (lf 117657878806662) (lf 117657878806662)) (node (lf 131405532684431) (lf 127552476479496) (lf 131405532684431) (lf 131405532684431)) (lf 1153054011731837136) (lf 3506559)) (node (node (lf 6509830169) (lf 891817738707189768) (lf 6509830169) (lf 6509830169)) (node (lf 119311307415701) (lf 14093533220) (lf 119311307415701) (lf 119311307415701)) (lf 2072701) (lf 1597494))) (node (node (node (lf 1122313) (lf 117657408552976) (lf 1122313) (lf 1122313)) (node (lf 65424633258007) (lf 1004418176765280294) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925351) (lf 134154512400466) (lf 1925351) (lf 1925351)) (lf 3227941)) (node (node (lf 10035389081661512728588) (lf 14630469672) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 127008023109831) (lf 1062958370959122502) (lf 127008023109831) (lf 127008023109831)) (lf 68727060930667) (lf 3440987)) (node (node (lf 14698127515) (lf 123159127523406) (lf 14698127515) (lf 14698127515)) (node (lf 132506252353743) (lf 81373255860236) (lf 132506252353743) (lf 132506252353743)) (lf 16309182643) (lf 954852740864573456)) (node (node (lf 1315073083908046852) (lf 1004393985764278284) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 9076798002144061571270) (lf 7453250308979743342630) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105595) (lf 1335360)))) (node (node (node (node (lf 1335429) (lf 16107044899) (lf 1335429) (lf 1335429)) (node (lf 102816082665643) (lf 1004393986301149204) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698569883) (lf 8560199068592405823526) (lf 14698569883) (lf 14698569883)) (lf 2105597)) (node (node (lf 5033287691) (lf 138546787123224) (lf 5033287691) (lf 5033287691)) (node (lf 68723839311931) (lf 13960208464) (lf 68723839311931) (lf 68723839311931)) (lf 16443580645) (lf 3424567)) (node (node (lf 14161191059) (lf 14631141466) (lf 14161191059) (lf 14161191059)) (node (lf 14027415749) (lf 1062964968028889170) (lf 14027415749) (lf 14027415749)) (lf 7584210991) (lf 3195245)) (node (node (lf 778273) (lf 8265105228598277226574) (lf 778273) (lf 778273)) (node (lf 8929188018558074372242) (lf 111060607123476) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577781975) (lf 1008895937198424092))) (node (node (node (lf 1409392645) (lf 1135024764781297750) (lf 1409392645) (lf 1409392645)) (node (lf 129754989961356) (lf 1099000914557960212) (lf 129754989961356) (lf 129754989961356)) (node (lf 1826911) (lf 114361826410556) (lf 1826911) (lf 1826911)) (lf 3178765)) (node (node (lf 1206980094371930116) (lf 7600896313666168111132) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1564847) (lf 16376389748) (lf 1564847) (lf 1564847)) (lf 16040911047) (lf 3260741)) (node (node (lf 14295408787) (lf 524342) (lf 14295408787) (lf 14295408787)) (node (lf 1941701) (lf 9002677715489687502856) (lf 1941701) (lf 1941701)) (lf 13577380161132323242088) (lf 3252619)) (node (node (lf 1564823) (lf 666607518017028104) (lf 1564823) (lf 1564823)) (node (lf 134704738771155) (lf 909818389160312868) (lf 134704738771155) (lf 134704738771155)) (lf 8255332443) (lf 1597612))) (node (node (node (lf 4764852231) (lf 79169132494864) (lf 4764852231) (lf 4764852231)) (node (lf 16308986035) (lf 122609640030244) (lf 16308986035) (lf 16308986035)) (node (lf 9445746397715736690848) (lf 127556637229126) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3375389)) (node (node (lf 11745239183) (lf 11543248936) (lf 11745239183) (lf 11745239183)) (node (lf 1459212463387459588) (lf 1004421477313478724) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 7315742763) (lf 3244369)) (node (node (lf 10330320810210796666888) (lf 14362001472) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8781650092566125265038) (lf 7969876220142187741192) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7852679251) (lf 102265520676922)) (node (node (lf 10805813393) (lf 936853734980976648) (lf 10805813393) (lf 10805813393)) (node (lf 134704470204565) (lf 16375513124) (lf 134704470204565) (lf 134704470204565)) (lf 16980599021) (lf 131952334995510))) (node (node (node (lf 22541129293829) (lf 8265096187314162008080) (lf 22541129293829) (lf 22541129293829)) (node (lf 33539064487979) (lf 12819185706) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 129757942218856) (lf 1990891) (lf 1990891)) (lf 3162407)) (node (node (lf 114908697059465) (lf 1008922871206674472) (lf 114908697059465) (lf 114908697059465)) (node (lf 1035941177349128326) (lf 1004417079669555274) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1639378441399517284) (lf 3318163)) (node (node (lf 1286173) (lf 119860995244116) (lf 1286173) (lf 1286173)) (node (lf 15101206673) (lf 91268860657676) (lf 15101206673) (lf 15101206673)) (lf 1675407238955417700) (lf 1080953530431176720)) (node (node (lf 1315106069256880132) (lf 1004400582834143244) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 9076798001593970114710) (lf 107763280150566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105535) (lf 116553870213155))))) (node (node (node (node (node (lf 90117) (lf 138549404860480) (lf 90117) (lf 90117)) (node (lf 126455515504802) (lf 1004413776973873164) (lf 126455515504802) (lf 126455515504802)) (node (lf 53332287332377) (lf 127554489745446) (lf 53332287332377) (lf 53332287332377)) (lf 2023615)) (node (node (lf 9740061028098951421958) (lf 1008892084880637976) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 102816351084699) (lf 14966734898) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 8707800059272789360708) (lf 7315726437) (lf 7315726437)) (lf 3309867)) (node (node (lf 7674566190327676371080) (lf 1135039055815114792) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 50033081278475) (lf 1044946171204460618) (lf 50033081278475) (lf 50033081278475)) (lf 132507057823917) (lf 3490145)) (node (node (lf 10478020867438799962124) (lf 123159664394326) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 50033618231379) (lf 127552744914956) (lf 50033618231379) (lf 50033618231379)) (lf 2007283) (lf 123156241842200))) (node (node (node (lf 1597575) (lf 963883580894396494) (lf 1597575) (lf 1597575)) (node (lf 8633913990596238000266) (lf 882786897200971796) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15101288605) (lf 103365502009386) (lf 15101288605) (lf 15101288605)) (lf 3162371)) (node (node (lf 11476885643) (lf 15033171992) (lf 11476885643) (lf 11476885643)) (node (lf 16980091067) (lf 14497079384) (lf 16980091067) (lf 16980091067)) (lf 1099008067021611204) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 1008922876307046484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906463941) (lf 1062977062656868447) (lf 15906463941) (lf 15906463941)) (lf 16175194343) (lf 3285391)) (node (node (lf 86441664369572614215221262) (lf 9298239993616737894484) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 64327403610195) (lf 129752305074196) (lf 64327403610195) (lf 64327403610195)) (lf 16443580633) (lf 102265520603176))) (node (node (node (lf 4630814725) (lf 1135039058432458864) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594852366) (lf 1826852) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1843423) (lf 134153036005436) (lf 1843423) (lf 1843423)) (lf 3457297)) (node (node (lf 10537279629) (lf 1134992876326354972) (lf 10537279629) (lf 10537279629)) (node (lf 1441222253865320480) (lf 1062972119552196658) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 9076870068535266164902) (lf 3227975)) (node (node (lf 1677910035) (lf 12482773050) (lf 1677910035) (lf 1677910035)) (node (lf 1695823) (lf 7674593206973476683784) (lf 1695823) (lf 1695823)) (lf 132507192107241) (lf 3391869)) (node (node (lf 1318945) (lf 9127321608) (lf 1318945) (lf 1318945)) (node (lf 134704470319301) (lf 11408850980) (lf 134704470319301) (lf 134704470319301)) (lf 16980598971) (lf 131952939393136))) (node (node (node (lf 11208302727) (lf 11543904272) (lf 11208302727) (lf 11208302727)) (node (lf 12685041813) (lf 129757338239012) (lf 12685041813) (lf 12685041813)) (node (lf 942187) (lf 129755928952906) (lf 942187) (lf 942187)) (lf 3359007)) (node (node (lf 13892706439) (lf 1008908577555300392) (lf 13892706439) (lf 13892706439)) (node (lf 1026937276495052932) (lf 909835982755938374) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040943819) (lf 3277139)) (node (node (lf 3959660571) (lf 1080980466318344256) (lf 3959660571) (lf 3959660571)) (node (lf 62127843434513) (lf 7969939270536971042824) (lf 62127843434513) (lf 62127843434513)) (lf 16577896691) (lf 94568939913232)) (node (node (lf 303139) (lf 1062924286098661384) (lf 303139) (lf 303139)) (node (lf 65426780905495) (lf 1098986069003108388) (lf 65426780905495) (lf 65426780905495)) (lf 1056891) (lf 954865386523361338)))) (node (node (node (node (lf 90119) (lf 14227767331) (lf 90119) (lf 90119)) (node (lf 57727112241189) (lf 972854491702034444) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101272277) (lf 7231970444888118886438) (lf 15101272277) (lf 15101272277)) (lf 2105473)) (node (node (lf 79174032212100) (lf 1409048) (lf 79174032212100) (lf 79174032212100)) (node (lf 7010609527555859234970) (lf 13154115652) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852630117) (lf 8707908145663846449220) (lf 7852630117) (lf 7852630117)) (lf 3457327)) (node (node (lf 936836693155217544) (lf 1409088) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12175328519691862294538) (lf 1004421478118785104) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16980484325) (lf 3260771)) (node (node (lf 10537361557) (lf 131956025983066) (lf 10537361557) (lf 10537361557)) (node (lf 102158438002440724053245970) (lf 9932406804) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2007253) (lf 837759151358033948))) (node (node (node (lf 1597587) (lf 1135020366734786638) (lf 1597587) (lf 1597587)) (node (lf 130303739125901) (lf 909808494965243924) (lf 130303739125901) (lf 130303739125901)) (node (lf 1843413) (lf 103366038880306) (lf 1843413) (lf 1843413)) (lf 3260675)) (node (node (lf 15944059559947) (lf 954848888546983964) (lf 15944059559947) (lf 15944059559947)) (node (lf 16980091037) (lf 15570108511) (lf 16980091037) (lf 16980091037)) (lf 7986798663) (lf 3473729)) (node (node (lf 46731190542357) (lf 1080987067414872160) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906463885) (lf 76974940848136) (lf 15906463885) (lf 15906463885)) (lf 16040943791) (lf 3482023)) (node (node (lf 1564833) (lf 107764958093380) (lf 1564833) (lf 1564833)) (node (lf 64327135158293) (lf 8560172037099036901396) (lf 64327135158293) (lf 64327135158293)) (lf 2105577) (lf 119857706909736))) (node (node (node (lf 10000375941) (lf 702640709391581200) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 108858027065380) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12986944728738332016672) (lf 115461874925636) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3277077)) (node (node (lf 1171471) (lf 119857237147676) (lf 1171471) (lf 1171471)) (node (lf 680003) (lf 1004411581708681284) (lf 680003) (lf 680003)) (lf 1621353597059760168) (lf 3293515)) (node (node (lf 5838921751) (lf 131953878499386) (lf 5838921751) (lf 5838921751)) (node (lf 131405666967755) (lf 111059801817096) (lf 131405666967755) (lf 131405666967755)) (lf 9445818464107210014928) (lf 3359103)) (node (node (lf 6509830173) (lf 1004400582565707784) (lf 6509830173) (lf 6509830173)) (node (lf 16443449557) (lf 13288128548) (lf 16443449557) (lf 16443449557)) (lf 16846250171) (lf 102265520603190))) (node (node (node (lf 11208417415) (lf 1008885487811166224) (lf 11208417415) (lf 11208417415)) (node (lf 134153036513428) (lf 1004410480183771174) (lf 134153036513428) (lf 134153036513428)) (node (lf 1990885) (lf 129756331606096) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 44531361898509) (lf 123151745286184) (lf 44531361898509) (lf 44531361898509)) (node (lf 12027664488512300269574) (lf 1004418178912763974) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15772246187) (lf 3277145)) (node (node (lf 6107127819) (lf 116562057658446) (lf 6107127819) (lf 6107127819)) (node (lf 15101206735) (lf 9002983960264349253640) (lf 15101206735) (lf 15101206735)) (lf 16577880243) (lf 10939924496)) (node (node (lf 1368227) (lf 1004384090159480844) (lf 1368227) (lf 1368227)) (node (lf 135804250415303) (lf 1099008059235991588) (lf 135804250415303) (lf 135804250415303)) (lf 974959) (lf 1080966176089964602)))) (node (node (node (node (lf 1106053) (lf 14631329882) (lf 1106053) (lf 1106053)) (node (lf 58827831894059) (lf 1099000914021089292) (lf 58827831894059) (lf 58827831894059)) (node (lf 12765696389844702937114) (lf 7674728331454972461094) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 8657969249)) (node (node (lf 1138699) (lf 1135009369000722456) (lf 1138699) (lf 1138699)) (node (lf 9224227823600260169882) (lf 13557555274) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 9003056058540317540434) (lf 7852564517) (lf 7852564517)) (lf 3227955)) (node (node (lf 5570453523) (lf 13825835086) (lf 5570453523) (lf 5570453523)) (node (lf 15772377291) (lf 972892974609006674) (lf 15772377291) (lf 15772377291)) (lf 9298240007368016167084) (lf 3309929)) (node (node (lf 10537312397) (lf 138554572243056) (lf 10537312397) (lf 10537312397)) (node (lf 133605361377491) (lf 91269397528596) (lf 133605361377491) (lf 133605361377491)) (lf 2023655) (lf 954852741669879836))) (node (node (node (lf 1409359877) (lf 1008923975214694486) (lf 1409359877) (lf 1409359877)) (node (lf 129753983303820) (lf 1044916484390510612) (lf 129753983303820) (lf 129753983303820)) (node (lf 1745053) (lf 107764756545596) (lf 1745053) (lf 1745053)) (lf 3350935)) (node (node (lf 1206973497100812292) (lf 1008900885000749084) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 516151) (lf 15839518828) (lf 516151) (lf 516151)) (lf 16577798375) (lf 3178821)) (node (node (lf 10182981046450943836164) (lf 123156980039726) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1941713) (lf 7231790284410349322248) (lf 1941713) (lf 1941713)) (lf 8855513644349823500462) (lf 3277173)) (node (node (lf 1564827) (lf 860264503768612872) (lf 1564827) (lf 1564827)) (node (lf 64327135043605) (lf 11140382756) (lf 64327135043605) (lf 64327135043605)) (lf 2056315) (lf 102266125443130))) (node (node (node (lf 1105927) (lf 7822122127965194256400) (lf 1105927) (lf 1105927)) (node (lf 32439284424723) (lf 114355585286180) (lf 32439284424723) (lf 32439284424723)) (node (lf 15101272273) (lf 134153572876356) (lf 15101272273) (lf 15101272273)) (lf 3424537)) (node (node (lf 5301985295) (lf 9298086840443081441308) (lf 5301985295) (lf 5301985295)) (node (lf 1728707) (lf 1004417079266902084) (lf 1728707) (lf 1728707)) (lf 1925227) (lf 3539279)) (node (node (lf 13745439023113) (lf 9298239979323086733370) (lf 13745439023113) (lf 13745439023113)) (node (lf 8781650092566125297862) (lf 129751499767816) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1153054011731804368) (lf 3539327)) (node (node (lf 4362346513) (lf 1004411577682149384) (lf 4362346513) (lf 4362346513)) (node (lf 16443416773) (lf 14496235556) (lf 16443416773) (lf 16443416773)) (lf 68727329366077) (lf 113260637044790))) (node (node (node (lf 13745036271623) (lf 123154966773776) (lf 13745036271623) (lf 13745036271623)) (node (lf 65424633159703) (lf 1004421475300212774) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990887) (lf 127557845188696) (lf 1990887) (lf 1990887)) (lf 3260709)) (node (node (lf 10035389081661512728584) (lf 15033172008) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 118211393151111) (lf 1062972120894373958) (lf 118211393151111) (lf 118211393151111)) (lf 68727060930661) (lf 3473755)) (node (node (lf 12550627475) (lf 131955220676686) (lf 12550627475) (lf 12550627475)) (node (lf 123709085573265) (lf 7231790286609372577804) (lf 123709085573265) (lf 123709085573265)) (lf 9224480056519836713138) (lf 963859940119330832)) (node (node (lf 1315106069458231330) (lf 12818939916) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8191327264458147414166) (lf 8707628905994274553894) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105591) (lf 548928)))) (node (node (node (node (lf 1597573) (lf 16107462768) (lf 1597573) (lf 1597573)) (node (lf 129205167038635) (lf 12819005460) (lf 129205167038635) (lf 129205167038635)) (node (lf 16846119115) (lf 8707773021182350671910) (lf 16846119115) (lf 16846119115)) (lf 17249050865)) (node (node (lf 2885902347) (lf 13825064984) (lf 2885902347) (lf 2885902347)) (node (lf 68723570860061) (lf 13959422032) (lf 68723570860061) (lf 68723570860061)) (lf 15638241477) (lf 3359035)) (node (node (lf 14161207443) (lf 15033794656) (lf 14161207443) (lf 14161207443)) (node (lf 1712331) (lf 1062972121699680338) (lf 1712331) (lf 1712331)) (lf 7449960495) (lf 3244397)) (node (node (lf 221207) (lf 8265123242996786741326) (lf 221207) (lf 221207)) (node (lf 8929206032956583854226) (lf 114359142055956) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2023669) (lf 1080953531236483100))) (node (node (node (lf 2483134469) (lf 1080983768276009050) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 122606686879780) (lf 1433647) (lf 1433647)) (node (lf 794719) (lf 115461338054716) (lf 794719) (lf 794719)) (lf 3244301)) (node (node (lf 9731940491) (lf 8855274910680699322396) (lf 9731940491) (lf 9731940491)) (node (lf 1441187619047702560) (lf 1004411580500721714) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 16040911015) (lf 3293509)) (node (node (lf 10537312389) (lf 14227767350) (lf 10537312389) (lf 10537312389)) (node (lf 1613965) (lf 9127100424) (lf 1613965) (lf 1613965)) (lf 13577312605488510992464) (lf 3449251)) (node (node (lf 1826967) (lf 1004384089891045384) (lf 1826967) (lf 1826967)) (node (lf 119311307530389) (lf 936839987327189028) (lf 119311307530389) (lf 119311307530389)) (lf 8255135803) (lf 116559776604244))) (node (node (node (lf 4764917767) (lf 9664004112) (lf 4764917767) (lf 4764917767)) (node (lf 1089973376418857106) (lf 118753631862820) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 843877) (lf 129755660517446) (lf 843877) (lf 843877)) (lf 3391773)) (node (node (lf 13892722831) (lf 1409064) (lf 13892722831) (lf 13892722831)) (node (lf 1459221259480481796) (lf 1044942872669577284) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7181262891) (lf 3260753)) (node (node (lf 84628054144109948558278664) (lf 14630469696) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8781650092016033906830) (lf 8560172030501967134728) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7852679219) (lf 117658683621443)) (node (node (lf 15100813469) (lf 945830694914506760) (lf 15100813469) (lf 15100813469)) (node (lf 9002984002601856041108) (lf 972880879511109668) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17249050861) (lf 138549404860470))) (node (node (node (lf 22541666230281) (lf 9298113855443775946768) (lf 22541666230281) (lf 22541666230281)) (node (lf 32439015923739) (lf 11409285162) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925283) (lf 134155988795496) (lf 1925283) (lf 1925283)) (lf 3326247)) (node (node (lf 88520417976457) (lf 1080980466318344232) (lf 88520417976457) (lf 88520417976457)) (node (lf 1035945575395639430) (lf 945866978798223434) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175177963) (lf 3375457)) (node (node (lf 15944730714125) (lf 123159530176596) (lf 15944730714125) (lf 15944730714125)) (node (lf 16174948497) (lf 103363488743436) (lf 16174948497) (lf 16174948497)) (lf 1675407238955417684) (lf 1134996725959720976)) (node (node (lf 1368103) (lf 1004410478438940684) (lf 1368103) (lf 1368103)) (node (lf 1777753) (lf 108862791794726) (lf 1777753) (lf 1777753)) (lf 2056439) (lf 117658683621440))))) (node (node (node (node (node (lf 155653) (lf 13825064995) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 1004417075508805644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1549291054346977364) (lf 129753513033766) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 1958111)) (node (node (lf 9740061028098951421956) (lf 1134992876326060056) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 138001260109995) (lf 12819333180) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 9002947964452679057476) (lf 7852597349) (lf 7852597349)) (lf 3326251)) (node (node (lf 936828446616682632) (lf 11678351406) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12175328519692063694914) (lf 1062960569982378058) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16980517101) (lf 3514795)) (node (node (lf 10478020865789331144716) (lf 131955757547606) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 63228026216531) (lf 129751768203276) (lf 63228026216531) (lf 63228026216531)) (lf 16980549875) (lf 89620666974236))) (node (node (node (lf 1204363) (lf 981897979403911246) (lf 1204363) (lf 1204363)) (node (lf 8633913991695749628042) (lf 1004410478975811604) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1794261) (lf 107763548586026) (lf 1794261) (lf 1794261)) (lf 3187075)) (node (node (lf 13624500363) (lf 16107044888) (lf 13624500363) (lf 13624500363)) (node (lf 103916399599773) (lf 14496292952) (lf 103916399599773) (lf 103916399599773)) (lf 1892455) (lf 3375425)) (node (node (lf 1220629) (lf 1008923975818674262) (lf 1220629) (lf 1220629)) (node (lf 13624713357) (lf 1099008066416705644) (lf 13624713357) (lf 13624713357)) (lf 16175194319) (lf 3375473)) (node (node (lf 1319067) (lf 8265123247394833252438) (lf 1319067) (lf 1319067)) (node (lf 48933972369429) (lf 134150351650836) (lf 48933972369429) (lf 48933972369429)) (lf 2007273) (lf 10939269160))) (node (node (node (lf 9463472261) (lf 702640708586242064) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594819598) (lf 122607492284452) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1827035) (lf 108864805060676) (lf 1827035) (lf 1827035)) (lf 3490065)) (node (node (lf 11611021453) (lf 113260167282716) (lf 11611021453) (lf 11611021453)) (node (lf 565315) (lf 882808887433527356) (lf 565315) (lf 565315)) (lf 1908841) (lf 3162443)) (node (node (lf 1677910023) (lf 1080966172667019322) (lf 1677910023) (lf 1677910023)) (node (lf 44535523139655) (lf 97865662087176) (lf 44535523139655) (lf 44535523139655)) (lf 132507192074449) (lf 3416479)) (node (node (lf 2214830105) (lf 12818907144) (lf 2214830105) (lf 2214830105)) (node (lf 117112149942421) (lf 11945787428) (lf 117112149942421) (lf 117112149942421)) (lf 16846315739) (lf 138550009159804))) (node (node (node (lf 13355786375) (lf 95667175669776) (lf 13355786375) (lf 13355786375)) (node (lf 1548437) (lf 134155384815652) (lf 1548437) (lf 1548437)) (node (lf 106994141370981130044981282) (lf 115462680232016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440927)) (node (node (lf 13892968591) (lf 1080966172666970152) (lf 13892968591) (lf 13892968591)) (node (lf 1630279) (lf 1004413780866187334) (lf 1630279) (lf 1630279)) (lf 16040943787) (lf 3359063)) (node (node (lf 6107144219) (lf 1135023662652096576) (lf 6107144219) (lf 6107144219)) (node (lf 62128917192721) (lf 8560235080896750436360) (lf 62128917192721) (lf 62128917192721)) (lf 16846332147) (lf 89619861782544)) (node (node (lf 319523) (lf 1062972116733624328) (lf 319523) (lf 319523)) (node (lf 103367511432038939215151126) (lf 1044949469739221028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1056879) (lf 963872585778118714)))) (node (node (node (node (lf 155655) (lf 14228676692) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 1004421473555382284) (lf 57727112241161) (lf 57727112241161)) (node (lf 123159866687700) (lf 7453331373773036159014) (lf 123159866687700) (lf 123159866687700)) (lf 8658067569)) (node (node (lf 9195012228) (lf 116559775957016) (lf 9195012228) (lf 9195012228)) (node (lf 9224227824150620029098) (lf 14966882372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693637) (lf 9003056050843736145988) (lf 7315693637) (lf 7315693637)) (lf 3506479)) (node (node (lf 1204243) (lf 116559775957056) (lf 1204243) (lf 1204243)) (node (lf 99740291233317385788735498) (lf 1062963868517261392) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 139104127590573) (lf 3342691)) (node (node (lf 10537361549) (lf 138553095848026) (lf 10537361549) (lf 10537361549)) (node (lf 102158438020455122562727954) (lf 882786895388770324) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16980549861) (lf 89620667170844))) (node (node (node (lf 7158066364012550996100) (lf 963886879429279828) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884109) (lf 1004417076045676564) (lf 130304812884109) (lf 130304812884109)) (node (lf 2072801) (lf 107764085456946) (lf 2072801) (lf 2072801)) (lf 3285391)) (node (node (lf 15944059559941) (lf 1008892084880736284) (lf 15944059559941) (lf 15944059559941)) (node (lf 1135011022429847708) (lf 15571083368) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 7986798631) (lf 3506497)) (node (node (lf 10182728842672787832836) (lf 11677466670) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1712325) (lf 7231754255613330292744) (lf 1712325) (lf 1712325)) (lf 16040911055) (lf 3506545)) (node (node (lf 1826977) (lf 115461539487826) (lf 1826977) (lf 1826977)) (node (lf 64327403610181) (lf 7969939277134040809492) (lf 64327403610181) (lf 64327403610181)) (lf 2105561) (lf 123156241842216))) (node (node (node (lf 13221601413) (lf 6862891436130552741904) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664227982) (lf 122608834625572) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12987084341976450662432) (lf 118760409858116) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3293461)) (node (node (lf 1140973575) (lf 123155772080156) (lf 1140973575) (lf 1140973575)) (node (lf 1614019) (lf 909834883244310596) (lf 1614019) (lf 1614019)) (lf 16175145191) (lf 3342667)) (node (node (lf 14429642899) (lf 138550948364346) (lf 14429642899) (lf 14429642899)) (node (lf 131405532717255) (lf 114358336749576) (lf 131405532717255) (lf 131405532717255)) (lf 1153054011731837160) (lf 3383707)) (node (node (lf 2214797329) (lf 882810539452432392) (lf 2214797329) (lf 2214797329)) (node (lf 14564368533) (lf 13556596772) (lf 14564368533) (lf 14564368533)) (lf 16846119099) (lf 10939269174))) (node (node (node (lf 13355901063) (lf 113259361976336) (lf 13355901063) (lf 13355901063)) (node (lf 30239992635415) (lf 1004411579695415334) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876163) (lf 134154378182736) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 44531361882121) (lf 13825065000) (lf 44531361882121) (lf 44531361882121)) (node (lf 12027736546106338197510) (lf 1004421477447696454) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9224444023324234301610) (lf 3359067)) (node (node (lf 6107389979) (lf 117661569302606) (lf 6107389979) (lf 6107389979)) (node (lf 16174948559) (lf 9003056017858387312648) (lf 16174948559) (lf 16174948559)) (lf 16846315731) (lf 13087408144)) (node (node (lf 1400995) (lf 76972189581324) (lf 1400995) (lf 1400995)) (node (lf 119311441649815) (lf 93469628776486) (lf 119311441649815) (lf 119311441649815)) (lf 909407) (lf 1135009371618508858)))) (node (node (node (node (lf 1138821) (lf 15033720928) (lf 1138821) (lf 1138821)) (node (lf 10994736874783047434250) (lf 81370236092436) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698569931) (lf 8707745999584586399782) (lf 14698569931) (lf 14698569931)) (lf 8657969217)) (node (node (lf 2885787659) (lf 524312) (lf 2885787659) (lf 2885787659)) (node (lf 1548349) (lf 13556768842) (lf 1548349) (lf 1548349)) (lf 6778560549) (lf 3277107)) (node (node (lf 10134659219) (lf 14228488276) (lf 10134659219) (lf 10134659219)) (node (lf 129207314800843) (lf 1004421478253002834) (lf 129207314800843) (lf 129207314800843)) (lf 1957999) (lf 3342697)) (node (node (lf 6936696433977169445004) (lf 8265096221399022469198) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8929206034056162730178) (lf 107762072190996) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 2023639) (lf 963859940924637212))) (node (node (node (lf 2483101701) (lf 1008923977362178134) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763674252) (lf 1062930883168428052) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 2072733) (lf 108864268189756) (lf 2072733) (lf 2072733)) (lf 3211529)) (node (node (lf 1206980094371930122) (lf 95667980976156) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 516143) (lf 16376127604) (lf 516143) (lf 516143)) (lf 15638257863) (lf 3195205)) (node (node (lf 10182981046451145187332) (lf 131953073193006) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1712269) (lf 7748299118475156291592) (lf 1712269) (lf 1712269)) (lf 1974385) (lf 3309941)) (node (node (lf 1826971) (lf 630578720997998600) (lf 1826971) (lf 1826971)) (node (lf 14564368595) (lf 846767993437601828) (lf 14564368595) (lf 14564368595)) (lf 8389615707) (lf 11544059968))) (node (node (node (lf 2617319431) (lf 8855139796094808195088) (lf 2617319431) (lf 2617319431)) (node (lf 11289920813158002606098) (lf 122609505796132) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101272225) (lf 114362497499206) (lf 15101272225) (lf 15101272225)) (lf 3490073)) (node (node (lf 9731956875) (lf 8855392004271011168284) (lf 9731956875) (lf 9731956875)) (node (lf 1613893) (lf 945863680263340100) (lf 1613893) (lf 1613893)) (lf 8255283307) (lf 3178833)) (node (node (lf 48929945346069) (lf 13825065024) (lf 48929945346069) (lf 48929945346069)) (node (lf 8191291231262545068174) (lf 134149546344456) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1153054011597586640) (lf 10939293736)) (node (node (lf 6509830161) (lf 909832137216704520) (lf 6509830161) (lf 6509830161)) (node (lf 14295802005) (lf 15570108452) (lf 14295802005) (lf 14295802005)) (lf 14020102025499227619388) (lf 116559171977270))) (node (node (node (lf 22541129293831) (lf 131951059927056) (lf 22541129293831) (lf 22541129293831)) (node (lf 11437512784544503480342) (lf 1062972118746890278) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1892547) (lf 129756868477016) (lf 1892547) (lf 1892547)) (lf 3309861)) (node (node (lf 10035389081661512712200) (lf 16107044904) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1035945575865442498) (lf 1099000917913403462) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 13429788193594314408036) (lf 3490139)) (node (node (lf 14698373275) (lf 138552290541646) (lf 14698373275) (lf 14698373275)) (node (lf 132505178595473) (lf 9395535884) (lf 132505178595473) (lf 132505178595473)) (lf 2007157) (lf 981874338628845584)) (node (node (lf 10773348921001831055364) (lf 9396019212) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9076798002144061571222) (lf 97867675353126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105583) (lf 1597504)))) (node (node (node (node (lf 1138823) (lf 16107724912) (lf 1138823) (lf 1138823)) (node (lf 6862972516324592599178) (lf 9932890132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9224371956382669815962) (lf 9002920926362240368678) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105585)) (node (node (lf 5033517067) (lf 14227767320) (lf 5033517067) (lf 5033517067)) (node (lf 68723839311901) (lf 14966980688) (lf 68723839311901) (lf 68723839311901)) (lf 16443613413) (lf 3391803)) (node (node (lf 12013756563) (lf 16107536496) (lf 12013756563) (lf 12013756563)) (node (lf 15906513099) (lf 1099000918718709842) (lf 15906513099) (lf 15906513099)) (lf 7449927727) (lf 3260781)) (node (node (lf 221199) (lf 9298167932724164952142) (lf 221199) (lf 221199)) (node (lf 8929206034056095482002) (lf 115458653700116) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2023657) (lf 1134996726765027356))) (node (node (node (lf 4630618117) (lf 1135026963804553306) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810471) (lf 122606955348004) (lf 61026049810471) (lf 61026049810471)) (node (lf 778331) (lf 118759872987196) (lf 778331) (lf 778331)) (lf 3293453)) (node (node (lf 11610988683) (lf 10469507100) (lf 11610988683) (lf 11610988683)) (node (lf 1441222253865320508) (lf 1004413779524010034) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 16577781959) (lf 3342661)) (node (node (lf 14295408773) (lf 14362001462) (lf 14295408773) (lf 14295408773)) (node (lf 15906414733) (lf 882780298319003656) (lf 15906414733) (lf 15906414733)) (lf 13577380161132323242064) (lf 3187075)) (node (node (lf 1564815) (lf 74773166325768) (lf 1564815) (lf 1564815)) (node (lf 14295916741) (lf 945847186716147748) (lf 14295916741) (lf 14295916741)) (lf 16980599027) (lf 117659288232022))) (node (node (node (lf 4765048839) (lf 954842291477217296) (lf 4765048839) (lf 4765048839)) (node (lf 1548467) (lf 122610042732580) (lf 1548467) (lf 1548467)) (node (lf 942181) (lf 114362765934666) (lf 942181) (lf 942181)) (lf 3473693)) (node (node (lf 11745222795) (lf 123156845821992) (lf 11745222795) (lf 11745222795)) (node (lf 11953940565910645915652) (lf 1062957271447494724) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040960235) (lf 3293521)) (node (node (lf 10330573015638421454868) (lf 15033172032) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1712209) (lf 9002893888271801679880) (lf 1712209) (lf 1712209)) (lf 7986896947) (lf 119857706909763)) (node (node (lf 15100813457) (lf 1004418174752014344) (lf 15100813457) (lf 15100813457)) (node (lf 1761367) (lf 945863679390810148) (lf 1761367) (lf 1761367)) (lf 16980549821) (lf 102265520652346))) (node (node (node (lf 79790579942186610048679940) (lf 837755296490422296) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 67623924949035) (lf 14966669354) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990819) (lf 134156257230956) (lf 1990819) (lf 1990819)) (lf 3162411)) (node (node (lf 114908697043081) (lf 1135023662652096552) (lf 114908697043081) (lf 114908697043081)) (node (lf 8486466157489704943750) (lf 1004418179181199434) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980484331) (lf 3408225)) (node (node (lf 33537050976269) (lf 131955623329876) (lf 33537050976269) (lf 33537050976269)) (node (lf 132506252353681) (lf 107761535320076) (lf 132506252353681) (lf 132506252353681)) (lf 1675403390463279188) (lf 89620666875928)) (node (node (lf 30239724216359) (lf 891789698409218060) (lf 30239724216359) (lf 30239724216359)) (node (lf 53332287348821) (lf 111061815083046) (lf 53332287348821) (lf 53332287348821)) (lf 2056431) (lf 119857706909760))))) (node (node (node (node (node (lf 286725) (lf 13825761358) (lf 286725) (lf 286725)) (node (lf 126455045701766) (lf 945832893937762316) (lf 126455045701766) (lf 126455045701766)) (node (lf 14564384981) (lf 134151559610406) (lf 14564384981) (lf 14564384981)) (lf 1958079)) (node (node (lf 79174032212100) (lf 327704) (lf 79174032212100) (lf 79174032212100)) (node (lf 138001260109979) (lf 12617244732) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 7969939303522319876164) (lf 7047258181) (lf 7047258181)) (lf 3359023)) (node (node (lf 936836693155233932) (lf 1409078) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12175256455500754599946) (lf 1099000918181838922) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 139104396091565) (lf 3539297)) (node (node (lf 10478020867438799912972) (lf 138552827412566) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 63227757748243) (lf 134149814779916) (lf 63227757748243) (lf 63227757748243)) (lf 2072821) (lf 94568940011548))) (node (node (node (lf 1335435) (lf 1008919577168183374) (lf 1335435) (lf 1335435)) (node (lf 103915460059277) (lf 891794096455729172) (lf 103915460059277) (lf 103915460059277)) (node (lf 2072795) (lf 114360618450986) (lf 2072795) (lf 2072795)) (lf 3219847)) (node (node (lf 7453250302387237781643) (lf 16912449560) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12684992669) (lf 14967046232) (lf 12684992669) (lf 12684992669)) (lf 7047274567) (lf 3408193)) (node (node (lf 15944596496403) (lf 1080981569856733270) (lf 15944596496403) (lf 15944596496403)) (node (lf 1941707) (lf 5460866824533992112136) (lf 1941707) (lf 1941707)) (lf 16175194287) (lf 3408241)) (node (node (lf 1319063) (lf 9298167937122211463254) (lf 1319063) (lf 1319063)) (node (lf 64327135158341) (lf 7748515297854340235284) (lf 64327135158341) (lf 64327135158341)) (lf 2007257) (lf 1335336))) (node (node (node (lf 10000343173) (lf 79169132363792) (lf 10000343173) (lf 10000343173)) (node (lf 855780147877691534) (lf 107758515421220) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1827031) (lf 111063828348996) (lf 1827031) (lf 1827031)) (lf 3522833)) (node (node (lf 11611119757) (lf 116558702215196) (lf 11611119757) (lf 11611119757)) (node (lf 581699) (lf 1004411581171810364) (lf 581699) (lf 581699)) (lf 1621357445551800420) (lf 3195211)) (node (node (lf 3691192343) (lf 116560715481146) (lf 3691192343) (lf 3691192343)) (node (lf 100949364644900102929465358) (lf 103363220307976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 141303419347177) (lf 3506557)) (node (node (lf 2214830097) (lf 9127583752) (lf 2214830097) (lf 2214830097)) (node (lf 134704470319253) (lf 12616957988) (lf 134704470319253) (lf 134704470319253)) (lf 16846315707) (lf 11678277678))) (node (node (node (lf 11208351879) (lf 9664200720) (lf 11208351879) (lf 11208351879)) (node (lf 2007229) (lf 12819152934) (lf 2007229) (lf 2007229)) (node (lf 1892581) (lf 118761215164496) (lf 1892581) (lf 1892581)) (lf 3473695)) (node (node (lf 7600842263877932630150) (lf 524328) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 56630687883271) (lf 1004417079401119814) (lf 56630687883271) (lf 56630687883271)) (lf 16846250187) (lf 3408215)) (node (node (lf 3959644179) (lf 1008923970718318656) (lf 3959644179) (lf 3959644179)) (node (lf 1513271053890756686) (lf 9002956938666584981512) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16443662547) (lf 837759150552727568)) (node (node (lf 352291) (lf 1099000913752653832) (lf 352291) (lf 352291)) (node (lf 119311441748167) (lf 1098993765584617508) (lf 119311441748167) (lf 119311441748167)) (lf 1056863) (lf 981886984287633466)))) (node (node (node (node (lf 155659) (lf 14362894422) (lf 155659) (lf 155659)) (node (lf 57727112224777) (lf 1044912086343999500) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794139) (lf 8707709970787567370278) (lf 1794139) (lf 1794139)) (lf 8658067553)) (node (node (lf 9664798854) (lf 123156845821976) (lf 9664798854) (lf 9664798854)) (node (lf 9224227824150620029082) (lf 13289119814) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693605) (lf 9003074065242245660740) (lf 7315693605) (lf 7315693605)) (lf 3522863)) (node (node (lf 3422724115) (lf 123156845822016) (lf 3422724115) (lf 3422724115)) (node (lf 14698537163) (lf 1062972121565462608) (lf 14698537163) (lf 14698537163)) (lf 15906676909) (lf 3178857)) (node (node (lf 10805813397) (lf 131956428636256) (lf 10805813397) (lf 10805813397)) (node (lf 120410953392339) (lf 945837291111481364) (lf 120410953392339) (lf 120410953392339)) (lf 7986667575) (lf 13087506460))) (node (node (node (lf 1089541) (lf 981901277938794580) (lf 1089541) (lf 1089541)) (node (lf 103365704237196) (lf 945837291984273428) (lf 103365704237196) (lf 103365704237196)) (node (lf 1843357) (lf 114361155321906) (lf 1843357) (lf 1843357)) (lf 3293443)) (node (node (lf 9887580933094851559428) (lf 1080949679992406044) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 532543) (lf 15839256684) (lf 532543) (lf 532543)) (lf 6912794663) (lf 3522881)) (node (node (lf 10182981046451145187346) (lf 116559910174766) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906513093) (lf 666607514057605128) (lf 15906513093) (lf 15906513093)) (lf 16040911023) (lf 3539313)) (node (node (lf 1269911) (lf 127556167467103) (lf 1269911) (lf 1269911)) (node (lf 48933972254741) (lf 8560235087493820203028) (lf 48933972254741) (lf 48933972254741)) (lf 1908953) (lf 138549404860456))) (node (node (node (lf 13221666949) (lf 702640711002193936) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 111057050353700) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12987084341976450596896) (lf 127556503011396) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326229)) (node (node (lf 3154255887) (lf 131951865233436) (lf 3154255887) (lf 3154255887)) (node (lf 1630403) (lf 1004413780731969604) (lf 1630403) (lf 1630403)) (lf 16175145189) (lf 3359055)) (node (node (lf 14429642887) (lf 9298086856935755857978) (lf 14429642887) (lf 14429642887)) (node (lf 113813078204559) (lf 118756383326216) (lf 113813078204559) (lf 113813078204559)) (lf 1085498367919587536) (lf 3408255)) (node (node (lf 4362346521) (lf 1004410478170505224) (lf 4362346521) (lf 4362346521)) (node (lf 134704738771141) (lf 13959299108) (lf 134704738771141) (lf 134704738771141)) (lf 9298289549712696230074) (lf 1335350))) (node (node (node (lf 13356032135) (lf 116557896908816) (lf 13356032135) (lf 13356032135)) (node (lf 65424633258023) (lf 1004413778718703654) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876131) (lf 129756465823826) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 10035172900632860393480) (lf 14227767336) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12027736550504384708614) (lf 1044943972181205062) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1941613) (lf 3391835)) (node (node (lf 12550643867) (lf 119860592590926) (lf 12550643867) (lf 12550643867)) (node (lf 14027448465) (lf 666609713080860684) (lf 14027448465) (lf 14027448465)) (lf 16846315699) (lf 927831143100301328)) (node (node (lf 1466531) (lf 122604942032908) (lf 1466531) (lf 1466531)) (node (lf 135804116164807) (lf 6936741474914936373286) (lf 135804116164807) (lf 135804116164807)) (lf 115457138689183988937637950) (lf 524323)))) (node (node (node (node (lf 1204357) (lf 15033983072) (lf 1204357) (lf 1204357)) (node (lf 10994736881380117200906) (lf 122605478903828) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16846119123) (lf 7748542329347709157414) (lf 16846119123) (lf 16846119123)) (lf 8657838145)) (node (node (lf 5033271307) (lf 123151745286168) (lf 5033271307) (lf 5033271307)) (node (lf 35738222026781) (lf 14966931530) (lf 35738222026781) (lf 35738222026781)) (lf 15906709733) (lf 3326259)) (node (node (lf 10403094675) (lf 14362706006) (lf 10403094675) (lf 10403094675)) (node (lf 8634058124478159274122) (lf 1044950569250971730) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7584211023) (lf 3178861)) (node (node (lf 270363) (lf 8855392031758801862734) (lf 270363) (lf 270363)) (node (lf 8043744303020015894674) (lf 108861583835156) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577880279) (lf 981874339434151964))) (node (node (node (lf 4630585349) (lf 1080981569252753494) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763674252) (lf 1062972117538930708) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1135030266031145116) (lf 111063291478076) (lf 1135030266031145116) (lf 1135030266031145116)) (lf 3293449)) (node (node (lf 1206980094170578948) (lf 102265050841116) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1564859) (lf 16375513183) (lf 1564859) (lf 1564859)) (lf 15638257831) (lf 3227973)) (node (node (lf 10537312403) (lf 138550143057966) (lf 10537312403) (lf 10537312403)) (node (lf 15906513037) (lf 7969660047360073564168) (lf 15906513037) (lf 15906513037)) (lf 62129722695761) (lf 3342709)) (node (node (lf 1237135) (lf 1004379691844468744) (lf 1237135) (lf 1237135)) (node (lf 119311307530437) (lf 882796790993436708) (lf 119311307530437) (lf 119311307530437)) (lf 8389615675) (lf 1409187))) (node (node (node (lf 4764803079) (lf 94567663992848) (lf 4764803079) (lf 4764803079)) (node (lf 11289920815357025861650) (lf 115455096930340) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15101206689) (lf 118760544075846) (lf 15101206689) (lf 15101206689)) (lf 3522841)) (node (node (lf 9731956871) (lf 9298239962830412316700) (lf 9731956871) (lf 9731956871)) (node (lf 1459221260487139394) (lf 1004418178778546244) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 7315742795) (lf 3211601)) (node (node (lf 48929945329673) (lf 14227767360) (lf 48929945329673) (lf 48929945329673)) (node (lf 8781650092566125297806) (lf 7748515291257270468616) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1990771) (lf 11544059971)) (node (node (lf 6510092321) (lf 909801897895477256) (lf 6510092321) (lf 6510092321)) (node (lf 16443416725) (lf 15838576676) (lf 16443416725) (lf 16443416725)) (lf 14020102025499227553852) (lf 119857706909750))) (node (node (node (lf 22541666164743) (lf 138548129792016) (lf 22541666164743) (lf 22541666164743)) (node (lf 1531963) (lf 1099000915765919782) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 134154915053656) (lf 1892515) (lf 1892515)) (lf 3326245)) (node (node (lf 79724190736521) (lf 16912449576) (lf 79724190736521) (lf 79724190736521)) (node (lf 963883583311200390) (lf 936859779543466058) (lf 963883583311200390) (lf 963883583311200390)) (lf 1639371844329750628) (lf 3539291)) (node (node (lf 8043618171440365453450) (lf 117661971955796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16175079633) (lf 882782497342259212) (lf 16175079633) (lf 16175079633)) (lf 68727329415253) (lf 1008895936393117712)) (node (node (lf 10773348921001831055364) (lf 14966423564) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9076798002144061472918) (lf 103365233573926) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105567) (lf 113260637044800)))) (node (node (node (node (lf 1204359) (lf 16912769148) (lf 1204359) (lf 1204359)) (node (lf 8633913991695816810658) (lf 14966489108) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15101288661) (lf 8560226090190170095654) (lf 15101288661) (lf 15101288661)) (lf 2105569)) (node (node (lf 11476770955) (lf 14362001432) (lf 11476770955) (lf 11476770955)) (node (lf 12685107373) (lf 14094426194) (lf 12685107373) (lf 12685107373)) (lf 15906676933) (lf 3506491)) (node (node (lf 14161240211) (lf 16912842876) (lf 14161240211) (lf 14161240211)) (node (lf 14027415693) (lf 1062968266563772504) (lf 14027415693) (lf 14027415693)) (lf 7449731119) (lf 3309933)) (node (node (lf 778267) (lf 8265105231896812109908) (lf 778267) (lf 778267)) (node (lf 1744981) (lf 118757188632596) (lf 1744981) (lf 1744981)) (lf 2023641) (lf 11544059944))) (node (node (node (lf 2483200005) (lf 1080987066810892384) (lf 2483200005) (lf 2483200005)) (node (lf 11142112669538808283150) (lf 1564708) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 778327) (lf 127555966140476) (lf 778327) (lf 778327)) (lf 3326221)) (node (node (lf 9731940485) (lf 1008892084880932892) (lf 9731940485) (lf 9731940485)) (node (lf 11806492703664705601568) (lf 1004417078058942514) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16577781927) (lf 3162439)) (node (node (lf 954848892909928580) (lf 15033172022) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1941645) (lf 936823494652755976) (lf 1941645) (lf 1941645)) (lf 13577380161132323209296) (lf 3219847)) (node (node (lf 1826959) (lf 122604673597448) (lf 1826959) (lf 1826959)) (node (lf 16443416787) (lf 1062940778772611108) (lf 16443416787) (lf 16443416787)) (lf 16980599019) (lf 119858311487578))) (node (node (node (lf 9597689991) (lf 1008885487810969616) (lf 9597689991) (lf 9597689991)) (node (lf 1466517) (lf 127550328922148) (lf 1466517) (lf 1466517)) (node (lf 876647) (lf 118760812511306) (lf 876647) (lf 876647)) (lf 3490077)) (node (node (lf 13892706443) (lf 11677319208) (lf 13892706443) (lf 13892706443)) (node (lf 11953940565910645915652) (lf 1062972120760156228) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846266603) (lf 3342673)) (node (node (lf 10330573015638421454856) (lf 16107044928) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 62128917192783) (lf 7969885227341442498568) (lf 62128917192783) (lf 62128917192783)) (lf 8255332403) (lf 734172510832263184)) (node (node (lf 123156108116112) (lf 1004421473286946824) (lf 123156108116112) (lf 123156108116112)) (node (lf 48934106587207) (lf 1044942872669356068) (lf 48934106587207) (lf 48934106587207)) (lf 16980484285) (lf 13087752250))) (node (node (node (lf 9740061023700435124228) (lf 85766202163224) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 94905178124558541550665754) (lf 1099000916034355242) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8929278100447367282850) (lf 7969840214434912895026) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244331)) (node (node (lf 114909770817673) (lf 1080987063388209192) (lf 114909770817673) (lf 114909770817673)) (node (lf 1663051) (lf 972888576562495562) (lf 1663051) (lf 1663051)) (lf 15906726061) (lf 3440993)) (node (node (lf 10477894764999764770828) (lf 138552693194836) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1080987069898670224) (lf 114358605185036) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 13724936101522781798484) (lf 10939269144)) (node (node (lf 88859811120682653817520134) (lf 1004411577950584844) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48934106603545) (lf 114360350015526) (lf 48934106603545) (lf 48934106603545)) (lf 2023663) (lf 123156241842240))))))
set_option maxRecDepth 524288 in
private def p20353 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d14377469d8e8a1a72384c74d0e1118be3a6862e8ddb1d3437646e58e9a1b92367c74d0d9d1a6e3a6869a8e471c8c39946eb8e461baa36cc7390db11b2639c86c88c771ce431d46e98e7e1ba236bc73f0dad19ae39e866a8c471cf431146e18e7a1b822f7c7530bdd1c363a785ee8e171d442f747098e9617ba232c70b08c919ae38484648cd31c3423241a38cd2068a333c6670345199633581a28cc719940d1462f8cc6068a008c62f002118ae31580108c5318a400846238c4600420fcc1e3091607e213fc2b104fd0a061588280882310f420843e5887e0f921a4c44106910c1e164830686170b24185430585920c121c6c2cb0719113621d844c889710ec2254bad83ae2eb26a0c2b71a810b8e16682e29a5f07ac6974d25856e3492699c2d31a6534160ea8d0499bb185c66e4d0f89b6343a67bc57119ed32e61628cb89aab123c6614cdb8562336a66bc2c719ad024615c80909937126c64d424985720922127c2b9049d0d6e224835a843b07b410e422183da088210fc1ed043d0c5e168831686ab11241aa435388920d4a1acc44906b10e56169839485270adc149428d856e0a32145c2b70515081e0f58206840707ac101422383da088a1cec2d307390e5e1698396840307ac10042fb859e0bea1fcc44707f10fde22383f687eb111c1fa425b83de096a112c1ed04490be616782f885eb0b3c17a42f7859e0bda1cdc2d307350fc622383f087e7111c1f9441d888a107217ec2cf05f934b61698d2c8aab07ac2aa4d538a4e154a39dc6ff0ca71cec329424b8402081c25d824a9aa3091c07080d9010d353e02082dc8d331cec34c4d4d8a4e15326a5c16f032935262be82dd0e6b1aec39a4d45821e342a17ec06f09820bf2643c0e101ba00b216ec2c505b92eb621d861708992ea630b8403025634f432d8d44974f2ea41d183b1075a2e9a5d4cbad07560e9c5d44bad975a0ecc643439985a60e626a3c2b901b202426a2c1c9052e350e0b1818099130ecc1d58c888cc31ac43304d3583ae34d22ddc16d0b760e0c2084d418b860a32228c43b08a10b8e02482e29a7f148c290847e9a7b10ec0e5844c9a170b1402081311a160b721ccc571073134ee30d85070bc134e651c8b1d07522b8269bcc53174a0ea4638439982420e6269ac43b0c2e113467082c0851f0adc14746858d461a12699c119073534c66958d2f80c6081a696c445088e0e52695c4bf09761822694c219051909560f482549a4f0b4c08c83989a4b170c1474d2385a60e6231bc6f90c6d348616784b505f1347e0f584b7040518ce0678244895b12b42ae826f08ca07fc319870c85230adc1484d1d83b20304083424d8572093268dc2491a3314bc295847e85b30b1416c4d1783ce025410b4d15890e0b72689c60d0ba918c616484db0c62343a688c03d05bd343e0f3809d042d0b7e24682de8d771be435d4d0d995e04c2326c6f90c99342e35e864f8d46193a684c47108e6173a5b7c4c116dd341e28c82b5019e090a393c7430e8a1c9a15fc611057d341621d861306ca113a681c2c5091a0b6a665c0951995328e2458ca29a03329433646498216192267fc5bd0c32182267ec2cf0892111c17e4ceb83ba33aa67dc59d0b56182267cc157076204c2348c09d0429042e39e8690820b042c0d4810499232e540ab8c4c991f3244249848f191d32465f0848b17c532165e4820917f1320e6428c8309223242642c48b091a321267bc121073918d631a86b499bb0abc66e4cf5806e0b6a679c2cf00d2039417e4cf18d4a1a1e3a6868699df055c676cb8b04122e4a32dc6fd0b7f1d1432d45bd8b7e16f423f4ceb81b20422674cbcf17fe08245a6420583d608125b7c1eb16dd339e0b2841299cb146429f4357889203941ab4ce38876075c66e844f19c31ab4381c7050e05337e1598cdd83ae0b0a66dc5bb02da09fa66cc445056e17343044cc588ca331427c41338766043c09941f7891207da66bc4af00ba0bba66ac1f500fe334e33786358e7e18d2668c5270aa1333e38d8670999b083c0fa4ccb806203b40594cc98c4a1aca663c465198b1c5c39e87089987078c01d81f8998314dc65fc4d709ed32f60f181f88c97136427b462d8d7218b4325813299770b6c27c86b70e371ce438d467d997619f2362c6c519771cf43594cb9892201041d982de996f0eac0888132996b124c0fc4cb38396068c22686630e9a1bea658c133195f19cc656c7230c9532ae1b68ca98a4a1542048c5270499023e0488013011d116622184588aab12dc03582068a9f153c2fa8554994f135c27c411788be132208ac117022a07021abc53106ad328615c824a993f1124298835a801300240018c9e8cf711241ab46338c6619ea35fc73d0d89189631286be800f001c0028ca0994b1cf433e46c18d821b1a651c5d309f11b8e31686e28e23002400084a705d9189e3138710994309e42ad82568d2b18b434a46c18c4e1b0264fc4d7061118c618486310d05327627c86cb8d8a1cf438b42478572091a318c6310d95326e1e886928cf31cf433c4693859a0b8a33fc6930e7219fa07ac0f519331c04321c72b0c85325e0a6814f0059325606780f29883154424b855296df01bc10342c1855e0b020fac1e303e92cbe6208537187d2c9e64a8b27006200d45b74b27992a2cbc01d8b26992b00cc01c803f1651) (ReplayFast.packedGroup 6 0x39460878e509d03156c7344e7f857239f62608e7b80de081273cc66d0cea19c435f863d0e360c24059836309ed39de24a80431ccd39d66f981809ce7122402183a11b87370c65e4e71894e0ba2737c53709ed39b61f3806505f539ae04e84db061539a61d8857c9ccf32f4732c6750d760b6a731c6730e4615e2730c29b1285397e15b8e5d824215c412d4c9b809e326a0f8c1f10cff395405945ef8006001410b867f04ad090628c82410d1e17ba72dc3750211375615b82b91ba939661bd81069caf025405b4e558c7619c25b0c04f16c1394e24d86929ca304c465781f69c9f129c02b82ee9c9b0f9c6934e4b87ce12d417d4b6189422d82724ccbd0afa1c8c33943d987b2391e02786929c8b12841714e438ab615f2720c49b05c538fe15c8e3d80c60802718c5190a790dc61b88e309a370dd468d4e3b856216dc3844db98c2a074c6dc486d9c7621b44b8836310e521b61b2835f10d938ee43a897306c2263a71cc1ed03d609222b5c56f0ad538de2db85d69c6b071c0c14e3383ba0df4718c62108b138be0d7841c9c5b0204669ccd303e9035e06a80d70059364e6c982c29c57058c2db827e9be307541b08df09c53163c0a582749c1719dc3344dd982c60a6c6ec4daf853636ba6ecce0b1bb1389e1af88ce9b9716d4701411f83a2372a08dc11f02360702712c015003a0232711c2b702de0702710c4031a69387e29880e506b11a7634e86a69c3b13841104d8f83ae363a70dc1d31a0e185434386a50585382e7058182993332640784d318c26075469846678cce03c270cc38f07e907fe02a81fe9c2314c47084e178b6a175a70ace0b0301022602380889b4b183c6d24e13990e0932708c0e50499198e331815e9c1f052c2c78d569c1b36b40c14e0b8cbe1a7a6d7c1630b6e36bc0c146638ca6198a704c48705b5381e6d685d49c0b012c0644e0382ca1042700c4c100de0bea6ffc2191adf03946b74dfd8c7e1af2008c0110d0537ee0238d59005935866b0844c9b1706c40844b6187b21a4a5a1c1d71b152cfe5b08b3f04162d0a0bfc12b02fd37e637786fc9bef01ec0794df58582060c6f9c65f0d5937c606880f09b87370c16e4d318a2e03446984db5867231aa315c5fd1b6909560a2814304aa1a543154dd782c60a6c6eb46678c86199a6f7c4f90e4318fc3904ded8c220a646dc456b8ad61822121c51f048537ae2658de98c4e19ba6f3c6ad0e0611426f2c03d016d378e311866d197937860b182970305377e14e82be9bbb183c2274ce58e021ca432186fb0d0e033c28c8ce50c6608340794ddb8422341a6ecc1631baf16dc1404dd589c2087a6e9c4a10d2537463088dcf8582175c6e6c7330d4d35fe6bf853c9b97114439d815e9ac7184c6b18d049b6718546d94dc9848e093429582229b8f12546e2c04305ae07d46e1c6770d79190634386409b830b046be815e9b7f173420e4dbd8a12153a6ddc3651b15362628b8d889b730b046c980f09b6f03646dac219194136ce6cb872f0a7936c618b83409b5f175c6d6c6610e9136ae10480ee9b5308441194da780c60812664c05d095e0b6c66482ec9b4b358c2274da3896e08121a3c517068d3686068851701e6083c29f4d9f891e35546cecccf09f1366e396853e9b3304ac0c046578bfe0fda2f2c15b0a83195c37b453b8a82179429d4d978392365630a82c09b2719143564d9181b232826c7c6170581363606c8d709b17185c1608ce1089d362606883469b0f03446ae4d858e5214fa39ac7350b01360e160872f8d5e1cba6c0c6230d6535fe6b984509afb19543564d7b82ca16d46bcc383082135de21083949aeb113c6b9c7030e5935c62938ca09adf14c46504d6d8a3e09125d3cba71a6d35ae5a78b49075a2d526b4c6e30d71359e2da84109acb11346b1c5d71ac31ccc37e4d5f9a0a357664c80f29ab708345ea46858d0a19a26acc05f00c2070207ac36501ea34126abc1a30e1534c6078853d1a53191c3974d1b8a4a0d6268ac4911a911196391846499f316d43954cf581a203ca673cbc909222f62671c60f0899337e1d38b94997701046a44cb58a4e0922350c6a10e0d32ce5a9848d1691325605481048ea7175424585d68ea310ec659474f858a32ea125c1eb049512b60f284ac8e9b0ae468d474b83d634c23a2c03319f11d0e1578ce28b7710f42dd473f806e3452318c09d0c6118ce15a86328e7b0ae469442bf855e0afa16fc2c505bd1ce61628cf48d23136c348472b887a339a382c03f19691be62498cbc83ef078c0fb46f58c2e337a099c041026507c60f181f085870abc1614243856a090a10bc1e7042d08560f38214861b0b2418646b183a63252227c43b089d0ba616382e885df0b1c1774275856609d20ffc1e503fd091615a8244847f0ad411f430985920c22120c2b5048107ce0f181f284af07a412b42bd855e0af215dc2af05750b6e16282da85af0b1416b438b85960e2a175c2c705d50bb616382ec87130b2c1c44413887a104a1a3c441068d199635886648d5f1ac435746a18d621a82347c6b10d1d195e35886568c8f1ac432341a38e0a068a32fc7050cbd1b4638286d08d471c1437a46458e0a191232ac7050ca919de35186768c7f1a8c31f46978d461a5a008c6f900211b7637c86dc8c7b1be431e47298e561ca2345c72b0d151cce3a287428ddf)) (q (ReplayFast.packedGroup 6 0x288631384ca88b72bb41cb43c7888e112454882fd14d106ee25384a9094a06ec53983c714d629545368a191382116c5658a1e9433012475b445b894e12a450c8ecf037629cc1e38a6b08b6118422384450066288466686730e462a747628a74953b0eac2be4a19894e12a40dd85a714e50f1e25384a914320f1c1cf83b307523b3c7598a74878f129c25481bb14e60f1c2d38ece9433129c25481bb14e6116c2308a1f14423b1c2d3804314ea3b3c1d38d48878f0f1c51049f18c0213142fb85b0837718041fd84c50bee06ec2d843c788b6118453e41bb953a129c254845b094a111c22281bb14ea0f1c75983c30ace2864535839d021a007c6858cfd02ae29b469789d283772acc1c08a9d094e12a422d84a5037606d4134826104ce288450c8123007e04444f88131195a19cc0fa820f13823abc6978a6c93e300fc1668605037e055c4e08eaf009229b456381eb00c6369c658802d13e2027c6504ab394d639cc5104a9d894e12a41cf8ab31d9e3acc54e8a75074229aa559c4a709520e8c1d88a751daa287a54ec39f094e12a42628eb314ea0e9417b833b13e129f60218d4894eb111c2248a7105fa2baa4e0c4470892274c17e89c094ab111c22482f4946f083c74549f1888e11244f84a318416083c4e04a21888e11245d64929813e0882493c0431d2d0f1e1e38eb4899309a450f43d7946233dc51043858c4a335a07ac1d501e90bde1eb832705ed0cf61df8eb285ef0cf417b83d7155a13ac51e84d909060c84524803d05b61adc38d831b1cde295219eca6305ef0f5c5568edf14fa0bdc51b833d088e112425484a71dad0cf601d8489070a279476c820f067a19d431b86bb00fe1ce40768adf06322c3a1c2c449091200ec221838503ea19d4337863d0d76189c74782db099203a456f853506322aca1c2c20b1da229d217bca1f14fa0f5c2758edf155a02a430285f70a9a08cc17b8ed515410bde0f18489070a0bdc548438589b2129c1c2831b15390e161658447088a14dc6638927070a24a253ec3d709d629f276fc03b155a122477186bd05b63b7a771cee515593b7e1eb832315192ace4368b0e87af287c5218ee700762ab424481e3152e2acc6aa84d7012e3b5476f839f07aa0f5c7714ee780762ab42448339151a0b6c35e8ee58cee330a257c345095d3b8e164866d0cea1aec16e8ad715c229ac2ac866a9dc3120c5888ecf198333041a287170d7e39fa76fc443088a19d4338863d0e3602dc27c8edd82f23b6e2e884369db3111c224805700aa3b5e57982fd14e93b561e08eb4975b12a42538a3b05fa293239fc2cb074e1cfa514c1d70c2e0b0c6708bac9433111c22484a9094e286417e8a289da7111c2228ec5876e3b12576c0170d252b2e1e88ebe94d7111c22484a9094e29ac17e8aca94e7111c2248a7305fa2bb2768c0471d6d3b3e223844914ee0bf457a4ecd809e127c3494ecb8c7e1af416d4cc38912330a316c62d05b112be02e84af05d918a631486c91cfd3b2602c86229d8f0eec75a4ec5872e34b400b846b0d253b0e1e18eb29d8312841e78e469d5f111c2248eae89d7111422480a5814a13ac18b4ebf8886111c2064ebd888e111467b42f7888e111422482f505ee11c400e83168487034c12146e98dd21ad275dc6150a2e074c1b18d85058535ce30983651a0a35cc29f463b8c7618a275cc615057936166c286aa9b9b37342ea4eb780c6023275ac447088a3ac2759c5671a593ac608c839693f328244fc8cf785a633da4f8c9ff05fa27c2757c06505ed389e2e681750521224614e829b1121373e30885b51b9d34961518d24918b389c4624649821e156c098864904ad39a62428e689d5b13442928cfa9d57355473cc09709ae39e2754c6771aa9331e6638e6e996305f46588cbc939b120c4e68de903e93a9e1198239053e0892752c09701653a8e0b8841c9cff025c732c4d70611345e26c8d1683ff12a40ff4e61894e132a686cd0d1aa937b62c685e0993b025c26b8c9d06112cb601d80351659044e08982571bda32f2716c03f04f2043c10b8681194a1a54336825708ba32f26fac4151a6537b6085866c8c5f377c31786a49b8707246fa4ccf892a010c65e4a89947e39dc5444a67892a010c16d49e1892a010c6e1469789b213e2334c2570d2e19a24ecc4ef046127560e98dec93a30a7473049b380aa0824716471188a6041a2a0c54102bd1b062538057099201fc1b182ec8573333c27b400994ce39fc15c8009151d0ae615c8a3f14ce083c3884009857226cc0048a3f091207d43378627139a1b041968a98939b129c29b84c893672abc19c86c19512002436047119c7e2712360ca3f057212247328a3f0572122465e433d841e07da004ca3f006a00ec0218a67001238fc360833d139900265338e3f147e00d401d80430572299c73f89cd136627444f08331064a276400489d48d8338fc4d945ef84f217ba004c34500121b043884ea1816e1c846534e9f8d820c22341c6830c7a395a15ccaa914ce0ae468f4e9d8ace348a74dc2b705723a6611c822f09c2089274bce6503e919f633e82da9d2718dc7494e958d72156c391857c9a8b0ecc6a24e9380ae0202748c09f04493a3e04a80b29d1b13ac05282249d1700d40fb4e8989b60c22740c4851d013a1e2448deb9bd607da742c44101a6068a741c58b0b61) (q (ReplayFast.packedGroup 6 0x16342514897989231b45e78c65074e2782441c8971215074644181d09b0b18546c28d96912f22c414b890885230a8c14841d183a2225a779c5ff0972053c7794f4d83ae073c4514707919a1c1c4a4411b8c0e181408d4f4b839e07244404f49854637224efc16513bd3cfe4ae8f3f12bd01fe5e98c01189a2d3c24a807e9e8f18541614f45989a249c5e94f438c2a14f266fccdf17393d060e7815a9e7f0d7c4aa4d7f8c2635fa0bfc1c502fd3cf601d8e869e770c3c1aa4f398c2a14e43978d949e6f069c0db8102910707440e781c9110536b62db81630baf36b42eb4f35818a065a799c25b04d53cc610c829f04613cbe2c28d188d4333343508dd69e5b0d844aa4f2b855208e2794c5091e293c9e0f6822e909b0a6414e884c909f073c0e2884e9e4b075c2284f2382420e6a790c2a91bd5249e24a892683b7076c22c4f1f884a0e741ed4137854e04dc0ca4ed78bfa17fc76b4f1d854e08e24a7c297129d3c6e08c813e916f0a6445b4f1981b60d5266ac03519a90e461c883f483a3075c0e581d110fd3c5e0ee84589e23076406081009de712e417a4e73834e39ca4a2c4671e210efe1df839a918325a4460829b128924f60a4814712793b7e7748ede917f069c7794897912e071445f4f1583da08ca789c0c502093c4623485329e1f01a417c4f0d86f20412785c4e50441362e0d28d8a9e13009409f43cb87960ed456f4f0783620a4a1f6c1ed03de1ff41f687dc9de3069c778475182ca1d42782c5fd0bea0cfc2f04f039dce0fe2780c40311153bfe2058e328f731ee43db847e9dfb12c42684efb83aa0d842284ef988e611e4299415d8256073c14e82bf0d521ab4329865f02b93bde56583f89deb069c1fa4ef3836e0422778c1b7020d3bbe18b834092531374289419b89ca24a20aec19b02b935ee2fe85f505561782386c43f1af616d4377870c9c2b344414d81631c2929de2968a768e770964147444b8256112c39d815a9ddb09942f04eeb809604fa0a7c3f507e2053c17c4ee985a60b3c1f84ee783de0b4c2b8847e922f100448b4ee592360d7c4894ee3808a0232770c1ed03d639ba76fcc9707ed3b0e1fb8ec307e13b661bd854e9daf10740d783f89b5b36b40c04dc1829237026b0cd611c6d3b3e09581848c7718ec05b4ec786ee153a1f2c14b07c93b1614e8d349d8705341cd411f828e047a0b9c17502e60e6a32ac65502bd3ad637786a68237046c1cd419783ba0de4083418782ca383470b4185830a065c0c3419b8336060273dc10f0e8933ce1d989e085fb0bf4679824681c30be407082469bdb39ec0378dec9d6701ac1034dc1839e370274bc379131d0fb60ba829280ff015403f406d80da0fb417d4e8b881a0e6c1fc4de783ae379a742c6991c5102e605c8e73836e04026f3c6171bce363a728c025019102e623484670c0e39440808a7f01b214ca05ac0b9000602d203fc03700fd18d60328d2080ff01fc31a87389cdf03641234e51834a06c40804e4d83b20652715c06505f138162ad810f04ad37b62988aca8e9f135c3a74deb8bfa17d46f6407d806a01f2089c5610225343601d8d0c8e9f12343a749cd807627326f0c03d05b532c601d8cb09bbf00fc7284d3186c634c23a5ce3f0e952c561d68b1494e707545394dbb807607d26d3c03f03e9353e2438d4e9ae700f416e4ca7891a329a6a4c2b51d0934e60ea8dba9a37073415d4a69873e29a20ffc20d03fd2cb60218b2c9a230a6c7154cfd87763932669c1c91bbd33360e58ddc998f0b14688469183ce1a42382c1e30e09330606d8d1a994306940d881069933326465087ed052e1e72650c299053a1e2a64cc7dd10060a6c3c64bad8032006c69f4b21890e1ce210ac09509b2085258ac49105b908766e4821c95db12c4259860895bf17fc2fe85731a7d0c5e271831695b310cc214839a959712e417c4ac7932225fc20188a695672d3c0768b8080fb0824669807c938b002410489c494ff112406d81c0908b07240e981cf108929de294847e94eb17f433d4a73819e0d9464c8d048e87185c3a1434981a20d8c28b8348813f027c1114a6d8c3216c2535c5171ae529a61d283b1075e2b847598ad6941b05944cb49df839606024cbc1cb03051c1e0e48de089931c1c3578cdc87b32c1c2758a7e821b0f1c26285a7021a13241ec8a0d05ee116c30285f7089213141e9832106720cb45808b210a96265c58543d98992043476183c70c0a17dc22484c507b2282417b83d306420ce4196845b15fa2c6c2a58b09132f0d1429b899687b3043425083d9078e04341ef8447143e116c1e9897689930cec086c10d0991089e0c8809f044e3812086c26113be2a3422d84871a1604345348111021e2b02534c447088a159c1ce49df93be116c2c58443088e25dc200897a93bf169c553445b873e277c759845b075e0ea42d38b1488b70e7c4ef8eb308b62b5c1d285a715b1277e22d8a8d08b60e7c0928447088a0ecc69c8a77072e34b400f8473040d116e1cf845b08d6128469689df14ca0eac52c49df878e116c1cf846b1a5a128424f833b06420cb44ef83ab14d1116e1cf82e308b529a65838a131dc22c924efc48914122bf45848cc11635116e1cf8447088a0cec22d8a6913ba0eac1d289e70b4e277a534c125164e295452c83ab074a29942d38a5c94ab083c24481bb1bd5) (ReplayFast.packedGroup 6 0xd2c447888911662442388cf19128a1c446be888c928b0fc420a8ec2924301945d8808d008a223c6be8914911f31d462f8c9d17011cd62c3807f0e6a012444788d980ca023239ac291023616bc05c85d106de1cd208dc58700fe2b2c08d888f896201fc02485ff011a007c030814114d912c6258849b09a105061e482e3085a109c2358e8a823724844a28efd0bfe2ea42168921052202e421889450bfa17d42f08d7b03a20fec77e8ef9052a01fc56580710ba217fc206873501f203fc213811b07f21f7c0a0888f12ad1cd648e88d90e6a14dc69b4923803e05dc6ac492180fe17f42fa82910bc20a8c06c86051c4a1d2c6e4488d911a248c20089209afb22fc5d2c3ad075e2e9269dc33b047122ce3a18d8511651cd663d8c4f0e6a2e8269bcba318a21cd463e4b918032008404642918bfe0a447b48ba895970194565437386e63c5a46ccc6d18921cd45cd471198ee2e7c39a8c4c8bbf2f3c4f08c488a5f2f4c639820b18010a4603f85fd0bbe14bc5c88e251ed223642888333086a387465082910e22236a66fcf471afa3d02388c883189514be06c88d90a5e0774388452f80fe14bc2988e2b0bfa17d471288d909ba18142ff85110a160ccc218840d0e96337a692ca291235337e06c8dc919423bc47818d249927057c6be82ba976312e41a68e2a9723018c1024385870a1aca5c7cc9307522ec259fcb8f167e2e425c7c3a707662e3a39ac49100820ecc39a47df8fbe337c69b4c4b989630fa46cc42d11b1339e5e78c6904162ffa625cbc704162fda46cc0c50b0e3c1403f8045011a019407e83fb09de0a5415581d106563c646738b2f1e7d02e62fe85f504d23bb203fc07f017223641be810491b301fc05c8d3b0bfa161c62588d89a7715140824c4b855234ea46cc0b918960d746c5878f11b1362e2938523040535d625d82028d0b136c34286909ab7184c6ba853c817302e4154807f0472144405c4c8b99163d1a05ccd5b03ba01fc2ff80b90209356e6ad8c4a9b0734f46bfcee51239356e1ae8d3d92161d0c48d40b988a602e477e8ba89a1b31e4487cb53041e2f5a486c10f1a192226444890d0806243a46cc8d90e862372685cc8b1b2933be199810499cf14546bf8de699171cbc7a14c83813a3a22625c07f02091cd639a82da983f07b41184be982220ea46854be793c22d225f1c49318f92f76246848717d12e36244848f092a322a102c4bb04092d9e2548b5784163a1a59ccce7092612546294b3596ae2ccc59a83a716712d5e5ab83b307522d9a5abcb5d07562d5a59fc3a917cd29fe29b8b52918b31dc1d98b9e917f314c62683b11729012e02583c11e351e3e45f8b510f1e2cea45fc8bf1ab62eca45fc20f0412300a44bc6b30d7e0c2a3efcd3707560ecc625478f841e082c5a041c38ab215fa0cdc6c50611027e5ee8b8d07562f8a03fc5fd0386027c2a28d8b0a4e29fc084819b052212c407485f50fbe161c6bd85e1085a10c419d85af04ca080c3c787b700fe236c4458d3f19de155c59d8b491ad62d54598803f1a291f7e0e184cf013d04262fe82a90b0e34ea04fc1c3096229fc07485ff09a2161c234846b08de37ac790849b0546027c2168431017602fc2138335065204240d487df0a62307c2d78edf04ca0e5444b8ba712fa25ac1af897a8fbf12c42688deb0b0e126c790894506aa37b42d7826500fe236c4458cef0e0f2cec5a48d6b13c101fe03f8533969e3004295c20917a5070e53f8ed9066a0cec53f8431085a030c0e180c51dc214cc151878f0a56027c14a852f117e02a42e88f4f08fe16142138b3f118a309c26c87de8a6717f42fa85870bc1070e06180c514fe362c2fe819b0522220c3838267117e070c2fa86070c0a17f453f80c50186066c2998d2b085a03a469e8d8b05222cfa299c5fd1b160a444418707085a174429984d30bba1f7c59fcf3f110617fc53683fb165f34d448d47df98d62d345e78c691906083c6ce470798722cbc48e41c3917e02ec06180c5085a362c53f8607059e12e46f68f611e1e2b2c0e180210e0e3d247974707897237b421880a90bfa3be40cd82911106109c77983fb0fbe2cfc79f8d35057637cc38348bf8a6210b406280c30336109c05485fd1b160a4444188be9a7b2d345e78c69167e3d547af4a7f8bbe3d9a462c5151b0622fc79f85ff03a229b41fd82bb0d5a1c0c32f8707118a185c69e48bf917e362c3038a7f0386242c15d86ad0cbe22c448d8a0d1231360e5a68bcf18d2083c6d94d7f9afe360c4ae4de7931e379c4af4d838c2a3d2c6c18f429b67239c47a8db311513da6258849709a13d9e2c38f049ecb313c4f08bd4983f12e46f68c1e9ec704fc1354109917e362c303810914fe03644a24f61917e362c0848a7f1e1d01f602a807c983f39bc2994be5969e2f4c1078c729777225420189569257260c1ff88a2922324443a1892a967f2eec59f4ba98b0e29b23efc8e71a6a23ca3c7c7df0f02205c40687f517521e3a5ddcbe5041a083c5dd4be597ca082460f4f5f891233527aec3a1075a2d9a779cacb1de6007c1cd4f5b818a3caa7acc0411eaf0ecc68a4f5580ae01545fd4d9d9b3a07ca791c5711e4507c604a81f09ea700fc5994def89b202546f780b29833307c1a28c189ea31234647488f9a6a0aec354865302be223a797c5fd0bea17846f58f2e9e9f)))) (q (q (ReplayFast.packedGroup 6 0xb6c35986bf061a29ea50ec0431481285624289f5141f00f410b8a0b8d8a0b6a4deca070d0a27f44da84731379278e5008afb009628aa186c441087a027426d830c937b39b450546df8a6e110421d83670dbe19dc51b4481888210ec18283670dae1b1a049c093137a12024edc5950b6126f624d849f13b60d742a785371379276e24f8ab0937b10f421d898f0842262a4d7c01f027d101621f843b08091b8e220843b0a6e1b8c1b34481812626bc24d8a5f093e12044de49d7887a10ec214842f131126f6507803b16460c847558b02935f0cec04946e39d521b7a049c09315151b66220843b1b750bae21e843f1301024e0498ab708d6120417586d9007a1ba44d782db0d66189435f8de7042e295c5258a4f14b610541f383b507291b6655b84810db20e9c1c486e30d720b5a36cc2eb13da0cfc36c49b98d86189436486b3060e000c16d46d9956e024c17589ed08d61204220843f08761b646f386e913720ecc65c86b50dae0d9c29b8b19163e2bc41f383b5072a10844cf46e9887e10ec1d682d70dd210124dcc46b0902110421d89b905ae1ad436b89bc8db31204220843d08761b0c31286d90d921acc1b382db0a6e000c1838a10937311ac220843b137226f61b38537163228d458f8cfd15e126e62358481088210f436a86d70d7e1ad416d8003060e2854530832915f633f457142eb8126131425182eb06d30cfc4fa42eb8902010c16d86b30d7e085c16fc3271529085e220843d1b91024e55b846b01262aac24b82170d661af435f867705d6278c4de830500860b7c4eb89db082a289c38289b885d71ad436b86b30d7e110421d8ab1060a0da407682eb13da0ca45274a15865228aa342ca0713d227f467e8a0a85d71af433b8cce842f120439c89e3137a010c6814093956e024c2358481088210fc10b805300ca285416b86b30c4a1afc37082eb060a0e245748ae3143a1a12513c3c11a65285610b806500a6024c220843f07660e9c50a86b30c4a0bac5258a2715d128565338d03142a295c01e804b13d9085e10b80890d0929861cf83ad162637d457f4a1d878237d2342ca4114ce1af433b87051439024e10b868514ce1acc35e86770c4a024c24b8a6101121c1451a4a61888210fc029806505d62bc2049c68514ce1acc31286bd0cee110421f87051466024c029806505d62bba049c481008626bc58b8a670d661afc237846d08d6110421e804707820464699802d082a024c1838b02935f0e9c6b4468594c2297a10bc0e9042e014c0328441087e10ec34283690daa18941758a4a842f03a42358441087e10ec64683ad07660e9c10b868506d21b5436b86250d6a340c00082eb1496285452b8cfd14b5085e0748481088210ec4d7821705b532360748481191935a616e8d6907112846508832916090e2621e843f0ab20e224d7c043135e298624b8a60991b110421d8369191a0b5a4d7c041007a00bc237846d087226bc5078a3301f603dc08a80bb00590b7e21e843f074e15646f582de944f010c23584811bda27f466789e11cf20e7c1d98ae31bea289a6f6cded05be1acc35f830506522b8a6f6c3b30096289a6f5cd6907110c16220843d09ae0c126f3c441087e39c26e4c097060d36ee29b83669b6710ec22089709a6f015c1754685888210ec5338217991a0da20b3c441087634da04dcca50136085c0b3862285f30a7469c41e783ce1a12037c06f05f1367626784cd08fd0be626082f89b2b340465e4d8b8b320fda6b6c527012235b41244d85892639226bec8a900f6220206ec01d01ba081c04845698ada15a43044d7b8b2e18242b683f89adb03741114d3794ce0d9c646c6d90d6d15962b285630c112f7630e8cd092a3269c14c89509763034c6b64bad853a277a5d4c51f03fa18ca5c7c5930b2211fa29ec51706c614f258ac1d300f6364c0794acb8c2607541b28450810b16541fb4083810a00040414969809a394a4a2c47108f20e6c00f82f8897b12f430449239c7200b464380630499093e0f5824e92430064010808a9223074c68548d783a60b02462ccaf025922fe5c78c8c916735f446288be911f11cc78742fb88ce11c4289413b8116017c0328358826f0bec034867a818306a40d880c11c9a04dc09d80d6911b137c28948898bfa17c42a84135899e13342de410d821a2ab2097c61f08b1001609a8005025d213e25a84d08e6b137c67d4109859e0422388c29911ad19a6309860f12d116364c8895d053a23322c2c49517b9012e0c9804a879713bc7a8437d839a213a1b9c03716290d2e2478dba852307a4334425588923ab2120c2b5048105060a382548237150c7b44109897211fa05cc3ad13c101fe05c81090172148c290811b01720a4403f85250bfe38941a581411752151421884271c823bba0a0c07f0bfa17d414885e104ba02e42d7837302820df42a74317802e007c046414180fe2e4471282910172148c2928e2b0bfe10341bd8427062e0d041668049011a325c00f814086e72e442fe85ff07920ed47a7857307962eb4011808c869701fc71285fd0bea0a442f082a31af6181c302804501f6023421389228523141405cc2911eb602e208dc58d0b0a1ee205cc5870bea046c39a807f052214b405c85d10bfa17fc2f08d7b052a29b426284d10962120423584310bea0dcc1a185150bfe2484388835d01fa) (ReplayFast.packedGroup 6 0xbd20edce0d0ba9024e6d98003812616840014167864a3cda049c1db02ce024c21d842512f5076e18981678856024c2cb41098e921abc160409381260424001843f087620cc41a85750bd206642f385890b0e160c4d38a7712ce059c2ea87490d5e0afa0b3c43f087620cc41a843d134a0a544a889251c4e086c5c78cd882131084175809386ba024c0d481090626102422c410982ce0d7418783530126109c0de8439000615942f4819f0332179c21d859519b218242e482f1059e10842ba842903b604220b3c093036e000c21d85ff0a5a14a41a883f707f20b4c2b38409102a0422049c16706ba17140b385fd0126095413183e7069a1b7475184270609076e42087830f32076c3f443058876179c0cc819f0bd2000c2ba8991114623340ed894884c70d7479d42558842059a0edc29b0373381c6cc41678126102418941098b1211fa049c003087a10ec1ae8093037217fc084856707ea069c22c8988821317fc7748529073e000c761834d02ce128434980190211059e2928003087a0c5453b849d0932098c0b38255131506e6049839f000610f421c843b06ba19ec1ac81b905e20c3418284ef062a0d3c24c854b1312076c1ae839f087a2284465898b025614dc5198d3306210d3e168841a862b10f4408430d85a21284349801908350c161938263873e2b7458f83af074228d46998b1881270d7404985c4837315942b3856303720fd2049c093061e098a12ac53715b5024e001835d04aa159c2ff8ee90a5214b4049847e84c7000c250849904c6059c566830d15b5059e18a83051606293c29b8166862b1afc35986c70dae1b645338a5e84c7000c24e8ab084ab17fc2d483f5069a1b0a049c43b08422052001c2550842110421d897104aa098c00180930bda10e40cc85e708760d741a782d30dc60e4c40a8a7707d60fbc17884f508fe0c541ab867b126606f406d860910e618744c789d7084e25742c68f3911ae13bc35284ed0d0e376a1f5ca7706a60d6418a81b71b1611fa1a7c255061e10fc21d834f04aa000c0498ab706ba1b6c20e81b10cf61494364899f1dfa0faa36dc35d04aa10fc21d834f106620d40018093156e17f427a8353096a0fac212899e8d8706bc0db8a7508390d3e12a826306ba16a41a785ff0bfa0d3471783f4869f0d7412a834f036e17121a7c35d04c616a412a83f50bf60d3c2e2c30f0cf50d3e0d8834f083916a61f983f1036e17fc1ac4255862610fc21e825513010c4609785951de909562ca826306ba09541fa81a7025d0956189842b0626098c1ae85c50b52024c22c81ab034e110421e8439087e26044b78595010a0c442d882f10bfa0952188c2d30ad20d6433d839507360bc4188802908fd171630f83128b53098c1ae81a9025d106e188847e84c71b0c21e843b04c626221f5c39f162e0e9c1d5841a84c71b0c131843b084e2642131c6c3087e10ec4c182630dd20d7404986c30dbe10ec2d482cf07d620542e243eb86ba098c36f86e90b520fac16786dd0db61b0c0498199087617f47518815119a252453b8573114609440958e148dd30d7404982630d861b7c21d82d30dc60f9c1c98353102a29da371c43f0876260a36fc44108761b0c4b846dd82ea36fa36dc6c3087a10ec4c484250d8610ec4bd46c9887e10ec21e842513491b0e210840905d51a1621e896e8b8b0d4c33d83e705e206c427a841c8b533b5c1a94597887a10844bc44f58b8a172423f44b381b60d6220dcadb1c8e28ca131c43d087e098c4c08441087e10ec210830f1331098e2048263062710f421d898884c70c4c0018093156e12cc20d841505a2110421c843b064e1084213830f084a209c4ca899d07660e9c58b8b19135a28bc20285d30b522b2457682630ae611fa259c41b082a0c4c168800301262adc220843908760c841938421084e0c3c2128adb13562b5456e8827132a26741d585d3080a288c56282630b5215cc576847e8903005478444058966165c23f43138626110421e843b062210244cd430d8a6e1202001c405156e000c1868a8a880b1014001809307920b8c19d832109ea14dc24086e3149d13d64da86df13d9101655b8485000614dc552844108760d9c36b87190dba1c4c263845f061a120436d86eb09ea174c202833b0642293c3718a00880b10141d88a2304ca2b121c4c04f078a1a4a186c537090a1b6424086e90daa1b5c31286b51bce32e416b8d030e720e9c01e89bd0652278a001cab7090a28540018add0dd22c7c1c483b3074e28d458c868507ce2bc46f38625061a1acc58282db007a2842342c119073e10fc21d83970842260a1c4c48515ba1ba458f843f08760b5c35986250dc2379c1c48af116320f9c1758421076a267a001c33f00050c36220843d1371000e5258a15156e1214220843d064e2874545830d13fa379c36186250d921acc16d8003007a0c1c500430d956e12141d38a0707660fec220843b05ca0f9c186853506ce1b5c35a82db0e7200f44de430d956e12141d38a0707660e7c0498a95061a283c4f48685023211e41cb84270a25281e5038a0f15f5287650a8a8b064e292c55b848505ae1acc31286e11bce0e244fe89f5087e283c57d83b5143927f64fe8a0f15c5292e5528a15156e12143748a8a9483283c57f4a1d87ce25da50ac3391561284617f8a10861b121450a822b143a)) (q (ReplayFast.packedGroup 6 0x24e3e38ee11c7207ac70881ed196a091c06581a9085607bc0d885fd052606dc2fa851508fa00a40108027003217341fd842d08420e6c2ff858f0c820f8c05480c9067e08c414a8093105a20e43f2875b0f2a076c41b40938f8e38e40f581ed196a091c21581ef036217f4149851501261f9c159878a812711043e381eb03da32d412380cb08560ac4049879d10861f6c0e3816306c6052c3334093856211043e38e3903da07ac12380cb0a2a32d42db8093105e20c43c987d502da18340e38e0e81271f1c0f581ed196a024c3ae87971076076e0e381da812716ec049816d0dee1e243308e348c831d943b387750ee2024c3b9458f8fa6208441187e1012620921f1c64107c61e243c5879701261e4a1f1c3e30fce0ace3e587e30fd61fb4159858f0c1a1c321f1c46f08f607b432884ef0a2608bc14a83e30fb220ec049883087c7071c21f880302c60ac40e384410b6e183438887470e821b440d1870907c60d22328cf150f7e1ec43dd80938b1e024a320c8390fca1e5414d81c70c823c543de4641906e13bc21f87fa8bff17fc77b45cd88b20cd423e846f08f611dc1998f150f71172e3c787a68aef055c6ef418783da08c411784ef0152061a295c4ef1e29145e15481ed0a2208c20bac1ed0aed05660e6807b02b100ae0ba802a899707bc0f682a31a81095600d825488eb12dc697446d87ce3802211c0db1cb50e362038084870712a4244820b09950b4e24a848717a90b46382803f11890b3e2ff85f50b610b362c984c2857b18446e682bc83cf006c2e385cb1b39057e0e581c9038e21aa015c1ef03da173414940238392071c3b4401b8036057c3fa401b8a2e008c166847505a61ea440b840b101a0b3c00d820d041e169c1038bb7177a0e9c5e0401b8f02006c011808d0a2e00ac0f382cd05a6169c59a87f50fa204941c642cf8a2e102c406801b004602342368475005614d426882cd05a60b3c5b28b5b0b4e0e9c5b642cf859e1ea43c0801b004602342368475005614d426888d508ea1e3c6758202859f114c28b415f80561cec16840778c3a3532015c81d00561ea40118475040e1fd416787d10eda33046a388090f92034c28f81fd048a1a2434386990d4a38a437a880f0e26205a015c7d100ee079c00d802301d2022c29585a70fea079c00d802301d2022c295802b059a0b4c32081d3102e1c4c2058781101e203449e815f0b1e2cd4328813f0dca108c1c1881285a3079c26440778dde079c038852b004611d410382cf0b5e20743d487810fa2351c03b87c903fa2fec3e8881d1a8e1f240fe82cf19822024168837b124a3064243870e924b0b341688c11068a304a387c1fd094e131c3878bb10c4a1a2474282ee91ab1db403d87a88993185c26446ef8eda1ea403d87808c831db40e981e70c82185c22888d50e02202432186ef0d621f2246ac0d106c2357477d462f855e059431748c180fe1542049c383012616ea1f2c1cf1e8d0e0e1c183e48993132479246418eda0d841b288090c822072425c1d51ab91d2614d8d428a2f079c3a4443f8a2e10fa0f3c1e7101e212c20087809097212c40b473b859e0b441ae835f06ca1cea45dc6150a7d212e425842b0f020ffc406484b901e079e1fd81e6906b39d446b483384122d12408c1c902ca06022eac5b50c2217520dac1b50c111fa61a28de10f331b1473f409981323b220f1c1e30076025c6f1478383c6123c26b8e0b19791d4630787508e931d2473b8bd28e930b34626473b90123c643b6452b969e008c23a87a90a56081c6004727891a1ce232cc5fb0bc119061b682cf05a219022bbc0c5045d14a614d8528895707346fb43478152060a11ac2190469079e2ca8ee883b70a6c0b185b70562183428b836301a211040c18daf03b61964279869b0d9e1c242bb8dd7068e0d2425581e68e2716542048ee88e230a6c71b46ef8a620b3c16880e506b519062928352848737c432082428dd7039464f46e996de384234ec69d19a5176e2ed85d90c111b9e193867a854b0a946a5437581b60dd408346e38396369236fc1dd025d137e26e84df0c111b6e762884a89ff143c27f847e8db323544b189a11d8a268a36bc265045d1b2620a84368d8f13742708d908d27230434988bb053a254a349c2970e210e462ca83908b0b2e342c28be109062f7a342c1dd020d1a0e6368c67075a31222f6c0d9049917a606d852506ea19ea2f3c1cb089d14e639385388b93236c431807b1115171620a8f22870f1a0c68b42cb80ae0b2c3128623070e393a2d4c23b0429165e749867482f7034422086a90d5a194c32281a302b205ec077418382c60a6c0c14563818e3c722a5c1d901863962294cdd702c61a8434f835d0cbe041c276c0a9132d1266310850906ee154221fc3631a15109e15981470cc9107630881651b85106e2278df908250fe62e3873a87d735d468f8552872707f406785190c661904079434f891e0d3a1c6c147039e337a058cdfd016102be01d8cbd1caa02ba1a8c03d1d9602d21a7c03b1d55093e0f6824e869b123c15c834a862b18742a84313837e110c0d68449020e21b2186c4470892086a182c34507be25b20cdc19b14cd0bd62ac838c85d712241078a371bd2398215fcacb19c23d1a131c59507e1024e37786e68007110404980030d0909560608d1c81271084049421b896a) (q (ReplayFast.packedGroup 6 0x13cc309843b070e1b4c32380f301e2083402a875502c10e1e04980cf0a321a2c34682451a0e13c42798613087636241a482c900ba0e1c0b08a72870f024c067813082c31a7c003829501260ad40f08031041a0e1c72b85b70c721c2c04d81608d1707543818ddc8d131c0c22742738d02052c003829506bd052e0498273019e1a040a58519000e0a54344878d122236e427780a91e2a1e1a344c007054e032a139c14b0ebe10bc3bb414b81261a0428c868902961dbc3b3868b0ef618340b1809301a61104003829500461da416086ad0d4a35243438e3b048a09cc3b2468b8a2e1d8a0a5c0cb0fe2001c34082950126033c28c8911029636e2344c689019500ae3d9802b0f7d1a2614f80068d031a0440a87f1000e0a545a14681885e1a04414868910861e6c345883b00561fac2db816310021de4049851f0882001c14a82b50c2205d43528709046e1f62345c7790f36071c00382950b6a200415f8dd1015213bc78a87c28d131a0428b87c28d0310b40f5868112421a2c3b04681800e07ac4908681053e1a24345c37719d11a2604980cf0f461ebc3d289d501523ca2340c92106ee07ac674879e8cd3125c289466781c600b2098c36503aa357a000c001001a04c2330c5c10bc113fe2488cba897b12e425e401b803613fa328c01b1c2513d600d84f4880b006c20246418036248a060c01b018104d600d81348c2f006c5c745ff803636722f7c01b15bd035e00d80d68b9b006c68c45bd803637ea2ddc01b1a7d16ce00d874c8b1f006c67f456d803616f22b0c01b192d00b600d802c88ff006c23f439d8ada105c1ce453983d62e443c7452b807e12b62ad8d8488fb0b146f0803d1b010a46087855b052111ee0e78c92836b06cc0da427d839609f213dc40304f505b6308816c88ef0a742ea446f8a3222ea225c48d0fd1107601e82d8857f0a7420e41d783ae0afa1c8c407072110fe4e28a3e882700ec37c43ed83a63d1a188c40906210f8e30b8668877f000c54d437180062b4217ec00314a50af60018b0c8567000c57b42b1803608ec0498c8685270d8c6d0427f853636b213ec60f1ac109ee0e2844a828307a40a041f1807607c213cc1c51b3109c66b782fc849f099c00340db81b619ea003c24f086a001a137cd8f19e20912127c24f000e144460f824f83d6093c5fb87b1012607f43cf424f83de07b40038d4105261ed211ec5b30b6a16dc1f642378d4a1a1c35682b5019e074c3198273034505d630888d719a61d7a0b0c27f049e0a02003c093000e05843d287b50fba05d411b81fd0f9908de0f781eb03da2fb413c8bf482eb3c9c3d280c50479058613781750126058400381eb0f8a09f411b426f82c2001c13887c504fa09ba138cf27047a031c64c423d804207ac00c8bf7178e08240458b4682c3001c04982b503de07ac0f687af0f3e1e8c0b0861102ea1d845fb8a87184630ac06781d302da08f413d86ad0d4a068c71d82710f4100a604988010ffa1464014427d85621ed2137c09303d608de5fb818783fa1ec20b0c7af05321e8a089c33f045d00a6306826e800f024c0f781ed00560a3414585b302c206940b7802910061ebc3ed883d0f3a07240fe80070826024c37886f30dee1a6434586af1c522ec466e8f47107220ac420884308120dc2003c0290f5e1f6c13b809303fa07bc0f581ed000e2fda014c1ef03da0a2c0b78277012607ac0c3823704fa07f41598029000f2ecc5f68bf51a1e136c04e8e2d0d0232945c986950cda09a40038c068053024c0fe81eb057a0ca4015827708fa07bc01481eb03da306c5dc8bf11812174c24784d9183a044c1df8c16857b0cac5fe42b383de07b4145816f056608bc3c34007800e1be2159c09303de07b4145816f030e08dc13e81fd053a1ed4159822f067e09dc0f581ed177e2fcc1948c1b1a1e3294336833b199e3052159c29d0f6a07b44ec41138ac217bc089427d8f9a0a743c442378f4a0a743c24187812608dc13e81fd030e1e7a11bc1ef03da0a2c0b7828d0b6600ac3e687b10fae1e240e48236830f07bc0f6828b02de00ac3d287ab0f0a18440e48186846f107411b8dd084fb07ac5da81ed17de09dc13e8c0f064e0ce46068c0b1a1e3404667427d83d609dc01581ef03da0a342d9828b02de2fbc5da89d90f6a1efc3c381c9083a0af46e7803b0926365468b426f8a72385a11bc4ef015208da127c2130959052e054852a81271f1c0f581ed1cde1f1c0a58093049e10fc1bf424f8f8e09bc1278ee1056609f41b0843f0ef1093e1f187c7049e3b843b0424f849e0f8c3d2424f84de03a43e3814b08de0d7c12781ef03da30bc13c8c2688df10fc40d424f8f8e09bc12781ef03d607b471c8cb5048e17f478387ea84fb052c0f581ed196a20a2127cb43029607b414a824f0fc21ecc7938231015213bc698426f81260f8c3d6426d84fa09b41378d56887f07ac0f68cb487c71f1c0f581ed196a1f1c0a58ee107c610fc159877906c220a221fc46f08ee07ac2688ce687c71f1c770809303d607b400c883f0566354467442b381261f1c0a583e305661dda1f1c0930f8e052c1b28363104d0d7e69c8b4305670d7c3b742b185321eca149c787052e1eca127c1ef03da0a2c14681b10bfa093a0edc1d3087d05b614c88d682970394298824e812710bc04940cb88fa11bc23d84770f71) (ReplayFast.packedGroup 6 0x5d44fb4187806a16bc180417586762a3473b8a4282032a9c080817513ce26fc2d28aad021a061c0dd83831d0e1c5402186770522273a0bac17504da26ec1d8838484db26fc24985751daa27742ac83a30afa1cdc33b826d052326fc19d8339136e35544f2426d937e273c021829082eb26fc1cf83fd0aea05d44e7804304da3b544ee8559052109b64df839f0aea05d44e7804307b60e04136855b052105d64df8493073e0f541de89bb13ba00fc2ac811108220e2c1ef89d313820c3455681bb02ea3a1a208c559073e1b84398857c87fb0e7c4f383d3139e27844df43d782ae0b421c3c447088a0f5a11eca591daa285a0dfca69037e2b8451c83a11daa2c720dfca69075a0e8c5128ed515ad06b601a8e86820317dc30081ad070a040474141ad8886111c081c92b07fa100c44f4101837e06b411e80a902060404221838710e6228c03d88f2870f111c3a1827392b2100444a4103815206fc2218447035a0d74076810310e621c42008848847b0e1c11e8273084e0d1420889fb0642280a213c42706760cd4569442793f60cb4502441186760ca456743878886111c224802312e109ce01b82d50b4a032e2238445157209cc2ad855901950e16221844706bf25ec4bb840111390c0e01a89b28603295455642d189223512165c4fb0aa10aae433884d10ed0a860be824e8523273c68a89e684e72a3468a8ab884db111c22289cb19ee2772040c3d31c89015601a8055041202020f7c48903dd095667b8aea84a712dc268424f808218b2122c3df19ad090e51d8a63149a29244f78a5914ba331c1ef8384847f00ec6c2423d861a2a4211bc5590ab607fe0ff8a588427111c2228abd19ee2bf2106c447088a2b0c67b8b1a83ff3af452241ef84163712065c0cb1505032606488d083c3082c5214187955a04340bac1fb146208344df416d957a2afc1a28aba82c30bdc504414b807e2d5a0a0c49114f903c62ab85590ab634b456040cb99ee2a82064c8b71179026e448887d053221fa049c4fb0a0211fa043c4fd0a16185a015c36106c62682014c5890b0611fa013c2a704a9008e4b684011135006608883a90715000e3d38093004e008c00381ef03d60064001829f054e1fb43ac87dd0f16334c35286870f9607f4127826517ea2ecc3198c071726124c28e851b0521000e00c8093004e033c01180030686001c14a81ef03da1d5c3e287b300560a8421e878701e21ed415f81650c2205d431780ab015a20d435686a70d461ccc67c8d6708ee18c41d585591842050432440198046001c13b8029003205e415640198f4e009c0148019012601ec0c3800703de07ac5fa8bb3049e099404d87b0803300840f580190192021c5a040c98f4e0784014c7a70126009c0678023000e0a5415380f100521e743c681750d5a191406480ef01523c5427785090f36146479c84c50a71032603d877c8137301c5c9825305a100a60138007054e03c43d38093019e032404d80290152060c32e864301de01ec3bf402981923c542778007013608f43d38027052a00840f580190a1220046b187ff084200a426280870f1d03260138007054e03c414a80c91e2a13bc06585b71ba1032e0648f15004e008c0658509108503260b18027000e008c0018295015208b406480cb108632ac3058dc2819302a40b18007052a18446e140278046001c14a877b0ec61da414f82a70c2205d43b3875f0d5a1a9c0e4865f0e661c4427783471e29008e28b8023000e0aac3c340238046001c1548763000e0aa426581610c8a009c0bc801901921e9c04981eb019e1ecc0b6814b030e2eca0a5c007055217440a586a50d0e024c06781eb03c208fc31982130a32367c3e18505180907860c3809282db2dd46d58b7882c31ab40a5c007052a0aec3da40f183a6071c3c640cb82c6074c04980cf000e0a5415a85190c2a365c35286870d3618cc68380cb107a10f466d826d0fb5032e0038295084234e4420409b800e0aa44014003800603c440d4003800e000c15480ca8007001c00182a7100e10bc04d876b06c21f02001c76b0136000c003829501960a7c0a587910fc220ac3fb816d02c61ab432f81610a12126478a84ed104d05860b686a50c22024c28a8e3b046e1f4a0a5c81f0ed6024c00387f1052a05d435286870f4e2ea43e740f181361dac1b188068137001c14a80930d0214640a5816104e6033c078809b1222363c13786ad0d4a1aac32286870e521ac4683846f09b2120c254820d09f2288438c40f183aa033c309843b0a321b4c367868f0c8e1c94683824501e603c4718853f00aa00c426c8483041a13e438b871f194a19e431b863d1a2e07fc0408e5702c6109a04dc68102c209cc3fb814b03aa024c28c8d8906920d7c6ad809304860c0418182c9019e0784682813114e629ac37d803100ae120c25386ed09f2331438b85b901360b2c20842438606075406786130a32341c121868d0d0e1c0c32287250bce03cc718853f0062120c750435f84e61a040b087f71b12052c04986130a320d7c346872d1a0e38c429f84830d2e1b2c735435f83aa184c344427384e61da20b0c6810296001c14a816106be1da20b0c6810296024c28c81d504e6356c0b084ef012629cc05481d50c2633346728f150f3d058604985190c261fdc3458d9b0126033c28c81d50d161a341228d0709e2))))) (q (q (q (ReplayFast.packedGroup 6 0x3a9c30e82d885eb04ec02f8f351c8218d403082e905a20f54011cb970b5e2e7c011898307be0ef45ce402380460d141908b9885d30e3472042d98a421542168c32d17360f547204091812212c412642c78c6a04ec0308085065a319c1968635058e260c5a18958858f390462a83df077a3192162cc8117122f6c63f82b7807612b212ac85b06c223b2128cf2d10cd093e43b897506c22642122c5c102ed090e15b81e700b1078e12e823880bb300463b8bd318ae2e0462f8493058e01740f1413b80920232045c49b047a012409d831906de0d6c071808a847b149477e42139c4e3c8a09dc4b30275083624b884e83ff01ac033801883d3083c6e341e1807a156c7ab41c397b231ec1078b548003000425e41c18002137a0dfc0010bb506ee0008d7a833700042b44187800215920bac0010e6905b60008aec82c300042b541338002388a08ac0010b7904460008d58821b0004695410180021d2a065c00119f50266000858e8103000408a40598002182200cc0010381003630f840913b50006224810101020b54065800102ea02a401e82f70c6a016400684ef142e293476a830d089600646818a5104861acc27581e9194a16a451e400d80b2298c006830d00b21124080800102ea0bdc31a8081019600f41938019149a297411e8a5105b20f7c04b83450d66189435f82e900b7117c1844059810212540ba803d1ccd00660008081047a0e8452e400d943e0006040805b07522784006810d0102016c1d4804100320b643598ca506520c9c275838108920404000863505aa28f41218a6313de085411d81e8801b0204020805b0752006416c86bd0cee0ca417f800d0626284c6aa8a648033016c0888081075200342248101000218d402080cb058a110c223844500b22c1c4d88af5068a006416c824f0d6625bc4b6896b12e220141f0843101321d444ba4059821a020402d83a908920404000863500820b64359862500b22c04572824508ea29ba02cc0810082016c1d482d90d7a19dc2248101000218d40998019199e293200cc08100b60ea402082d90d661b8435f862501960f7c1a28059003104ce553810d8b46000202dc00d15720cf4550405988c61184086400d80b20034040849100820ecc16e86b300b604cc541405b8c4a112408080010c6a032c223844504a233dc1068aeb064e084c257847514e10036040849100820ecc16e86b30d7e112408080010c6a111c222800d00b2016c0998161065227e20b0c0cb06ba111c2228213190605b41a28254826707bc040405b801a0204248804107660b7435c87230d7a193c359810b00b6156c168810f0266095c2bf81c51bb10436184800b05d9016e02c8081092201041d982dd0d7a19dc0408ccf03fd016604085591eb10036040849100820ecc16e86bd0cee1c1400680a909de032c1ae808105aa28f42758340801b0204248804107660b7435b871b0d7a18fc22480cb088602543258535016603a44364001837e02040208aad1c121adc38d800109d60c9c006820b0102121c0658a3d00b2298a006c001064e0bfc065808100822ab470486b70e36121c086800d164a0f6402cc5370c950036556845b021a00340b08058801b0fec006805980020c9c065808100822ab470486b50c4e121c0dd84c709fe14dc2ad820c801b000417f808100822ab470486b90e461af432786b30dc2121c08080710222156465b82f503862fa400c81c519f205242a04001952e000455681bf03c2020408681868003032c0408041155a382435e864f0d661afc31281bb037e082c1e3810d08b60d14176800b001a016c02c800103360c1c1278463038a05940408041155a382435c8723020201c421c8ab9135239a43314313964a0c9c58341bf837e290a136cdfd1971058604083a7090e353c35e86b90c9e1c8c0b041bf924e02020b0c0810766010409282d5088611141c08cb703860f6c76e40f1807a3452065c0f10196020408080710886111c20685af073e0f345568a1f0376121c02082dd0d6a189c2638161114625747a6861505861ab44c181490ca90586065810100e228a43098895023e24e2078caa70197020416a816101e20f7c1368aa1067a06fc189804101950c4e04082d515420cf40df8ed5066a27ac51c8387007a156c68a426d82c203c41ef8b0901020cf476a8ebd16222afc51681ef8ab63d620c3c18714c905860b081ef15ce0cd44ff41ef9d5e04020b0c26d02023abc55683c70152058452681ef010109b60408101089218d4573826d066a27fc1998af30626331a136c08105aa06fc1d0826c8627040422486350d7a19dc6aa8a4c83d3018c6d1416181020b540df83a114d20cf40b040f18886111c4c1874312b102065468339151a0cb430285f70aa22a34040833b065a0c4a040ca8d06420e0c196808116222c3c57c8b0b0916135c0f480f116110e0e5468443088e0f2420641e981022a341968b110ab204047578ae707be0e8c0f48aad1c820f54516811108220e2a0f4c3fb010227c2078c32d02023abc57382c71daa3af476983bd145a03c455f8b0b1c8207a455681bb08ca39a2186c3cd1d7d0c0633f8cc2815f05f405742919aaa00ec33f423788e611ac2684081810209a451285a501022ab40dd810d02962922040c0810201061e11b8f588203290c0808187139109b619e8aea82eb) (ReplayFast.packedGroup 6 0x2a4a163c4a90416052c743810180762dc2048c3330122145c24b808f1dfa134402e8593037e0bea048c08f01d23894048861f1e2e1a142d380d9067238f470e85888123023c02e8e251722145c163807f020217b470e838d093e117c1668090871b161c2cc42c7811e3bc402e80e91722145c17d81c10846127c22f82e3058e22341c682e909ce13020e0c5a10381108e27584228b3303a42c4c1f1167216220f8cb7d1792309429281f08b1339dc5ba8bc3007a378435e863f1d1d108e28b82fb1a5e108a289c46b0a25108e0478b9111b62ce402e85891896108c276c4ed1215040630c85d902011626297852504ba0994459858905ae1ae4391858f04162f647218bc48b1f2e4c6038e8117e914962928c4e895f0b6c35986251cee12bc5d9458997aa313c63d8c310283156c0a045198a3234521a8cb81187a31345cf817d06a115fe5ec856f9cee314a2b5c8af120623fc13e88e48ad315945be80391729159673b854a8aaf2f3c2aace771891152e01e8b748a83170c74c427f838a04ac13f453f978e39dc61944af979612bc5e6430196fa2e545e48039060114e66b78e7c8a6b13f473b8c45188e2fe46248449184914965fc820b1791147e13583990fbd092e6278e7717a9018e71f80631c7a0364125451d98b2300c6348c2908923182260cc7317022f4c01d8301012e0c9c62f42719cfa130413844119896104228dcbd90a33156c5e2451785b2023a28ac51516ea2f245e28b8b03c22f6228ace77188a313c5fc8b7d094e082c79e42438c3a090a0d6c20f035913760e484dc890f073c24342c785b20b1a285ce390ca10a3628585b28187171c146408b8396338a010c08b0041024e0618092823b15bc08e4391829a0e42061c0c30005142e7708002821b07ec086417b839a05ea280c1c7106906e60e281b889bb10f431744878a32322a1a8c48706a105d626e817489ff2f4c73b8c4c89fb2f2c5e68bb3179e11245e14171916605c2225cc53185a2f242958b94888f04141198e250449108e0ec8ca1020a3934712842287eb066c1fa43fd91e62d0c47343eb9d4a1c8465f43d9915223dc14e88e681830a9c0608f10851b09641464385932223344ae869d119a375c4a4437b852e2532051c0a30449030e06180c51e510b661bd80c31e2638941c284751a8e030c06282d8870b36f406140f981fe03e400c4135826a032a13ec29b04f9030e06188da86eb246c264890a836b2f1c4f08c3282e331344f08bd281ab025426d40d382e206d2061c90b06f6030c28283fc81870dec06180d31c663bfc1fd84c281a7034c30e81eb07d636342938bdd0d8e354c620844b07b1034e6a380c309da187406985e9064e32aa061c42f08660dec30e84fd052a076427c837501aa16bc06140d59aa60e12061c1d9000e2a8c2a580c303620354082819508470c5c08a437586ea3304223842289fb10bc597843309f32454780891a89bf0724161438592362414483891319ba07f426f41b5836606d40b7838489db247c14e88b089d70fec25940d392162414483891b01a6244a273c88b122e246a26fccf11761136e01d830088ef242c4838477111513660238317027d132e0fd8203021b002408644c3923e222c48588b1097b057448a44b39a4a242a24cc2c90f050a1e1048bf6816300f4058841c8383166c0e0411d850e047412d415182a2006224ac60f1ac911ee44e8957127611de0a3847a88cb07f45d841bb8376362c23f445f8092236222dc5990985034e0fe80d28897185c121426f990a2d22069c0d30a3e09ba224c4db013a0d1474f84ae888f0194771444591ce13244794443850a0ba221ccbc7187e083c5a3421f873a0f6a06ec0dd043d109e04d8884829712a40a54411978e371461943fd8c362302020c04117150fbe2478be287c3229c44a8881057e22821efc1b70aaa09321ecc2231ada12dc06e43cb884236c21e3c3ef00b10f1647185b712010ea6248849507962faa09cc4b51b1500b609c802c8747185c2d841c1838200a21c3c1c10a250e160e085ce8707186c2a64151803a054219ec1ff04010c560338206862711cc691430d80520b3a184c85310d221e4762887a814b1054052430789ce016217bc59b0b4201620a8c02502a1024627e809084e709cc4ae42e98b3e16b402c413b800e15b409d42c780fe24a20d5c5c30275024604885128277161c083c6190bc102be2038e008123185c04c405d835606f408340238046218a010c3390936286409d808f065a017c01080c50122007416c830909a10086010808e80470c1c48940219c820f2409d805f0676065c720843301d20ce41de83211b0616ac24d813b0b4a0cb401084cd0596154423f85ef143204ec03085a50c6a0ba4011825d04b2017444182f7058d01765c0805d18ee2f4c61e800f092602ba184c4711d4d0c1e1b0891a860b124c6d342f580763a92168c0bb00590b162ca814e844325541b1895e8047023c19d85af09360cb409d801d00be018c04882f505a218d403082e9032e041c1108e410356008421982c51afe162c24d830500460f1412f85ee860b187416585ff0936185c2668551048602640cd832311060ab417bcc3718760c1461a42cb8a420b2a110ce1d04423c2c238831509a10b1672082f5065a162c6508433073e2e7c132825f058a0a2c44142d98a12)) (q (ReplayFast.packedGroup 6 0x954479414197ce2cea09ec0bf05a104ce44388f3080623ba08fc01d02ee07fa08ac49b04a502060408eea8223160422e857a805b04f401640ff9bba04c437d819d0dda359a07ece0116de0fc41f984bf1d6503ee24d884e81ef11e428940f191ee239c14c88e0813f255c4bf829d118d019659f809e8093082c0f94021853a253a007c00f197900060108001008b0cec544402180020114771808f004203ec088818907aa1362022c0210002023c07d8ee30222062426c80fd05d20004771808f0042019407d811103121364134825f01ee03f416c80c5073e03fc6bf8c4918da2f3c0a08c2e8043000419d808f000203140008ee3011e03f401086df01f604440c6840b07f610b426140218002023c06284eb00023b8c0328061010a023c18b804505b2169445980211229011600080451d6e03c40008ee300ca01840244041889602444f0804081ff0ca41aa40f98c0617e42d840f18a5e3d12010c5a5043e3c7c01080ca81d334a429e40d9978e371c61940d789c60c1a06ac415072d02d66248bcf18da33cc5cd40a5892e094a031cb391166018a048cb3900c5023632b81ba801f010c0074049810a139a023c1a906b500be3748e1e804f11c423484d0804311ac77e400f807600fc5b940018002003c0f18f150a2e08e41198f2b1e3a099c132829f042200842d7808f062e00bc02480d7008e0d7407f83fb00e2065c1c283e30992009c45e85291285011e000800f04663cac78e823904ce099401085af03c600bc50c829f011e3c5418b804901ae1a141fd8233042208e414a851700e20e14023839f05c611a42238e11011a339c1fe408d9a6a3cfa023c3fb079211ea017c08f0b0a00bc023808d0122112c03189e10a9502461cf87df08a6103407c8436811b002455482c7147d011e2c285690122011c031402f862e0194046802f00c60e7c3ef8e6d07ce0c4a031c44b13c20b745ec8e951789011e02e87de8043003c000823304720a7c132826703c6047c22f802100920b3c71283171d6e19041128e8d09a60cb405280b501aa018c29b8046816b2e6c5e78c6d185e0ec42954047890613dc38e87190e46189c2c784a9098d003e0478b91062e003c02480d7008e0fec07883fb011e2e4418b804901ae1a142594047801e0004024808d00c2023c75b845f0042021419686df09ce0292007c08f01d20c5c7128b91000203642d785a508ea2ce408f800f008e097c04680d7032a01841cf813f03b204cc0c5821d022a27cc55a8a79155e28fc542803b0ba637ba007c11f167222cc0da80b518a22df45e48b95001e0a4208fcb3904ba0994459844b13c22dd45eb8bd9178a3a5466340f186ba05ba06cc0d9011e000428b811f0b4e03c40a5835d011e2e4418b804701ae0fec0b74195836a02d45be8bc9185a0adc62940f18b0a03a4135814b01e20e7c3ef851f1cbe3c8c07cc3e9083203e20b7c90b0992065c48d414b8496247403f85370aad047e06c80010b0a023c074814b008e047c2c5816f06f205ce27c84fe82df03a436f84f906a231ca0a5c3171722023c04680d700ca018427f8085032e139a08fc8b301e306d47b280b516fa2f245ca8301001f003c65840d980e20a54133825d04ca03641fd847681b322cc22589e10a3603c206acc7917462f5c0a58c04818717ec2f885b0804f25040138990814b2e0463a8c7318ae319c29789cd17a502462ab824b0b0a0d0c70f8e3d012239dc2b28bcb19922eca048cc5117922df46228525139901fe5eb8e7718a1018e5ea8c6917060d3c630405d814a0d02013c11f114d006e0618173051500060478e251722024403180010b42169c2cd85a5093a161c2c1858b04ce0984134801b004e0b342fe85cd1d320a3c1998ca0804f38945c8801b011e12e42f680271d32336419986df086d009e0ec8195036606fc069400181aa000424f82e280030354031808f01d20c5c7128b910122145c000849709a216bc2d58efd0bda009c74d822f1d3205b4142828904d613640ec8114804f09741328229116603642254001866605bc2d683fb0122023c5c88e2500c60c5c06a805d00fe3a6c59c80e9004e1364135800103e21f7c28f85c5081209b421141f1882223a447e829d115500061358b3919ce149462580b50fbe1714000832e82df0244712808f062e018c02e8e9b17220b3c2f68e9903e20764152816f022907c6048808f062e018c06a805d167203a426c88b3082202d42928b7d172a05f4455405d81d20974132822903e2036445987df0b5a0ccc02e8515000339b400083e70739035619c80d5073e023c0748b39036a02d46298bc916fa104c33a863d05ea0c9c62340b593c22dd45ec803d05ba1af435c863f0e4602d4721817d178a097c5c542e98c3e102c78b407f845e138474d850d0c3201fc1d185ed0a820ba2136c58d1452239a06ac39f011e03a4048825d04ca08a406c844b08be008406a40d993c22dd45ec8bc3171600f41368e8e80c7023c0748317012238fc75b8ed108ea34bc71e8063009211c423984bb01b236dc114825b04d6169c2c3858b05ee065c26085cf0a7e2b1c21489d10191112614e8942884730dc61f8bc716f6025c26d432f8aca12ba06ac32f01d208a403183230a3a13f41638b7901aa2fb2078c42316ea2f640788bc8884739dc5be823f18a50e3653c8a8f0892) (q (ReplayFast.packedGroup 6 0x71c0e4884681870004061422d85b235fa104c95d06ca257a0edc5af0125045e2448537022e0d320dbc31b0dd50216204808480b716d424a40578d7e189402b834500b60bb20cbc5050411061e000843e82a318ac39e414f8ab22a72089c149038a08b409585e4816f355433a863d0cda1afc01d84d7012e0c2c6cf80b7081e3b72049c5090002024c16c800309f617fa049c0930a86151c0c3833905b2076a049c5090a9213340a78093064e044a049ce2b0125053e6ea832702a1024e0a784b50125053e25a850904b6053c21f88da829f11e42a182d9000616742a48547092e066c0cb814f036e1b9a12dc543096a1524193813684ab1e643934005995e0012060c5b705361b8a003c007018106f60de8382849317cc32c4247807600d4595422f978a20cc5fa422d82ca35e2110c22110cd02060c980808457263c514895e84530004082417582ea19a2104c61b0bc20cd4444420586321baa0ffc91d10c60d9448d41f3885624520f6cc31168a083c5e241eb8886096a0f0cb751656083c5c141db8b921c1a083c881053a2252061c33f19dd021e0038a6d0186021c08341d9893e00aa0ebc95f119e262c15f899282c305840ed8058837b17d42fe85e0836b001c25181fe835f0ea4647418b83b2247a0bdc49319a905de03d817a82bf35c418a824882a300241c68a98829b211443f40a7814e0212077c5090055028e0e98d9301dd028611280a30142054204dc255013501560ab80548093122402441398a5a062a053c1af036e029a032c21f00ca083c59a412182421f7a029c3c100a5044e0de86070cf5038e5b786eb052103861ab8e7d01c5036619c802b800200aa069cc491b8e2f3a048c55b1cc607ca037cb8b13c22e52031cd6f048e01bc23380e0805700ac2d78063085e00ac24b8091045a1694129826501a60362048c51100c600ac24b85a504a602441ec853304de15fc1d6842b013d034e06980f199222d22073cbd9180e08245aa40638056018c1158497066e0cac10682530a69018e01585af00c5036659c80d317922d241818bf8814b01a40734091978e2d1c143809080c700ac2d280a504ca09745938062814b144401580a5092e0364219820d046e134427f81030272098c0a68ad881b308bc2d585a509a215fc29f84ff07b2032421f826f02da159473b83ad050a1462052c0a5005501ae5b583a716c5014e0cd8288805700ac133806a805701ac116802b1e1a01ac11684ef01b2034c0868b4916fa216c076805281b301ac114822d052a13bc6b78177021a034e132825d0afe39dc5ba8bc503c22e2a035c06b0a2200ac3c7853f085e0f62035c33f005610bc288806b0b4e0984134853f09fe0f640868e7716ea2f145c5810f075e0a82035c06b01b2144401581fb0012187c205845501a50366089802b09c207ac287861f074502466198c4301b20eb461e408d9cee0432035c02b085e144408982190121014e44388e711ea121c46f402b805608ac677802b09c208ac114821101e2057c3c7843f021a14442b282d30a1e0b6c359862500a60e7c2b282db0d721c8c2c584330a7e39dc2bf81df0192390c19e82831789014e108815f021a1e3c0f6806b1cfa080c73b84a5040210345e58053036901ae3c784ff0402040c035808c836b0f74177415f91ce23d442d8e1b11bd03c601582190a2203c4017815e81e313bc0788b6f036903c63c78e1101e20a920dac37f063a1baa086cbc9189e083c5a4401980320432015c33f0055057e43685568123032429f402b99de0b1c04882b709de08bc14a82a9054e099414f8333016a0fec01582a503ae063c6b787df0f1e1b24071c35506a6038c102402b87f600ac3ef83e704e21e3c0da856b06ca240445688eb078a057c6e8402b8db20c2415c836500561e3c29c8994848f35bc037828d111e091a163c267045d0ade11782a7012208bc14a851104ca099c15b878f19de0b1a15bc2cf01f22dbc15b82cd1ce6362c0818170859b080c6c882b681230e7c11786d704ba099c5938090856f13bc15b81df054a06c46b7833c858f22cc15c42b789de0adc2778b6f1aea0a94148831d06b10ae647e88f911f6217447482f911550ade6b782a582ee0dfc436826d979e31a41078b4c83d707ac2e540c9819209b422482770536032214bc95f13260a7446742919cfa08046ba806706b5063e42d88f506ca23ca06fc0df0ccd062e178845a8033063c0c580188513289c20b83c70511029e0538560851f124c7318cbc83af25ec4ab897d03ae21ba144c19b1a4d09b61bd896084ab01ec155425184a23d1a08ec89d11de01ec437408d83f62dbc00483f70be6023200dce271e46006a086c013135d034e101833d040235d425f810d08e6034c009801f1ec50436101833d023a0432128c72f0a75084e1098e5c848b080c08685c303f600241018201067a043400e801f0489087e45f8c89175e0e9c5d5421d87b20ff20ffc56d0bc107c600b8e5083d30bfc37541e385e210320edc28502dd0766458829b121106fe59b83b316d506ee5a68bcf18d207a462441b590b2217c36d8860836709444ae4197827211fc20283f4832b123c15c8cbc831b21bc4bd836112d5040e081835e8313126c7234137826e086a04dc09b084e226414b8892823f007c08f417790b6239c47681db11e905be27485ce8297) (ReplayFast.packedGroup 6 0x9b408e8b9b02be0584027809107760464134826518da04fc61c843511fa174c6da4161800206ea0afc11d1736326c2ef411d80022d340af80910bbe0edc4b481050239057e0008b4d18d22f3c0af81870359057e0b08c2f18d22f3c0af84890e46169c7218c6c82c302441f3800107320edc0dd415f8ce600045a68bcf02be31b451b85a318d1057e5e7867302bd024663285a718da2f3c249809117360a340488b9b179e169c636815f80020c142d7826c812300045a68bcf02be31a451b815f18d2169c6368c6500022d3433a86bb01221cfc62440918b4e057c636825f185e00041368bcf067209946358c390ba602420afc5a718ca31b464d8c49074e177a02fc3cd00bd04de63486bb18922c845a64121824209aa06fcd0902d9036e59d8b55095a2d12026c969064a0134198849b047a048c06d867b026e000c1c880de824708f41a940518b5e014208fcbd913c2314a06ec11f040d01460fe84cf0c3a149c16c800307be032c266815f09d217fc0cd859d0486037409a84f502c2024c5ee83351e3a08e41328051040e047c22b81de80a3000412681b102460ac41968050854717245a34275800202c20fec5270c3a0a0a08bc20f022d06ae15181aa83cb07f431985eb04e900f601e803700862ca2030c3b3189d012626b82c9090a12a40f2866b0cda012202fc05f00c200620dbc1b706fd088e13185671d85037606e822285670f540c44241806a3d4a0f8c3cd03e23baa116c92717ad085e16c80030b75003e00782408347003c0d1419f801e1992058c11d016106661168022801f003c1df409787720ada007c335001e108400782d10331003e21e843b1312275c1598425087625ec0cc8333063610ec007812b1145003e04b800f13ea28ac51a848d141d025e13480968333003c73b82fc801f0664220843d001e0dac210896e801f275c21d8097057a067c51189f5119a05f456285dd132211044b8819906362b34199836d042e2b744c786cd09e6291c33b800e85a3110421e836b12dd0af6196819993ea06641b842b3887a10ec46684211195066619083390566066415e419f95162d8404bc3bf012e0cd44fa4097812e0efa0ccc19905f9025e55b82d3012e067c24582d106362a520cfc32d15150666220819e812f025c1698ab703320cb416b831b15990b5e2208a47033f39fc75486cc8333122c1d6831b1481025e04b82d306362adc2458441193a2a5204bcab705a60cb418d84530ba62a2c1d980971cee293a04bc441033e066421d80971cfe1b3431f8de5030216fc3538cd312b90b4e558833905a60ccc1b842d385be2adc2488a0f06d10b4610b86c51ae5001e1538006846b0a7c11a4081946e00d42cb4009801202020bac00902e907ae00481ea82c300240b040a18012028200cc0090031014e0048052823f002408f42cd80120e1a06bc00901ad04d60048134838300240e0419b8012066a0b6c00902d90266004809880b3002402c41cb8396333432d8182858f0f3c6e9414597162e5c5d082eb1661032e00480ca8287101c2ca8e188163050c5a980b10289050e19c8140816302c45a68b53059a25f4163814312f50b36058854f12d20502163c36505a221ba0a2c0b1020a13bc5a68915047208cc14a8211028625ec166897f12ae363c352869b054e0a7c4638dd7128d050e0588b4d113a13bc405842d084210bc4bf8979118e16d41638b2b020a21bc07580ab02860c845a5834f1675050e5958165038a271c4e18b4919660d0417f872b0dee19940a1814508f90b1e21788c7084225e4216897f01520afc4ab40b1858e02c4199817916a60b4c1968335063610dc5a48b2b1696103c20e809709ae225a169c0b1058e25fc1ae837906d621bc4b581c719ea190c3558cd312ad0b1e163833516550b1e1998b530ba20cb418d8b49058e2d2a168c0c512290b364bd886f031a0d944be85050c3632a2058c333118e10bc5a988c706ba25ec1968335063610d45a48cb316562d2c4bf82d7012e1acc05886bf03aa39fc6c38ddc858f00f43a742b986423182002c17d000a104a145c0010f1d045e08b8de90695096e246867d0d2108fe215897c80c70864031415184320a2c0d88150830f31a42538c54829b123c2448c7881f30b2404b8628808b096c1be814c801303e455a85a5008a286c51f803f00122d9c55440f9947e011450d803f1512002407c8aa90952061c54f8e5f1502156c19c82b8830f002451f80f91552082c0228a1b007e07dc33987230926053a07cc0f90b5e2a8a07cca3f008a286c24983b1030e0c14339828d0e462a7c72f8e431501011651f8009047e2aa4254804513e600ec12f8a8115122d8455a80f90ab60f4476682b9955e12641908a92847f097c540804513e62a242d28ab50ab608fc1cf8188825b043c09642b787ce3a72152c61509bd06f628281bc85432e140768c6a8533234c14c88b8853735f442842918b2a139a101c2910406126c14d420384060a6e5d0829b1715080e101825319d9080e19c8ced096e18741968cd104050a6e107829180022cc2088c5d302210a363398723029d076628181d881ff0d9407f409189260242035cf5d00d50a262428578826f12d409b428785fe33e2142c0c5018608e2060cccd01821a8437e84ef042216fc1a382328507154c199854c84e31084478425b838a)))) (q (q (ReplayFast.packedGroup 6 0x334c06086ad10ea1914068850119ea054c26e4073808a030443a81cf0c22174414b82c10d5a191446786a30e0633344c7808101e601cc0aa80ad0cbe20641a18421131633e46e78811024e03e2040c0d1019e25cc49a836b08420d5c143898a808b073c30885d1052e0b04356865f0e06233c1ae804503ae3b3c4be8081131e022c4cb83fb080206140c1819d130a04940ab894b0b16050c1c783db01461b7443a800102cd020602285d1083e075a022c8cf008a02a44c58165010208fa054c421008b02a40e786110ba20a5c16086a70e661ab438188cf131e3884045897d08022614022898b028603ac1ae80011e6e21b2075c0eb02ab174414b81d70842263c710842512f903ae1a181cf0c22174414b82c10d5a1a8c46780eb131e0d9c21086d513161afc67c8e7f1b9d03ae1ae81cf0c22174414b82c10d4e1ccc3568703119e3884045897d07f610044c28595008a262c1878e19071e1b0a022c7030116197c0e782af02ca2eb4022815501d6068a012c225004a1204799406180c23d920d8c2d9000601a42ff41ad804633420d2c0230aa106662298004832f384403b419180463b1a0c5c0230a9d06060e381d3117905d625882ce802b009400a850a826b0cb40024129800e0004789403d804600f2061c0c316ba2ccc1d88b5881872e940df40c1800e001205acba70b5e087a003c00706f20d7405a8375086213e205ac335000e008c7954007816a0a1414a80c306ba2d0c05a829f128625840038379016a0744061835d018222f2061c37912ba0de44798135000e0de40e8812900020d7412880c3121d04a61b7812909de04d41f286a50d0e0de44b8837902ea24cc232893e82eb02d4062800706f208d46d48384826b0b6474b40b5923e242c00388b106f20d7466986ad0e06333448d400786de001c1bc80b48263263c201822a800f0004003412986f2228a091c595044503de2158e528023043c0084095891e32f2008c09500220852021c043197903be0118239012502ce0118f1c8017002c05940e983a6072442a40e1804604c206cc8b30081023e16c80030269019e6ff807680cb03a402440458b6a18440e78165053a042415f8dcf02520602015c2330047008c21680450186000c06c82fb03820114011861f01b205d4015859f059a127c0068067018603dc217808f04ea236c276806504ca10e2015c0450666001419c802a81b3011406c40678856008a022c0230a1210842178505018613bc27680451216247c6e7891880cb019446d402380460ccc0024023864e038403380c3004503861ae80ef00ce038408dc28b11b503be1ae80c3092e076c43685af02460c8c015406783b20d7406180ef0a120c8c436818f01c2048c145402b86ba00ac033811b031e21b4145832701c1046e1ae833f0451019e077842d05f600ac46d828b1a5e10bc077842d09da04345f2843904ce09945d281f28057046c0ed8027005619a42ec80ca80930d8c67a402f805e0804033804882470834091418786b20c7c1ad412982521d4c1f5416182ca02020afca7f16a102262c8857280bf017c04441318462024a08ec0930a0e08e42d2819681270b6400185af012604c408e861b1956008c00285450269047608e82d909da04fe00082a2826f0b64001859d048504c62d7811d05b2000c310837708b20b2c000842d034a17245a3818b07f217fa08ec5af086a0b6404980010b4a17245a98b4716aa174c48f40f781ee35da089c5b5012104266698eb519f104061b2827b034204c207fc1a104f5018663d80611741034e1188191046502d60cc8d3c8087010c120409783aa03fa048c3ff02250206669829d1be609e203bc37f10da0012036c265047101a627284e9019500f60288076806300f45968b3d00622dda02ac06900aa2e2a034c03f0201015601c8b74809f184408485d4809339f46ba8358800b01a45e7806d18d2013c5cd804918ce01545ff8005169a09b40ab808116de3152002c00518da155c2508c2f05c60e7c0008bcf00da31a40278b9b0092319c5a6826d0aed0156048804f173601b4634803f041607dc33a86370092319c04b80551699025e0028c6d1c8a155a048c00518da0f4c2ab406d800a16946364069800a09846364005800a013c2ba80b4800b01a4617825d187201b40278b9b179e012463383b102ae0cec0028b7e80d32f3c0278b9b021e01a465686730e0901a60278b9b0092319c3a2806c809f01a402780970122034a04bc00104d90246024806904d21a0a034c06900db00045a64069809e31a45e78b6118da0ce46358265035a30e4230806d0ba60a22027c04918ce01a46328091073e0e840274091979e09a4636849300d231942ac8001169a15f4036cbcf092600d439b8677197901a613480690092024c19c849700921a0c6248bcf0002094c6748dc680d309a46368bcf0092319c63580691892010c0008b4d06e61af433b81f880d30f040c4404f8312312200cc3b519fa11cc0368e4b00d20062024c5af023a0e7c0488c69009e2e6c0af83e7073230bc5e7809718da0ecc2ad8c4908da0ce41908bff18d6012462e409780022d346348bcf012228dc33a8097002e0b1c09b404f979e04fc0278554827f024408c811d073e04fc0af83e708523ac20afc001169a31a45e78a370cde189c244826d1cc2315208ec15f0002) (ReplayFast.packedGroup 6 0xc6c0058e771692005c5be8b49000a045c2d78c4e802f00d4005848b0652311c26b8cbd0ce21c6c65182651865004e05b834f0331002e005800116a5002e009826918fa007c5c28bd7006a005c0388d0d18f228dc0dd86750c7a007463183190542002c0bd401d97ae005c63c8a370cea18f40388d0d0376007c5c2801d05e9007e00b80711a1a0cec0dd401780fe0acc009c01718f22f5c00985a518fa31446798ba2802f004c6288bd70002243c4934013802e00045eb80131a1a31e45d18b53006607dc33a863701060cec00ec32d0541005e0008bd7002634340a68c7917462d4c019815718ea07dc196866d0cea19cc33780050c4a18dc39186270d82316c2d38c7d0026053463c8ba300022d4c019814f18de11b45b38c0480272e8c0008b530026055c2d78c748027000c2d283ef093600045a9832d04a60cec60282a100f9000e30e80030506000c00b80130a4614840bf83fb003a052c222401d800617f429380bf0515000e00b80030a42133401480130a8a00140a584cf0a4e17f402580010b5e02fc09e853301de039c773826501b2080c1d883bd0305000e0098017000616bc26682c5003a024c0098017000616bc26682c5003e007404785a5026e13141568265086602d448a401d807a007200fc32d014100760258137005602cc03481d88007000c30e819b0286012c00980230b3a06c406b834106ba00ac69e4003899e0e2430e819b028600740258001099a008c2ce85a50b5e032c0d880d702a60154001839519ee0e7c02940038096000c1708ec2803b012c00084cf099a005c30e80231a42086c00f8595013201640b38153003a066c1cd816f073e3974020838907860154029c23302aa036a020c61d0b4a014c020401d843613342d782c4802f18740e340138c42071c00985af0321004e1bb8421000210ac00b8005085e10b404081910026086c00e80851102030444d8895114e22841f0810901da0d145af4085884210bc216808501f225844ac88bd12b601ec089408588420004217842d0046169404280a711a223245b48b6b0c22174c6e0408582ba06fc0458987131a178c0484017885e10b42158421002e02064738887115223bc47b816111e1005e1bb8621002e069200ec09f12ee22744ab88c7020a25ac0a48d1b055e05da00bc3fb0322004c266842108561484058801d1ca6062400b8203072e0ec41d2802918e100761bb842b085e012c01183cb09021694459401386ee188422c81a7084210ac0258023010a0c4469089450026007407b83ca80a30334079404b80020cd404085af00960144040404b8096347c040408997ae2f1c2e98bd8809702042d2804b011210ac19d82650151022600280810112052c2d580a2811302042d2804b0676097413288b302e201bc073826f045e0f5c0a0404b81021694267859d01ba059c0ac821704b20224025826a81bb1874165808101c206b474840bf8c3a132a050c61d0349021e48e891306c602fa013c2a9004b10b404380270b0e06f401284350c32008c03b84310276103409481e3027200bc0d18244810f009c21a85870c32119c21680230cc206ac09481b501ba34ec08d40278b5e00960118087023a10c421a85870c3219840d580a1085a126c2338027046e04a406e8197004a08c40b940a18002161c12481ab0c321984043811d004e08dc21884350276094c25a8ec3085a065c081812901422d3c1188154810f161c04341d9825202820ebcdf711e902c600080b08393008c11c407383a601ca0e3c023195507161b2884b1595070610480f8833f0ad4067819e827b14842938217027a096412e80ef1d2203820dfc8a711ee01ec07541b79166371c0db41bb845a31420dbcb4917f203c41814007800e0882054c0070151022e003808a832f001c0cb40e9800e03a2052c0070149017e003805e80cf001c03341b3800e07c209fc007027d01de00380768347001c0db418f800e089a058c0070161063600381fe8317001c0d940a7800e0a6a001c003014d026e003809a830b001c0c7402d800600b20c1c0070319052e003814a8303001c155417f80060c320b3c003048500a6001802882b3000c0f34155800e17220a9c00309e9050e00185fe827b000c2f7409980060262098c00706fd04a600381de824b001c42b4105800e21ba07cc00710cd03ae0038876818b001c42d40c1800e212205fc00710c502ee00388648007000c003c2d9008a000400380bb017e10bc0608961114e234415286ad0cbe10ac210897f131a059464a817e8183031409480c11161031605d81dd000e0fec09740c18252030444584bd1215030621580ba817f10b405dc2d9018202ec0948d7e8177001c0008105017603143db40bb8176031448540bb81d628a405d80bf018a0fec27384f905220e4476f82f3027903ae062891a815b135c35986b70d7e1c6c1858ca7081e3b6a054c8b30161022e04588768147008c654408b8116001430e802305b2028c655824e8147074c47b82c30d52194c453842f085623444bf812b02b2051c4a0408b86ba23dc1b6897501a22c544534081866a062a039c1d5030210bc4ae4045808a264c21688a500e604c44be4045914a01cc4be8131114a10844c5842f008a257a039c425131610c44c988a512be10cc022c04500e625ca022c8cf038a05943088045053a)) (q (ReplayFast.packedGroup 6 0x27840868004802f355433a864d0cda042c01d8e05025a058c1408dd709aa367a00ac2bb1d720172002c017085e005c4438015005e001c454842b039e23bc0028270802f005400b88f300aa03141b2821c802f00dc2228433026500562168055000e0094013829511ba34e4092401396a216945aa401181760044499842d126e001c0e98013116a10844988005085624ba009c905018e02ca008c045000e01fc05d400d80420a62002ccd30d5a1a8c32f829d0b6a013c40883ab1c05000e008800d0b4a16bc0258069065a001409780030642011a008c00d008204d2006c49b001a16ac013833b003a012c0b681c9053e037c2d7841704c610942108102801b01142d78001098a012c003800d07ca1aac3948011018a3aec476804d0026237c559846e8027081470f4011800200f42d78532801b000401e85af0a66221a004c009001a114c03e400d8046002400b834300fa017c005833506360cb40098bcd16762f2412a8b748013326c2d1805f001a00240118017066a0c6c005834300262ce40188bcd17922dd45058e7e801b114c02f8008800f001c0088bbb0035001e008800704e6006c07c81d5003200ac00388e7002a062c22787010c8607540068cf512a9005607c88e7001a03e4003806d0036075400c802b089e1c0432180f3019e1bec37683430866109400883fb0102256c022892d012e014c298800507020bcc07e832d002a162c01683da8023004400cc02712150046008804501f200a400d802b000e00640e8844d0e02190c37d86ed11ce339401c803305ca0144029c8bd125a020c4aa405181a212ac44a4033800e00640e8801b0056239c014844d01f2339437d86cf069200cc0038955125a014c70f403391ce006c003801903a203e4015844d0df61b3c1a4802919ca00cc02880af12aa3844496405191ce006c003801903a203e4015844d0df61b3c1a48039005233943768955117a24b46e5838101fa384201cc081003500ce07c8029003600ac003801903a21134380864311ce00e446189650066226201cc039002300444ad4039803222f400d802b000e00640e8844d0df61bb467c82c901f200a438086430dfe194c473805100b222743fc807b095603d40d0815b02fa00e402d4051803600ac003801903a2113407c80290e02190c4738895006701ec08080ff00e100a6003806c8033001c03681790022006c01588e701f201143f787f300e602044ad8acb0b6a1c046728643125a01440028019005200cc20d806705fe038a014c0f900520112019c19d02d605a40e280790c7500a600680f48023006c00388e7005203e4485842903aa00ac036804508a2339449686fd0b7e1bec34d80810fe61fbc03a8079117a004402b8942802309f43a486a11a2200440e54029805210a445e402981f2006c014842512ad00a602281011129006e4ae8007800e239c07c800d80f62252003c007085e22f2003c045121610ac4ab800702f210b4017860d0052000444a84210116256c4ac85b502ca10240068575024606e403180c8801b102416a80c3001a01ac0198a26800f10ac022890b003613bc4ab808f12ae24b407c807300520b5402288e700ca001c1c9893880cb10241b58001000a057c2d28d6a803710b4017860d01f201cc032895506d6108444a842b12b6255c2da8165012209fc09589591286175c18882950702006c49c8dcb0432051c37b819f125900a600080450126021c0d48099000a008c0af804b00520d64003409988ae021a049c0011691021e0008087025e0cb45a4408f912a2564045c42d005e1084217895b022622f2043c42d005e1084215842f12b6255c45e85b5081222540488958810b14c40728186807313c42798d050dfa1ccc2df86fb0dda1b3c4ef8a0d0b6a372c67c8039024e02ac689814f0ab21cc435f86e10cd6188c732838b05ce0d22028c07500a1020e0f48cf880931694054402f914e03ac022896107da1ab432281cd037e01244ba88f70d4a1a1c35486991282051c0f289370a620394041802f0499020e040836b132102064b080eb008a01fe1b2874280fb008c03e800b000a011429b824a80fb008c0058005008a0cec29b8b8317aa0d3c15c407796aa2cc465c8b488007000c04340718006075a036c0030381001e0018006808b000c0224069800605d2033c003032d017600180e880b3000c4be40578006019a02ac00311e9014e00181a28097000c07d40418006063201ec003022900de00181848067000c11b402b80060f8a014c0030961007e0018692803b000c2684019800604c200bc00300ed00260028c9b0046168c00c801f003a005c5e48b3b006e2f0c069800b1a061acc35f83cd06522f3405e825b013a320c11d8057015a0d0c5e58455014a002200fc019032606ca00ec019031e008c0058c9b0b460ca400b8b3b179202245e680370e9d006601180051936168c0d7801316ea2cec5ec8bc901da1ce435986bd0682189431f83cd199604145e183a717a2046400c80d500ba2f2c1ee83431a6d005e2b7805f002d004e009800b003a09a42b78b55193631ec08b8134803b091c005848f16562e1c2d181e103ea19d435d8ec10e722df2009c0130642005a009c01d000a005c64d83cd0016007c29b8b830026318200fc00300da247200ec32d002f39dc5a483cd0016005c5be8013188e) (q (ReplayFast.packedGroup 4 0x445989e100de30b45be80f1121900260008b270016001c04a86750d760064030820f00ed001e46d800704d2002400a8239018e001419d84ff001a003c68f801302a200040128e770a7e026c5a4400f800209bc05c80e6801b00040464007800a004c000801504d616940f6828b03f634341188211000e003413b8f31002239f40a2803f021e0254336810b04ae118c2ae855f032a1854007400d800e00540008005002609ac2d28439051608c41088239018e005c0c0801f03a60fb430a8e1b0d5a1aac00886450e520a4c0068b6f0109005e00980150b0e09aa00ac265000a001c1538267052a004c00083ef002a1a9434d80170676010c33a864d0d7601dc1078061003716bc0b888b313c201bc08f8e7b1859005e0058013000208cc1088019003622cc4f0806f023e03c4616801716f9006e00283ef00022c9c65e86750d7601dc10785af00c1004e009801980060cb403e401384ba0004011825f04c206bc02186730e460074459801b0032008c00584c502aa04fc088801280330064130825f003a008c7988e5d07b6006c12f801d0002012200ec5af0037000404680048033008c000826104be06bc00d88b30032347c4f0826f036d00664598018803716bc12f826104ba00641cf87df0242084c2b8800503d635d414540198002) (ReplayFast.packedGroup 3 0x40038155000609a4002800f001a000400381570046000c2c3802f04ce158c0838008800b169c001c027000a00bc011826500050016013802f0046000c12e80190022001400681ef0015000e00180888023000c5e4400f80062f4a006c0031715002e0018bc48013000c5e3400780062cea002cbd90007008c00980010016001413480070012000c1328e77185a2d246298c33006a156c2e9828e801309a4009800103da070c2ad8265087200342e9833b048e0a3a002c00b091e004c00080050006169402186750c9a1aec00d8076800b0014000808d0676000400380090b4a006404640098016002400185af0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20353 : (runProg 6 (evenMask 217) (s20353,get4 s20353 0) p20353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h82 h88 h90 h92 h100 h102 h110 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u92 (R u90 Z1424 90) 92) 124)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1436 90) 92) 124)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4542 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z6071,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2249,(R (R Z7315 u24 24) u88 88),Z2249,Z2249⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z165 u36 36),(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1471,(R (R Z6350 u24 24) u88 88),Z1471,Z1471⟩,⟨Z2541,Z7726,Z2541,Z2541⟩,Z3522⟩,⟨⟨(R Z400 u88 88),(R Z5309 u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1885,Z6612,Z1885,Z1885⟩,(R u102 Z2791 102),Z3761⟩,⟨⟨(R Z694 u46 46),(R (R Z5774 u36 36) u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z2083,(R (R Z6954 u24 24) u88 88),Z2083,Z2083⟩,(R (R Z2991 u26 26) u60 60),(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4622,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1072,Z6120,Z1072,Z1072⟩,⟨(R u110 (R u102 Z2376 102) 110),(R (R Z7398 u24 24) u88 88),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1532 90),(R (R Z6380 u24 24) u88 88),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u113 Z2575 113),Z3596⟩,⟨⟨(R u65 Z452 65),(R Z5397 u22 22),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z6684,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,(R u127 Z2834 127),Z3817⟩,⟨⟨(R u15 Z735 15),Z5847,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2138,(R (R Z7092 u24 24) u88 88),Z2138,Z2138⟩,(R u124 (R u92 Z3110 92) 124),(R (R Z4202 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1151 u24 24),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7520 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3392⟩,⟨⟨Z287,(R Z5145 u96 96),Z287,Z287⟩,⟨(R Z1630 u24 24),Z6428,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u113 Z2636 113),Z3644⟩,⟨⟨Z512,(R (R (R Z5616 u36 36) u91 91) u100 100),Z512,Z512⟩,⟨(R u102 Z1973 102),(R (R Z6765 u24 24) u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R Z2885 u24 24),Z3873⟩,⟨⟨(R u79 Z757 79),Z5968,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u110 Z2169 110),(R Z7187 u82 82),(R u110 Z2169 110),(R u110 Z2169 110)⟩,(R u127 Z3153 127),(R Z4298 u22 22)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4783 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z6227 u82 82),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u49 Z2515 49),(R (R Z7543 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3458⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u102 Z1756 102),Z6568,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u113 Z2733 113),Z3697⟩,⟨⟨Z618,(R (R (R Z5716 u36 36) u96 96) u100 100),Z618,Z618⟩,⟨Z2039,Z6866,Z2039,Z2039⟩,(R u49 Z2932 49),(R Z3982 u84 84)⟩,⟨⟨Z811,Z6022,Z811,Z811⟩,⟨Z2204,(R Z7255 u82 82),Z2204,Z2204⟩,Z3225,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4560 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,Z6080,Z973,Z973⟩,⟨(R u124 Z2274 124),Z7324,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4941 u22 22) u76 76) u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1493,(R (R Z6362 u24 24) u88 88),Z1493,Z1493⟩,⟨(R u49 Z2545 49),Z7756,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3539⟩,⟨⟨(R Z404 u88 88),(R (R (R Z5353 u22 22) u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1894 u38 38),Z6632,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u102 Z2795 102),Z3765⟩,⟨⟨Z702,(R (R Z5779 u36 36) u100 100),Z702,Z702⟩,⟨Z2104,Z6987,Z2104,Z2104⟩,(R u124 (R u90 Z3006 90) 124),(R Z4138 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4638,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1111,Z6136,Z1111,Z1111⟩,⟨(R u110 (R u102 Z2383 102) 110),(R (R Z7408 u24 24) u88 88),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,Z3321⟩,⟨⟨Z247,(R (R (R Z5063 u36 36) u84 84) u100 100),Z247,Z247⟩,⟨(R u90 Z1544 90),(R (R Z6390 u24 24) u88 88),(R u90 Z1544 90),(R u90 Z1544 90)⟩,(R u49 Z2598 49),Z3616⟩,⟨⟨Z470,(R Z5409 u22 22),Z470,Z470⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z6714 u82 82),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,(R u127 Z2846 127),Z3829⟩,⟨⟨(R u79 Z744 79),(R (R Z5898 u24 24) u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2145,Z7132,Z2145,Z2145⟩,(R u124 Z3114 124),(R (R (R Z4216 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1177 u88 88),(R Z6196 u82 82),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7524 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3412⟩,⟨⟨Z294,(R (R Z5151 u36 36) u100 100),Z294,Z294⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6511,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2670 u36 36),Z3665⟩,⟨⟨(R u15 Z519 15),(R (R Z5668 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2002,(R (R Z6796 u24 24) u88 88),Z2002,Z2002⟩,Z2897,Z3879⟩,⟨⟨(R u15 Z761 15),(R (R Z5976 u24 24) u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u110 Z2173 110),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u110 Z2173 110),(R u110 Z2173 110)⟩,(R u127 Z3164 127),(R (R Z4332 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4852 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R (R Z6240 u24 24) u88 88),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u113 Z2526 113),(R (R Z7549 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3465⟩,⟨⟨Z353,(R (R Z5261 u84 84) u96 96),Z353,Z353⟩,⟨(R Z1786 u36 36),Z6579,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u113 Z2744 113),Z3726⟩,⟨⟨(R u15 Z631 15),(R Z5751 u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6876,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u113 Z2952 113),(R Z4006 u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6031,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2219,(R Z7290 u82 82),Z2219,Z2219⟩,(R u63 Z3239 63),Z4498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4570 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z6095,Z1023,Z1023⟩,⟨(R Z2318 u46 46),Z7354,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4991 u76 76) u96 96),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1497,(R (R Z6368 u24 24) u88 88),Z1497,Z1497⟩,⟨(R u49 Z2549 49),Z7832,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3553⟩,⟨⟨(R u1 Z415 1),(R (R Z5370 u22 22) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u102 Z1900 102),Z6652,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u102 Z2799 102),Z3794⟩,⟨⟨Z714,(R (R Z5785 u36 36) u100 100),Z714,Z714⟩,⟨Z2113,(R Z7052 u82 82),Z2113,Z2113⟩,(R u127 (R u124 Z3045 124) 127),Z4158⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4662,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1124 u82 82) u88 88),Z6148,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u110 (R u102 Z2391 102) 110),(R (R Z7498 u24 24) u88 88),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,Z3326⟩,⟨⟨(R Z269 u38 38),(R (R (R Z5078 u22 22) u36 36) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6395 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2621 113),Z3620⟩,⟨⟨(R Z483 u26 26),(R (R Z5468 u36 36) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u102 Z1963 102),(R (R Z6734 u24 24) u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u127 Z2852 127),Z3842⟩,⟨⟨(R u79 Z748 79),Z5950,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2152,Z7171,Z2152,Z2152⟩,(R u124 Z3118 124),(R (R Z4262 u22 22) u91 91)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4758 u36 36) u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1235,(R Z6204 u82 82),Z1235,Z1235⟩,⟨Z2479,(R (R Z7529 u24 24) u88 88),Z2479,Z2479⟩,Z3432⟩,⟨⟨(R u15 Z309 15),(R (R Z5156 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6543,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2696 u84 84) u100 100),Z3686⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z5694,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z2022,(R (R Z6803 u24 24) u88 88),Z2022,Z2022⟩,(R Z2909 u88 88),Z3885⟩,⟨⟨(R u15 Z765 15),Z5994,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2177,(R (R (R Z7209 u24 24) u82 82) u88 88),Z2177,Z2177⟩,Z3177,(R (R (R Z4432 u36 36) u91 91) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z4862 u36 36) u100 100),Z141,Z141⟩,⟨Z1357,Z6272,Z1357,Z1357⟩,⟨(R u113 Z2530 113),(R (R Z7556 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3491⟩,⟨⟨(R Z377 u24 24),(R (R (R Z5272 u36 36) u84 84) u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1808,Z6595,Z1808,Z1808⟩,Z2755,Z3737⟩,⟨⟨(R u79 Z648 79),(R (R Z5764 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2064,(R (R Z6887 u24 24) u88 88),Z2064,Z2064⟩,(R u113 Z2958 113),Z4022⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z6040,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2236,Z7299,Z2236,Z2236⟩,(R u127 Z3248 127),(R (R (R Z4514 u36 36) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4577 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1051,Z6108,Z1051,Z1051⟩,⟨(R u110 Z2328 110),Z7374,(R u110 Z2328 110),(R u110 Z2328 110)⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u1 Z207 1),(R (R Z5011 u76 76) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1504,(R (R Z6374 u24 24) u88 88),Z1504,Z1504⟩,(R u113 Z2569 113),Z3575⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5377 u22 22) u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u102 Z1951 102),Z6667,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u63 Z2815 63),Z3811⟩,⟨⟨(R u15 Z730 15),Z5824,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2133,(R (R Z7087 u24 24) u88 88),Z2133,Z2133⟩,(R u127 Z3061 127),Z4174⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1128 u82 82) u88 88),Z6168,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2401,(R (R Z7515 u24 24) u88 88),Z2401,Z2401⟩,Z3372⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z5130,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6400 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2632 113),Z3637⟩,⟨⟨(R u90 Z495 90),(R (R (R (R Z5598 u36 36) u91 91) u96 96) u100 100),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z6747,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,(R Z2881 u24 24),Z3854⟩,⟨⟨(R u79 Z752 79),Z5959,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2165,(R Z7180 u82 82),Z2165,Z2165⟩,(R u63 Z3136 63),(R (R (R Z4276 u22 22) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4773 u84 84) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u90 Z1268 90),(R Z6212 u82 82),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2505,(R (R Z7536 u24 24) u88 88),Z2505,Z2505⟩,Z3451⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5197 u22 22) u84 84) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6552,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u49 Z2707 49),Z3691⟩,⟨⟨(R Z586 u28 28),(R (R (R Z5711 u36 36) u96 96) u100 100),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z2028,Z6843,Z2028,Z2028⟩,(R u49 Z2920 49),Z3927⟩,⟨⟨(R u79 Z786 79),Z6002,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2182,(R (R (R Z7214 u24 24) u82 82) u88 88),Z2182,Z2182⟩,(R u110 Z3211 110),(R Z4458 u91 91)⟩⟩,⟨⟨⟨Z153,Z4885,Z153,Z153⟩,⟨Z1452,(R (R Z6294 u24 24) u88 88),Z1452,Z1452⟩,⟨(R u113 Z2534 113),(R (R Z7564 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3498⟩,⟨⟨Z386,(R Z5294 u84 84),Z386,Z386⟩,⟨(R Z1814 u100 100),Z6604,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2778 u22 22) u38 38),Z3756⟩,⟨⟨Z671,(R (R Z5769 u36 36) u100 100),Z671,Z671⟩,⟨(R u102 Z2071 102),(R (R Z6918 u24 24) u88 88),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R (R Z2987 u26 26) u60 60),Z4038⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z6052,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2241,(R (R Z7310 u24 24) u88 88),Z2241,Z2241⟩,(R u127 Z3252 127),(R Z4525 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4550 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z965 u84 84) u91 91),Z6072,(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨Z2255,(R (R Z7317 u24 24) u88 88),Z2255,Z2255⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z166 u36 36),(R Z4917 u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1490,(R (R Z6352 u24 24) u88 88),Z1490,Z1490⟩,⟨(R u49 Z2542 49),Z7752,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3524⟩,⟨⟨Z401,(R Z5311 u84 84),Z401,Z401⟩,⟨Z1886,Z6619,Z1886,Z1886⟩,Z2792,Z3762⟩,⟨⟨(R Z695 u46 46),(R (R Z5775 u36 36) u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z2084,(R (R Z6956 u24 24) u88 88),Z2084,Z2084⟩,(R u124 (R u90 Z2995 90) 124),(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4626,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1074,Z6131,Z1074,Z1074⟩,⟨(R u110 Z2378 110),(R (R Z7400 u24 24) u88 88),(R u110 Z2378 110),(R u110 Z2378 110)⟩,Z3317⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1533 90),(R (R Z6382 u24 24) u88 88),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R Z2593 u82 82),Z3613⟩,⟨⟨Z455,(R Z5399 u22 22),Z455,Z455⟩,⟨(R u102 Z1956 102),Z6703,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z2837 127),Z3823⟩,⟨⟨(R u15 Z741 15),Z5851,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2139,(R (R Z7093 u24 24) u88 88),Z2139,Z2139⟩,(R u124 Z3111 124),(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4726,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z6180 u24 24) u82 82) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7521 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3395⟩,⟨⟨(R u102 Z288 102),(R Z5147 u96 96),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1631 u24 24) u28 28),Z6444,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,Z2645,Z3645⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5653 u36 36) u96 96) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1977,Z6772,Z1977,Z1977⟩,Z2886,Z3874⟩,⟨⟨Z758,(R (R Z5973 u24 24) u88 88),Z758,Z758⟩,⟨Z2170,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2170,Z2170⟩,(R u127 Z3154 127),(R Z4302 u22 22)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4789 u22 22) u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1320 90),(R Z6228 u82 82),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u49 Z2518 49),(R (R Z7544 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3460⟩,⟨⟨(R u79 Z344 79),(R Z5254 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1762 u100 100),Z6571,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u113 Z2738 113),Z3703⟩,⟨⟨(R u15 Z621 15),(R Z5735 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2040,Z6869,Z2040,Z2040⟩,(R u113 Z2940 113),(R Z3986 u22 22)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6023,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2209,(R Z7256 u82 82),Z2209,Z2209⟩,(R u63 Z3232 63),Z4486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4561 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z974,Z6083,Z974,Z974⟩,⟨(R u124 Z2280 124),Z7343,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3264⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R (R Z4942 u22 22) u36 36) u76 76) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1494,(R (R Z6363 u24 24) u88 88),Z1494,Z1494⟩,⟨(R u49 Z2546 49),Z7766,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3540⟩,⟨⟨(R Z405 u88 88),(R (R (R (R Z5363 u22 22) u36 36) u96 96) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1896 u38 38),Z6636,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u102 Z2796 102),Z3771⟩,⟨⟨(R u110 Z704 110),(R (R Z5780 u36 36) u100 100),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z2107,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2107,Z2107⟩,(R u124 (R u90 Z3007 90) 124),Z4142⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4646,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1112,Z6139,Z1112,Z1112⟩,⟨(R u110 (R u102 Z2385 102) 110),(R (R Z7490 u24 24) u88 88),(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,Z3323⟩,⟨⟨Z249,(R Z5066 u84 84),Z249,Z249⟩,⟨(R u90 Z1545 90),(R (R Z6391 u24 24) u88 88),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u49 Z2608 49),Z3617⟩,⟨⟨Z472,(R Z5412 u22 22),Z472,Z472⟩,⟨(R u102 Z1960 102),(R (R Z6717 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 Z2847 127),Z3830⟩,⟨⟨(R u79 Z745 79),Z5915,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2146,Z7134,Z2146,Z2146⟩,(R u124 (R u92 Z3115 92) 124),(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4751 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1179 u88 88),(R Z6199 u82 82),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2476 u46 46),(R (R Z7525 u24 24) u88 88),(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3417⟩,⟨⟨Z300,(R (R Z5152 u36 36) u100 100),Z300,Z300⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6536,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2671 u36 36) u60 60),Z3668⟩,⟨⟨(R u15 Z531 15),(R (R Z5669 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2006,(R (R Z6798 u24 24) u88 88),Z2006,Z2006⟩,Z2906,Z3880⟩,⟨⟨(R u15 Z762 15),Z5980,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u110 Z2174 110),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u110 Z2174 110),(R u110 Z2174 110)⟩,(R u127 Z3165 127),(R Z4422 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4855 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z6256,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u113 Z2527 113),(R (R Z7550 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3467⟩,⟨⟨Z357,(R (R Z5264 u84 84) u96 96),Z357,Z357⟩,⟨(R Z1787 u36 36),Z6580,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u113 Z2745 113),Z3729⟩,⟨⟨(R u15 Z633 15),(R (R Z5761 u36 36) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u102 Z2058 102),Z6877,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u113 Z2953 113),(R (R Z4010 u36 36) u100 100)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6032,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2223,(R Z7292 u82 82),Z2223,Z2223⟩,(R u63 Z3241 63),Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4572 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,Z6100,Z1038,Z1038⟩,⟨(R Z2319 u46 46),Z7355,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u63 Z3272 63)⟩,⟨⟨Z194,(R Z5001 u76 76),Z194,Z194⟩,⟨Z1499,(R (R Z6370 u24 24) u88 88),Z1499,Z1499⟩,⟨(R u49 Z2550 49),Z7841,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3557⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5374 u22 22) u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u102 Z1905 102),Z6655,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2801,Z3799⟩,⟨⟨(R u110 Z715 110),(R (R Z5787 u36 36) u100 100),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z2121,(R (R Z7054 u24 24) u88 88),Z2121,Z2121⟩,(R u127 (R u124 Z3049 124) 127),Z4162⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4678,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1125 u82 82) u88 88),Z6159,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u110 (R u102 Z2392 102) 110),(R (R Z7512 u24 24) u88 88),(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,Z3328⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5084 u22 22),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6396 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2622 113),Z3632⟩,⟨⟨(R Z484 u26 26),(R (R Z5469 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z6738,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,Z2855,Z3847⟩,⟨⟨(R u79 Z749 79),Z5954,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2156,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2156,Z2156⟩,Z3124,(R Z4266 u22 22)⟩⟩,⟨⟨⟨Z88,Z4761,Z88,Z88⟩,⟨Z1247,(R Z6207 u82 82),Z1247,Z1247⟩,⟨(R u110 Z2491 110),(R (R Z7530 u24 24) u88 88),(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3434⟩,⟨⟨(R u15 Z320 15),Z5171,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6544,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2700,Z3688⟩,⟨⟨Z567,Z5706,Z567,Z567⟩,⟨Z2024,(R (R Z6804 u24 24) u88 88),Z2024,Z2024⟩,(R Z2910 u88 88),Z3886⟩,⟨⟨(R u15 Z766 15),Z5996,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u110 Z2179 110),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u110 Z2179 110),(R u110 Z2179 110)⟩,Z3195,(R Z4438 u91 91)⟩⟩,⟨⟨⟨Z146,(R (R Z4864 u36 36) u100 100),Z146,Z146⟩,⟨Z1361,Z6276,Z1361,Z1361⟩,⟨(R u113 Z2531 113),(R (R Z7558 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3493⟩,⟨⟨(R Z378 u24 24),(R (R (R Z5273 u36 36) u84 84) u100 100),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1809,Z6596,Z1809,Z1809⟩,Z2764,Z3738⟩,⟨⟨(R u79 Z656 79),(R (R Z5765 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2065,Z6891,Z2065,Z2065⟩,Z2961,Z4026⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z6046 u24 24) u88 88),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2237,Z7305,Z2237,Z2237⟩,(R u127 Z3249 127),(R (R (R Z4515 u36 36) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4578 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1058,(R (R Z6114 u24 24) u88 88),Z1058,Z1058⟩,⟨(R u110 Z2329 110),Z7375,(R u110 Z2329 110),(R u110 Z2329 110)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u1 Z211 1),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1510,(R (R Z6375 u24 24) u88 88),Z1510,Z1510⟩,(R u113 Z2570 113),Z3589⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5378 u22 22) u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u110 (R u102 Z1952 102) 110),Z6668,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,(R u63 Z2821 63),Z3813⟩,⟨⟨(R u15 Z731 15),Z5828,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2134,(R (R Z7088 u24 24) u88 88),Z2134,Z2134⟩,(R u124 (R u92 Z3101 92) 124),Z4178⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4698,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R Z6172 u82 82),Z1129,Z1129⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7516 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3375⟩,⟨⟨(R u102 Z277 102),Z5135,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1627 u24 24) u28 28),Z6416,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,(R u113 Z2633 113),Z3639⟩,⟨⟨(R u90 Z502 90),(R (R (R Z5610 u36 36) u91 91) u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,(R Z2882 u24 24),Z3861⟩,⟨⟨(R u79 Z753 79),Z5960,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2166,(R Z7181 u82 82),Z2166,Z2166⟩,(R u63 Z3140 63),(R Z4286 u22 22)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1287 u91 91),(R Z6215 u82 82),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R u49 Z2509 49),(R (R Z7537 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3452⟩,⟨⟨(R u79 Z335 79),(R (R (R (R Z5198 u22 22) u36 36) u84 84) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6559,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u49 Z2719 49),Z3692⟩,⟨⟨Z587,(R (R (R Z5712 u36 36) u96 96) u100 100),Z587,Z587⟩,⟨Z2029,Z6845,Z2029,Z2029⟩,(R u49 Z2921 49),Z3951⟩,⟨⟨(R u79 Z788 79),Z6007,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2186,(R Z7243 u82 82),Z2186,Z2186⟩,(R u110 Z3217 110),(R Z4466 u91 91)⟩⟩,⟨⟨⟨Z158,Z4888,Z158,Z158⟩,⟨Z1464,(R (R Z6295 u24 24) u88 88),Z1464,Z1464⟩,⟨(R u113 Z2536 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3506⟩,⟨⟨Z390,(R Z5295 u84 84),Z390,Z390⟩,⟨(R Z1815 u100 100),Z6607,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u102 Z2782 102),Z3758⟩,⟨⟨Z676,(R (R Z5770 u36 36) u100 100),Z676,Z676⟩,⟨(R u102 Z2072 102),(R (R Z6948 u24 24) u88 88),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R (R Z2988 u26 26) u60 60),Z4046⟩,⟨⟨Z917,Z6064,Z917,Z917⟩,⟨Z2242,(R (R Z7311 u24 24) u88 88),Z2242,Z2242⟩,(R u127 Z3253 127),(R Z4530 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4557 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),Z6076,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z7318 u24 24) u88 88),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z167 u36 36),(R Z4920 u76 76),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1491,(R (R Z6358 u24 24) u88 88),Z1491,Z1491⟩,⟨(R u49 Z2543 49),Z7753,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3525⟩,⟨⟨(R Z402 u88 88),(R (R (R Z5317 u22 22) u36 36) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1892 u38 38),Z6623,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u102 Z2793 102),Z3763⟩,⟨⟨(R Z696 u46 46),(R (R Z5776 u36 36) u100 100),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z2095,(R (R Z6957 u24 24) u88 88),Z2095,Z2095⟩,(R u90 Z2998 90),(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4630,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1075,Z6132,Z1075,Z1075⟩,⟨(R u110 (R u102 Z2379 102) 110),(R (R Z7401 u24 24) u88 88),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,Z3318⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1534,(R (R Z6383 u24 24) u88 88),Z1534,Z1534⟩,Z2594,Z3614⟩,⟨⟨Z459,(R Z5404 u22 22),Z459,Z459⟩,⟨(R u102 Z1957 102),Z6712,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z2840 127),Z3826⟩,⟨⟨(R u79 Z742 79),Z5853,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2140,(R (R Z7094 u24 24) u88 88),Z2140,Z2140⟩,(R u124 (R u92 Z3112 92) 124),(R (R Z4210 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4733 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1154 u24 24),(R Z6184 u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7522 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3397⟩,⟨⟨(R u102 Z289 102),(R (R Z5149 u36 36) u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6495,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2647,Z3661⟩,⟨⟨(R u15 Z517 15),(R Z5660 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1978,(R (R Z6793 u24 24) u88 88),Z1978,Z1978⟩,Z2891,Z3875⟩,⟨⟨(R u15 Z759 15),(R (R Z5974 u24 24) u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2171,(R (R (R Z7202 u24 24) u82 82) u88 88),Z2171,Z2171⟩,(R u127 Z3162 127),(R Z4310 u22 22)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4803 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z6232 u82 82),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u49 Z2524 49),(R (R Z7546 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3463⟩,⟨⟨(R u79 Z346 79),(R Z5255 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1765,Z6572,Z1765,Z1765⟩,(R u113 Z2739 113),Z3716⟩,⟨⟨(R u15 Z622 15),(R Z5737 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2050,Z6871,Z2050,Z2050⟩,(R u113 Z2943 113),(R Z3998 u91 91)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6024,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2212,(R Z7275 u82 82),Z2212,Z2212⟩,(R u63 Z3234 63),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4564 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,Z6084,Z980,Z980⟩,⟨(R (R Z2290 u76 76) u100 100),Z7345,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4945 u22 22) u76 76),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1495,(R (R Z6364 u24 24) u88 88),Z1495,Z1495⟩,⟨(R u49 Z2547 49),Z7767,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3542⟩,⟨⟨Z406,(R (R Z5366 u22 22) u96 96),Z406,Z406⟩,⟨Z1897,Z6647,Z1897,Z1897⟩,Z2797,Z3774⟩,⟨⟨(R u110 Z706 110),(R (R Z5782 u36 36) u100 100),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z2108,(R Z7043 u82 82),Z2108,Z2108⟩,(R u90 Z3009 90),(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4650,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1122,Z6144,Z1122,Z1122⟩,⟨(R u110 (R u102 Z2388 102) 110),(R (R Z7491 u24 24) u88 88),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,Z3324⟩,⟨⟨Z258,(R Z5069 u84 84),Z258,Z258⟩,⟨(R Z1550 u96 96),(R (R Z6392 u24 24) u88 88),(R Z1550 u96 96),(R Z1550 u96 96)⟩,(R u49 Z2609 49),Z3618⟩,⟨⟨(R Z480 u26 26),(R (R (R Z5454 u36 36) u96 96) u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z6721,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,(R u127 Z2849 127),Z3831⟩,⟨⟨(R u79 Z746 79),Z5931,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2150,Z7158,Z2150,Z2150⟩,(R u124 (R u92 Z3116 92) 124),(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1180 u88 88),(R Z6200 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2477 u46 46),(R (R Z7526 u24 24) u88 88),(R Z2477 u46 46),(R Z2477 u46 46)⟩,Z3418⟩,⟨⟨(R u15 Z305 15),(R (R Z5153 u36 36) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6539,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u124 Z2678 124),Z3670⟩,⟨⟨(R u79 Z551 79),(R (R Z5671 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2015,(R (R Z6799 u24 24) u88 88),Z2015,Z2015⟩,(R Z2907 u88 88),Z3881⟩,⟨⟨(R u15 Z763 15),Z5990,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u110 Z2175 110),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u110 Z2175 110),(R u110 Z2175 110)⟩,(R u127 Z3166 127),(R (R Z4426 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4860 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1355,Z6260,Z1355,Z1355⟩,⟨(R u113 Z2528 113),(R (R Z7551 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3488⟩,⟨⟨Z366,(R (R (R Z5269 u36 36) u84 84) u100 100),Z366,Z366⟩,⟨(R Z1788 u36 36),Z6584,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2750,Z3733⟩,⟨⟨(R u15 Z634 15),(R (R Z5762 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z2059 102),Z6882,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u113 Z2955 113),(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6035 u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2224,(R (R Z7293 u24 24) u88 88),Z2224,Z2224⟩,(R u63 Z3244 63),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4574 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1046 u22 22),(R Z6103 u82 82),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u110 Z2326 110),Z7360,(R u110 Z2326 110),(R u110 Z2326 110)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z200 1),(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1500,(R (R Z6371 u24 24) u88 88),Z1500,Z1500⟩,(R u49 Z2551 49),Z3559⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5375 u22 22) u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1911,Z6656,Z1911,Z1911⟩,Z2806,Z3800⟩,⟨⟨Z718,Z5819,Z718,Z718⟩,⟨Z2130,(R (R Z7085 u24 24) u88 88),Z2130,Z2130⟩,(R u127 (R u124 Z3050 124) 127),Z4166⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4680,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1126 u88 88),Z6163,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u110 (R u102 Z2394 102) 110),(R (R Z7513 u24 24) u88 88),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,Z3352⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5092 u36 36) u100 100),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6398 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2623 113),Z3633⟩,⟨⟨(R Z485 u26 26),(R (R Z5470 u36 36) u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z6742,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,Z2859,Z3848⟩,⟨⟨(R u79 Z750 79),Z5955,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u110 Z2163 110),(R Z7177 u82 82),(R u110 Z2163 110),(R u110 Z2163 110)⟩,(R u63 Z3127 63),(R (R Z4270 u22 22) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1259 u26 26),(R Z6208 u82 82),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u110 Z2493 110),(R (R Z7532 u24 24) u88 88),(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3437⟩,⟨⟨(R u79 Z328 79),Z5175,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1712,Z6547,Z1712,Z1712⟩,(R u49 Z2705 49),Z3689⟩,⟨⟨Z569,(R (R (R Z5709 u36 36) u96 96) u100 100),Z569,Z569⟩,⟨Z2025,(R (R Z6805 u24 24) u88 88),Z2025,Z2025⟩,(R Z2911 u88 88),(R Z3907 u84 84)⟩,⟨⟨(R u15 Z767 15),Z5998,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u110 Z2180 110),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R Z3200 u46 46),(R Z4442 u91 91)⟩⟩,⟨⟨⟨Z147,(R (R Z4865 u36 36) u100 100),Z147,Z147⟩,⟨(R Z1366 u28 28),Z6288,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2532 113),(R (R Z7559 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3495⟩,⟨⟨(R Z379 u24 24),(R (R (R Z5274 u36 36) u84 84) u100 100),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1812 u100 100),Z6600,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R Z2774 u38 38),Z3739⟩,⟨⟨(R u79 Z660 79),(R (R Z5767 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2066,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2066,Z2066⟩,Z2965,Z4030⟩,⟨⟨(R Z887 u22 22),(R (R Z6047 u24 24) u88 88),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2238,(R (R Z7307 u24 24) u88 88),Z2238,Z2238⟩,(R u127 Z3250 127),(R (R (R Z4516 u36 36) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4580 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1070,(R (R Z6115 u24 24) u88 88),Z1070,Z1070⟩,⟨Z2347,Z7376,Z2347,Z2347⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1516,(R (R Z6376 u24 24) u88 88),Z1516,Z1516⟩,(R u113 Z2572 113),Z3591⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5379 u22 22) u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u102 Z1953 102),Z6672,(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u63 Z2824 63),Z3814⟩,⟨⟨(R u15 Z732 15),Z5834,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2135,(R (R Z7089 u24 24) u88 88),Z2135,Z2135⟩,(R u124 (R u92 Z3106 92) 124),Z4186⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4706,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1142,(R Z6176 u82 82),Z1142,Z1142⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7517 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3378⟩,⟨⟨(R u102 Z283 102),(R (R (R Z5138 u36 36) u96 96) u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R Z1628 u24 24) u28 28),Z6420,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,(R u113 Z2634 113),Z3641⟩,⟨⟨(R u90 Z505 90),(R (R (R Z5611 u36 36) u91 91) u100 100),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u102 Z1969 102),(R Z6754 u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R Z2883 u24 24),Z3866⟩,⟨⟨(R u79 Z754 79),(R Z5963 u82 82),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u110 Z2167 110),(R Z7182 u82 82),(R u110 Z2167 110),(R u110 Z2167 110)⟩,(R u127 Z3151 127),(R Z4290 u22 22)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4777 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z6216 u82 82),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u49 Z2511 49),(R (R Z7539 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3455⟩,⟨⟨(R u79 Z340 79),(R (R Z5204 u22 22) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1736 u36 36),Z6563,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u113 Z2727 113),Z3694⟩,⟨⟨(R Z588 u28 28),(R (R (R Z5713 u36 36) u96 96) u100 100),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z2030,Z6847,Z2030,Z2030⟩,(R u49 Z2927 49),Z3955⟩,⟨⟨(R u79 Z793 79),Z6008,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2189,(R Z7251 u82 82),Z2189,Z2189⟩,(R u110 Z3222 110),(R Z4470 u96 96)⟩⟩,⟨⟨⟨Z162,(R Z4909 u76 76),Z162,Z162⟩,⟨Z1465,(R (R Z6296 u24 24) u88 88),Z1465,Z1465⟩,⟨(R u113 Z2538 113),(R (R Z7566 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3517⟩,⟨⟨Z392,(R Z5297 u84 84),Z392,Z392⟩,⟨Z1817,Z6608,Z1817,Z1817⟩,(R u102 Z2787 102),Z3759⟩,⟨⟨Z688,(R (R Z5771 u36 36) u100 100),Z688,Z688⟩,⟨Z2076,(R (R Z6949 u24 24) u88 88),Z2076,Z2076⟩,(R (R Z2989 u26 26) u60 60),(R Z4050 u76 76)⟩,⟨⟨Z922,Z6067,Z922,Z922⟩,⟨Z2243,(R (R Z7312 u24 24) u88 88),Z2243,Z2243⟩,(R u127 Z3254 127),(R Z4534 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4558 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z6079,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u124 Z2271 124),(R (R Z7319 u24 24) u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u127 Z3261 127)⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R (R Z4927 u36 36) u76 76) u84 84) u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1492,(R (R Z6359 u24 24) u88 88),Z1492,Z1492⟩,⟨(R u49 Z2544 49),Z7754,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3536⟩,⟨⟨(R Z403 u88 88),(R (R (R (R Z5342 u22 22) u36 36) u91 91) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1893 u38 38),Z6628,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2794,Z3764⟩,⟨⟨(R Z697 u46 46),(R (R Z5778 u36 36) u100 100),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z2099,(R (R Z6958 u24 24) u88 88),Z2099,Z2099⟩,(R u124 (R u90 Z3004 90) 124),(R Z4126 u22 22)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4634,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1110,Z6135,Z1110,Z1110⟩,⟨(R u110 (R u102 Z2382 102) 110),(R (R Z7404 u24 24) u88 88),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,Z3320⟩,⟨⟨Z244,(R (R (R Z5020 u36 36) u76 76) u100 100),Z244,Z244⟩,⟨(R u90 Z1543 90),(R (R Z6384 u24 24) u88 88),(R u90 Z1543 90),(R u90 Z1543 90)⟩,(R u49 Z2597 49),Z3615⟩,⟨⟨Z460,(R Z5405 u22 22),Z460,Z460⟩,⟨(R u110 (R u102 Z1958 102) 110),Z6713,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,(R u127 Z2841 127),Z3827⟩,⟨⟨(R u79 Z743 79),Z5859,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2144,Z7131,Z2144,Z2144⟩,(R u124 (R u92 Z3113 92) 124),(R (R (R Z4214 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4740 u76 76) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1176 u88 88),(R Z6195 u82 82),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7523 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3399⟩,⟨⟨(R u102 Z293 102),(R (R Z5150 u36 36) u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6500,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2668 u36 36) u60 60),Z3663⟩,⟨⟨(R u15 Z518 15),(R (R Z5665 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z2001,(R (R Z6795 u24 24) u88 88),Z2001,Z2001⟩,Z2896,Z3878⟩,⟨⟨(R u15 Z760 15),(R (R Z5975 u24 24) u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2172,(R (R (R Z7204 u24 24) u82 82) u88 88),Z2172,Z2172⟩,(R u127 Z3163 127),(R (R Z4330 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4849 u36 36) u96 96) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R (R Z6238 u24 24) u88 88),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u113 Z2525 113),(R (R Z7547 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3464⟩,⟨⟨Z349,(R (R (R (R Z5258 u36 36) u84 84) u96 96) u100 100),Z349,Z349⟩,⟨Z1785,Z6576,Z1785,Z1785⟩,(R u113 Z2743 113),Z3718⟩,⟨⟨(R u15 Z630 15),(R Z5739 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6873,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u113 Z2946 113),Z4002⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6028,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2217,(R Z7282 u82 82),Z2217,Z2217⟩,(R u63 Z3235 63),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4568 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z986,Z6091,Z986,Z986⟩,⟨Z2295,Z7351,Z2295,Z2295⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4948 u22 22) u76 76),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1496,(R (R Z6366 u24 24) u88 88),Z1496,Z1496⟩,⟨(R u49 Z2548 49),Z7768,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3543⟩,⟨⟨(R u1 Z414 1),(R (R Z5369 u22 22) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u102 Z1899 102),Z6648,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u102 Z2798 102),Z3793⟩,⟨⟨(R u110 Z710 110),(R (R Z5783 u36 36) u100 100),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z2110,(R Z7047 u82 82),Z2110,Z2110⟩,(R u63 Z3037 63),(R (R Z4152 u36 36) u100 100)⟩⟩,⟨⟨⟨Z35,Z4654,Z35,Z35⟩,⟨(R (R Z1123 u82 82) u88 88),Z6147,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u110 (R u102 Z2389 102) 110),(R (R Z7494 u24 24) u88 88),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,Z3325⟩,⟨⟨(R Z268 u22 22),(R Z5070 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6394 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2610 49),Z3619⟩,⟨⟨(R Z482 u26 26),(R (R Z5466 u36 36) u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u102 Z1962 102),(R Z6731 u82 82),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u127 Z2850 127),Z3832⟩,⟨⟨(R u79 Z747 79),Z5943,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2151,Z7160,Z2151,Z2151⟩,(R u124 (R u92 Z3117 92) 124),(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4757 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1181,(R Z6203 u82 82),Z1181,Z1181⟩,⟨(R Z2478 u46 46),(R (R Z7528 u24 24) u88 88),(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3420⟩,⟨⟨(R u15 Z308 15),(R (R Z5154 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6540,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u124 Z2684 124),Z3680⟩,⟨⟨(R u79 Z556 79),Z5686,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2016,(R (R Z6801 u24 24) u88 88),Z2016,Z2016⟩,(R Z2908 u88 88),Z3882⟩,⟨⟨(R u15 Z764 15),Z5992,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2176,(R (R (R Z7208 u24 24) u82 82) u88 88),Z2176,Z2176⟩,Z3175,(R (R (R Z4430 u36 36) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4861 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1356,Z6264,Z1356,Z1356⟩,⟨(R u113 Z2529 113),(R (R Z7555 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3489⟩,⟨⟨(R Z374 u24 24),(R (R (R Z5270 u36 36) u84 84) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1789 u36 36),Z6591,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2753,Z3735⟩,⟨⟨(R u79 Z647 79),(R (R Z5763 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z2060 102),(R Z6884 u82 82),(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u113 Z2956 113),Z4018⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6036 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2229,Z7296,Z2229,Z2229⟩,(R u63 Z3247 63),(R (R (R Z4513 u36 36) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4576 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1048 u22 22),(R Z6104 u82 82),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u110 Z2327 110),Z7371,(R u110 Z2327 110),(R u110 Z2327 110)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u1 Z201 1),(R (R Z5008 u76 76) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1503,(R (R Z6372 u24 24) u88 88),Z1503,Z1503⟩,(R u113 Z2568 113),Z3561⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5376 u22 22) u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1923,Z6663,Z1923,Z1923⟩,(R u63 Z2814 63),Z3810⟩,⟨⟨(R u15 Z726 15),Z5820,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2131,(R (R Z7086 u24 24) u88 88),Z2131,Z2131⟩,(R u127 Z3056 127),Z4170⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4682,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1127 u82 82),Z6164,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u110 Z2397 110),(R (R Z7514 u24 24) u88 88),(R u110 Z2397 110),(R u110 Z2397 110)⟩,Z3357⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5128 u36 36) u100 100),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6399 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2624 113),Z3635⟩,⟨⟨(R u90 Z491 90),(R (R Z5472 u36 36) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u102 Z1966 102),Z6743,(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2871,Z3849⟩,⟨⟨(R u79 Z751 79),Z5956,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2164,(R Z7178 u82 82),Z2164,Z2164⟩,(R u63 Z3128 63),(R (R (R Z4274 u22 22) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4768 u22 22) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1260 u26 26),(R Z6211 u82 82),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u110 Z2495 110),(R (R Z7534 u24 24) u88 88),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3439⟩,⟨⟨(R u79 Z331 79),Z5191,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6548,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u49 Z2706 49),Z3690⟩,⟨⟨Z580,(R (R (R Z5710 u36 36) u96 96) u100 100),Z580,Z580⟩,⟨Z2027,Z6842,Z2027,Z2027⟩,Z2912,(R Z3911 u22 22)⟩,⟨⟨(R u15 Z768 15),Z5999,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u110 Z2181 110),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u110 Z2181 110),(R u110 Z2181 110)⟩,(R Z3201 u46 46),(R Z4450 u91 91)⟩⟩,⟨⟨⟨Z149,(R (R Z4867 u36 36) u100 100),Z149,Z149⟩,⟨Z1447,Z6292,Z1447,Z1447⟩,⟨(R u113 Z2533 113),(R (R Z7560 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3496⟩,⟨⟨Z380,(R (R (R Z5276 u36 36) u84 84) u100 100),Z380,Z380⟩,⟨(R Z1813 u100 100),Z6603,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2776 u22 22) u38 38),Z3741⟩,⟨⟨Z669,(R (R Z5768 u36 36) u100 100),Z669,Z669⟩,⟨(R u102 Z2070 102),(R Z6907 u82 82),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z2971,Z4034⟩,⟨⟨(R Z888 u26 26),(R (R Z6048 u24 24) u88 88),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2240,(R (R Z7309 u24 24) u88 88),Z2240,Z2240⟩,(R u127 Z3251 127),(R Z4522 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4586 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1071,(R (R Z6116 u24 24) u88 88),Z1071,Z1071⟩,⟨(R u110 Z2375 110),Z7380,(R u110 Z2375 110),(R u110 Z2375 110)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1531 90),(R (R Z6378 u24 24) u88 88),(R u90 Z1531 90),(R u90 Z1531 90)⟩,(R u113 Z2573 113),Z3595⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5381 u22 22) u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u102 Z1954 102),Z6683,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u63 Z2826 63),Z3816⟩,⟨⟨(R u15 Z734 15),Z5839,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2136,(R (R Z7090 u24 24) u88 88),Z2136,Z2136⟩,(R u124 (R u92 Z3107 92) 124),(R (R Z4190 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1150 u24 24),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7519 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3380⟩,⟨⟨(R u102 Z286 102),(R Z5144 u96 96),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1629 u28 28),Z6424,(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R u113 Z2635 113),Z3642⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5613 u36 36) u91 91) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R Z6757 u82 82),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,(R Z2884 u24 24),Z3868⟩,⟨⟨(R u79 Z755 79),(R Z5964 u82 82),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u110 Z2168 110),(R Z7186 u82 82),(R u110 Z2168 110),(R u110 Z2168 110)⟩,(R u127 Z3152 127),(R Z4294 u22 22)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4780 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z6223 u82 82),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u49 Z2514 49),(R (R Z7541 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3456⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1737 u38 38),Z6564,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2731 113),Z3696⟩,⟨⟨(R Z590 u28 28),(R (R (R Z5714 u36 36) u96 96) u100 100),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z2038,Z6851,Z2038,Z2038⟩,(R u49 Z2930 49),Z3978⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6012,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2191,(R Z7254 u82 82),Z2191,Z2191⟩,(R u110 Z3223 110),(R (R Z4476 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4910 u76 76) u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1470,Z6348,Z1470,Z1470⟩,⟨(R u113 Z2540 113),Z7583,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3521⟩,⟨⟨Z397,(R Z5307 u84 84),Z397,Z397⟩,⟨Z1871,Z6611,Z1871,Z1871⟩,(R u102 Z2789 102),Z3760⟩,⟨⟨(R Z693 u46 46),(R (R Z5773 u36 36) u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z2081 u100 100),(R (R Z6952 u24 24) u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R Z2990 u26 26),(R (R Z4078 u76 76) u96 96)⟩,⟨⟨Z941,Z6068,Z941,Z941⟩,⟨Z2246,(R (R Z7313 u24 24) u88 88),Z2246,Z2246⟩,(R u127 Z3257 127),(R Z4538 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20353 ok20353)
