import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s23982 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123156577386536) (lf 90117) (lf 90117)) (node (lf 127005875298439) (lf 747674507178983436) (lf 127005875298439) (lf 127005875298439)) (lf 134704470204565) (lf 141303956283625)) (node (node (lf 92919001391241) (lf 119860592590926) (lf 92919001391241) (lf 92919001391241)) (node (lf 62125695688721) (lf 101158828245028) (lf 62125695688721) (lf 62125695688721)) (lf 123709890896033) (lf 3326221)) (node (node (lf 720655664502898824) (lf 111057050353700) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 178127595151364) (lf 101166478721066) (lf 178127595151364) (lf 178127595151364)) (lf 15638257833) (lf 3342663)) (node (node (lf 88520954912905) (lf 16375513183) (lf 88520954912905) (lf 88520954912905)) (node (lf 131405532684431) (lf 9002947957855609290808) (lf 131405532684431) (lf 131405532684431)) (lf 141303419347177) (lf 3506553))) (node (node (node (lf 4630585349) (lf 8855256906177794457646) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 127552744914956) (lf 57727112241161) (lf 57727112241161)) (lf 9076798001593970114710) (lf 208915800096860)) (node (node (lf 11476885643) (lf 8265105231896812109908) (lf 11476885643) (lf 11476885643)) (node (lf 16443187379) (lf 945863679390810148) (lf 16443187379) (lf 16443187379)) (lf 1990887) (lf 3440927)) (node (node (lf 12013756563) (lf 105015306240048) (lf 12013756563) (lf 12013756563)) (node (lf 15503909063) (lf 936849882931986480) (lf 15503909063) (lf 15503909063)) (lf 16040960235) (lf 3195219)) (node (node (lf 1279072873855746060) (lf 9127100424) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 14027448465) (lf 134153572876356) (lf 14027448465) (lf 14027448465)) (lf 16443662515) (lf 83572547584016))) (node (node (node (lf 2617319431) (lf 113261912113206) (lf 2617319431) (lf 2617319431)) (node (lf 127555698237606) (lf 1098959680723877908) (lf 127555698237606) (lf 127555698237606)) (lf 9224371956382669815962) (lf 2023615)) (node (node (lf 5301723147) (lf 909801897895477256) (lf 5301723147) (lf 5301723147)) (node (lf 135802102669491) (lf 1098992666072973348) (lf 135802102669491) (lf 135802102669491)) (lf 15638241477) (lf 3326251)) (node (node (lf 954846693886673028) (lf 882810542673657912) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 114362498449544) (lf 1044943972181000240) (lf 114362498449544) (lf 114362498449544)) (lf 1957999) (lf 3473761)) (node (node (lf 1564815) (lf 7674674271766769500168) (lf 1564815) (lf 1564815)) (node (lf 120410819158163) (lf 127557308317776) (lf 120410819158163) (lf 120410819158163)) (lf 16712114405) (lf 136349106503696))) (node (node (node (lf 22541129293829) (lf 1785946) (lf 22541129293829) (lf 22541129293829)) (node (lf 26941189349415) (lf 129752305074196) (lf 26941189349415) (lf 26941189349415)) (lf 15034196180) (lf 3187075)) (node (node (lf 26939175837705) (lf 81370236092436) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639129) (lf 1044926379994775590) (lf 12416639129) (lf 12416639129)) (lf 16040911047) (lf 3391803)) (node (node (lf 14429642899) (lf 1062960575552520266) (lf 14429642899) (lf 14429642899)) (node (lf 119860593516682) (lf 1098999263142838320) (lf 119860593516682) (lf 119860593516682)) (lf 16040714415) (lf 3211631)) (node (node (lf 1315106069458231300) (lf 666609713080860684) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 64327135158293) (lf 16577880247) (lf 123155503644696)))) (node (node (node (node (lf 1161938600137375748) (lf 116559507521576) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1035927981128999046) (lf 882782497342357516) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 9003002017000365523092) (lf 9445854497302812360888)) (node (node (lf 6198790635083801870468) (lf 117661971955796) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11216124826914795094032) (lf 114354578391076) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1153045214564843680) (lf 3277077)) (node (node (lf 936836693155233928) (lf 778276) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 14295801989) (lf 8117504234619358806058) (lf 14295801989) (lf 14295801989)) (lf 16712016101) (lf 3293515)) (node (node (lf 720660063086346376) (lf 630578717038575624) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8781650092566125265038) (lf 129754720993336) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9445818464107210014928) (lf 3375485))) (node (node (node (lf 2483200005) (lf 117659421818926) (lf 2483200005) (lf 2483200005)) (node (lf 31338833158153) (lf 9003056020057410568204) (lf 31338833158153) (lf 31338833158153)) (lf 1558297154291458130) (lf 1056863)) (node (node (lf 1155085) (lf 1564767) (lf 1155085) (lf 1155085)) (node (lf 1515669) (lf 1062957271447273508) (lf 1515669) (lf 1515669)) (lf 7315726437) (lf 3195173)) (node (node (lf 1220629) (lf 115461539381296) (lf 1220629) (lf 1220629)) (node (lf 1035945575865442438) (lf 1044936275599491120) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16040943819) (lf 3539285)) (node (node (lf 188431) (lf 7674593206973476683784) (lf 188431) (lf 188431)) (node (lf 15101206673) (lf 9003074065242245660740) (lf 15101206673) (lf 15101206673)) (lf 16846315699) (lf 7822176171160722800656))) (node (node (node (lf 9597689991) (lf 136351656640566) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 107762072190996) (lf 1400875) (lf 1400875)) (lf 6241869909) (lf 2105473)) (node (node (lf 9731956871) (lf 990866691188293640) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418983) (lf 15570108452) (lf 135801968418983) (lf 135801968418983)) (lf 1099008067021611204) (lf 3211569)) (node (node (lf 3691192343) (lf 909834889686761540) (lf 3691192343) (lf 3691192343)) (node (lf 127557309071496) (lf 13959299120) (lf 127557309071496) (lf 127557309071496)) (lf 7584210991) (lf 3162467)) (node (node (lf 270353) (lf 7748515291257270468616) (lf 270353) (lf 270353)) (node (lf 133605092909203) (lf 120960372670546) (lf 133605092909203) (lf 133605092909203)) (lf 2023543) (lf 131951059927056))) (node (node (node (lf 9740061023700435124228) (lf 123159127523406) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328842871013457934) (lf 8707908119275567382548) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 778327) (lf 3252619)) (node (node (lf 82209907356971112272592904) (lf 9932890132) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 136901614297241) (lf 107763280150566) (lf 136901614297241) (lf 136901614297241)) (lf 15503777959) (lf 3350935)) (node (node (lf 7896026202252887867526) (lf 14093639762) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1695823) (lf 115460666966066) (lf 1695823) (lf 1695823)) (lf 62129722695761) (lf 3441009)) (node (node (lf 56628540137479) (lf 7305577262904345001996) (lf 56628540137479) (lf 56628540137479)) (lf 64327135043605) (lf 9150697582724241866934) (lf 116558433779736)))) (node (node (node (node (lf 1138823) (lf 136350717116456) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 101164465455116) (lf 31338833174565) (lf 31338833174565)) (lf 12618104422856248672278) (lf 1153058410180968632)) (node (node (lf 2885804043) (lf 119861129461846) (lf 2885804043) (lf 2885804043)) (node (lf 1378164161762451474) (lf 127550328537124) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 876647) (lf 3473689)) (node (node (lf 5570207763) (lf 129755190755364) (lf 5570207763) (lf 5570207763)) (node (lf 47834057990151) (lf 8560280135584721895466) (lf 47834057990151) (lf 47834057990151)) (lf 16175145129) (lf 3490127)) (node (node (lf 828750302635262088) (lf 8117197971152999383048) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 53331750412305) (lf 114362363281476) (lf 53331750412305) (lf 53331750412305)) (lf 1153054011731804368) (lf 3539325))) (node (node (node (lf 10000343173) (lf 113261375242286) (lf 10000343173) (lf 10000343173)) (node (lf 57728186064937) (lf 7674611227969055965204) (lf 57728186064937) (lf 57728186064937)) (lf 121510733439131) (lf 2105595)) (node (node (lf 9731940491) (lf 74773166325768) (lf 9731940491) (lf 9731940491)) (node (lf 134152768077972) (lf 1098987168514752548) (lf 134152768077972) (lf 134152768077972)) (lf 7852630117) (lf 3326245)) (node (node (lf 10182981044251920580612) (lf 127556167467056) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15638077639) (lf 909834881834975280) (lf 15638077639) (lf 15638077639)) (lf 15772246187) (lf 3359067)) (node (node (lf 1319063) (lf 93467615510536) (lf 1319063) (lf 1319063)) (node (lf 63228026216531) (lf 9003074066341757288518) (lf 63228026216531) (lf 63228026216531)) (lf 8121131123) (lf 100065222246416))) (node (node (node (lf 11208351879) (lf 123157516910646) (lf 11208351879) (lf 11208351879)) (node (lf 15771984011) (lf 108861583835156) (lf 15771984011) (lf 15771984011)) (lf 794717) (lf 8658034801)) (node (node (lf 13892706443) (lf 1098983321566609416) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 1062977062656868388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7047274535) (lf 3162419)) (node (node (lf 3691175943) (lf 1062957277017636932) (lf 3691175943) (lf 3691175943)) (node (lf 1486246157188972619) (lf 14093533232) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 16175194347) (lf 3211625)) (node (node (lf 6509830161) (lf 114358336749576) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970819895442) (lf 127558113624156) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 7986798679) (lf 92369177608216))) (node (node (node (lf 92919001325703) (lf 136353669906516) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403384938639) (lf 891803990382395428) (lf 131403384938639) (lf 131403384938639)) (lf 1827031) (lf 3326211)) (node (node (lf 82209907429036952849055752) (lf 105014769303588) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1116994424628641944) (lf 127554489745446) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 13282196226605860044900) (lf 3227973)) (node (node (lf 31337759285257) (lf 14765514844) (lf 31337759285257) (lf 31337759285257)) (node (lf 114912858300615) (lf 7674737348549831868472) (lf 114912858300615) (lf 114912858300615)) (lf 111225898279995991999184976) (lf 3539313)) (node (node (lf 100617059377319) (lf 8559955859918876213260) (lf 100617059377319) (lf 100617059377319)) (lf 134705007206611) (lf 66528306077753) (lf 136349643374616)))) (node (node (node (node (lf 1089541) (lf 8265123222106065813544) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 111060070252556) (lf 26940786663433) (lf 26940786663433)) (lf 1108007568553951430) (lf 8658002029)) (node (node (lf 11476770955) (lf 131956428636256) (lf 11476770955) (lf 11476770955)) (node (lf 133602945163411) (lf 936849882931986468) (lf 133602945163411) (lf 133602945163411)) (lf 1892581) (lf 3490077)) (node (node (lf 12013707411) (lf 11140849702) (lf 12013707411) (lf 12013707411)) (node (lf 1468229559387742214) (lf 990889780730806320) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 7449976939) (lf 3244369)) (node (node (lf 6241296397) (lf 747672307484622856) (lf 6241296397) (lf 6241296397)) (node (lf 1513262256791076880) (lf 9002956971651933814852) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 7718199347) (lf 3473791))) (node (node (node (lf 13221666949) (lf 8855392014166615818286) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160359) (lf 882786895388868628) (lf 128105521160359) (lf 128105521160359)) (lf 9224371956933029675210) (lf 2056439)) (node (node (lf 1140973579) (lf 828737104602660872) (lf 1140973579) (lf 1140973579)) (node (lf 11437512781245968695318) (lf 13959299108) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 7852564517) (lf 3162411)) (node (node (lf 10268876933) (lf 891817741525762098) (lf 10268876933) (lf 10268876933)) (node (lf 14027366537) (lf 1044942872669356080) (lf 14027366537) (lf 14027366537)) (lf 1639371844329750628) (lf 3318163)) (node (node (lf 1269903) (lf 9127198728) (lf 1269903) (lf 1269903)) (node (lf 120410953392339) (lf 127556905664586) (lf 120410953392339) (lf 120410953392339)) (lf 136905641320661) (lf 116557896908816))) (node (node (node (lf 13356032135) (lf 8265123229802647207990) (lf 13356032135) (lf 13356032135)) (node (lf 15906201741) (lf 8117513229723985657876) (lf 15906201741) (lf 15906201741)) (lf 123160135155924) (lf 17249018081)) (node (node (lf 7600842263877932630150) (lf 12818939916) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136297) (lf 882796790993518630) (lf 66524279136297) (lf 66524279136297)) (lf 16040927463) (lf 3424567)) (node (node (lf 10268893319) (lf 1062958370959122502) (lf 10268893319) (lf 10268893319)) (node (lf 12175328519692063694858) (lf 15838576688) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 16040943823) (lf 3342697)) (node (node (lf 123156108083344) (lf 120955406614536) (lf 123156108083344) (lf 123156108083344)) (node (lf 64327672045651) (lf 134155988795496) (lf 64327672045651) (lf 64327672045651)) (lf 16712130791) (lf 100065759117336))) (node (node (node (lf 92918464454789) (lf 136354475212896) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664227982) (lf 1044926379994693668) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 12987084341976450695200) (lf 3293449)) (node (node (lf 88520417976457) (lf 105015708942372) (lf 88520417976457) (lf 88520417976457)) (node (lf 1564855) (lf 882798990016774186) (lf 1564855) (lf 1564855)) (lf 136905372803303) (lf 3162439)) (node (node (lf 10330428900450345598984) (lf 15570108511) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 131405666967695) (lf 114361557975096) (lf 131405666967695) (lf 131405666967695)) (lf 111225898279994892218925104) (lf 3375481)) (node (node (lf 127005875314855) (lf 828739301008506892) (lf 127005875314855) (lf 127005875314855)) (lf 134704470319253) (lf 13872528070710259417144) (lf 100066832859176))))) (node (node (node (node (node (lf 90119) (lf 131952670539816) (lf 90119) (lf 90119)) (node (lf 819750800968704134) (lf 91268860657676) (lf 819750800968704134) (lf 819750800968704134)) (lf 1098999269653364932) (lf 136905641238713)) (node (node (lf 10268844169) (lf 123159127523406) (lf 10268844169) (lf 10268844169)) (node (lf 62125695639569) (lf 107756703318052) (lf 62125695639569) (lf 62125695639569)) (lf 1153045214564942032) (lf 3375377)) (node (node (lf 7674566190327676371080) (lf 115461539381284) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1459221260487139332) (lf 107763548586026) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 136905372803301) (lf 3162443)) (node (node (lf 101715094446217) (lf 1062977062656868447) (lf 101715094446217) (lf 101715094446217)) (node (lf 8781650092566125297862) (lf 115461069619256) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507057856721) (lf 3539321))) (node (node (node (lf 1409392645) (lf 1425454) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061861) (lf 134149814779916) (lf 31339370061861) (lf 31339370061861)) (lf 1794139) (lf 208914994790492)) (node (node (lf 13624369291) (lf 8265123246295321624660) (lf 13624369291) (lf 13624369291)) (node (lf 1466517) (lf 13153894436) (lf 1466517) (lf 1466517)) (lf 1990891) (lf 3490079)) (node (node (lf 14161240211) (lf 105015708942384) (lf 14161240211) (lf 14161240211)) (node (lf 14430036103) (lf 945857082320945200) (lf 14430036103) (lf 14430036103)) (lf 16846266603) (lf 3277139)) (node (node (lf 270359) (lf 990866690986508296) (lf 270359) (lf 270359)) (node (lf 132506252353743) (lf 8560280149878373056580) (lf 132506252353743) (lf 132506252353743)) (lf 16577880275) (lf 6420223621556246741008))) (node (node (node (lf 4764803079) (lf 116560447045686) (lf 4764803079) (lf 4764803079)) (node (lf 127554691580040) (lf 101165002326036) (lf 127554691580040) (lf 127554691580040)) (lf 1810525) (lf 1958111)) (node (node (lf 5301723143) (lf 945830694914506760) (lf 5301723143) (lf 5301723143)) (node (lf 101717107859607) (lf 990907372917112868) (lf 101717107859607) (lf 101717107859607)) (lf 16443613413) (lf 3359023)) (node (node (lf 1237015) (lf 12819300408) (lf 1237015) (lf 1237015)) (node (lf 1044949476048404616) (lf 13556596784) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 7584211051) (lf 3490145)) (node (node (lf 8191210140627507527822) (lf 101164197019656) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133604958691475) (lf 129756331606096) (lf 133604958691475) (lf 133604958691475)) (lf 16712114389) (lf 113259361976336))) (node (node (node (lf 22541666230281) (lf 1835104) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941189316623) (lf 134150351650836) (lf 26941189316623) (lf 26941189316623)) (lf 1826911) (lf 3195139)) (node (node (lf 44531361882121) (lf 81370236190740) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622839) (lf 7674674288259443916838) (lf 16711622839) (lf 16711622839)) (lf 16040911015) (lf 3440955)) (node (node (lf 12282159239) (lf 1062960569982378058) (lf 12282159239) (lf 12282159239)) (node (lf 128656686538890) (lf 101167015591986) (lf 128656686538890) (lf 128656686538890)) (lf 8855513644349823500462) (lf 3285391)) (node (node (lf 160535408844804) (lf 666609713886167052) (lf 160535408844804) (lf 160535408844804)) (lf 64327672045637) (lf 16577781975) (lf 131951596797976)))) (node (node (node (node (lf 1106053) (lf 117659019165736) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 9395634188) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1098999269653250196) (lf 1153058410315284664)) (node (node (lf 1138699) (lf 119860995244116) (lf 1138699) (lf 1138699)) (node (lf 1369155862660448272) (lf 115454224236580) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 843877) (lf 3326229)) (node (node (lf 936836693155217544) (lf 120952655151140) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 125358554259588) (lf 120957688315946) (lf 125358554259588) (lf 125358554259588)) (lf 15638241449) (lf 3342667)) (node (node (lf 828750302635278484) (lf 6789032397843495747592) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8781650092016033906830) (lf 134152767569976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1153054011731837160) (lf 3391869))) (node (node (node (lf 4630683653) (lf 123156980039726) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999397) (lf 81367081975828) (lf 57728185999397) (lf 57728185999397)) (lf 1558297154291458122) (lf 974959)) (node (node (lf 1140957195) (lf 129755190755423) (lf 1140957195) (lf 1140957195)) (node (lf 2007225) (lf 1098986069003108388) (lf 2007225) (lf 2007225)) (lf 7852597349) (lf 3227941)) (node (node (lf 1677893651) (lf 1564720) (lf 1677893651) (lf 1677893651)) (node (lf 14027382981) (lf 1062950674377408560) (lf 14027382981) (lf 14027382981)) (lf 16040943787) (lf 3359063)) (node (node (lf 778263) (lf 91268592222216) (lf 778263) (lf 778263)) (node (lf 16174948497) (lf 120959567364166) (lf 16174948497) (lf 16174948497)) (lf 16309182643) (lf 8264898028930557345808))) (node (node (node (lf 10134560903) (lf 113261912113206) (lf 10134560903) (lf 10134560903)) (node (lf 1342130966160039946) (lf 8117450179329202356244) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 761947) (lf 1056889)) (node (node (lf 11745239183) (lf 1044940126038065160) (lf 11745239183) (lf 11745239183)) (node (lf 7010591510958326464662) (lf 15838576676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1892455) (lf 3244337)) (node (node (lf 5838675991) (lf 13154902084) (lf 5838675991) (lf 5838675991)) (node (lf 1663051) (lf 990906273405468720) (lf 1663051) (lf 1663051)) (lf 7449927727) (lf 3309923)) (node (node (lf 794657) (lf 107761266884616) (lf 794657) (lf 794657)) (node (lf 133605361344659) (lf 127557442535506) (lf 133605361344659) (lf 133605361344659)) (lf 8121147495) (lf 136349106503696))) (node (node (node (lf 9740061028098481635332) (lf 136353267253326) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11142328842871013425166) (lf 9003056024455457079316) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 778319) (lf 3285391)) (node (node (lf 82209907429028706310520840) (lf 1044940126843371540) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 12416524441) (lf 108862791794726) (lf 12416524441) (lf 12416524441)) (lf 9076870068535266164902) (lf 3547567)) (node (node (lf 1253401) (lf 1044950575089516626) (lf 1253401) (lf 1253401)) (node (lf 44535523139655) (lf 127555295051826) (lf 44535523139655) (lf 44535523139655)) (lf 62129722695729) (lf 3457393)) (node (node (lf 10847144912193109426215) (lf 7674512144379207122956) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 12544308438262509879316) (lf 2039929) (lf 117657945423896)))) (node (node (node (node (lf 1204359) (lf 9150512894450206359592) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 107761535320076) (lf 22542605918217) (lf 22542605918217)) (lf 12618104422856248573974) (lf 16846315739)) (node (node (lf 5033517067) (lf 123159664394326) (lf 5033517067) (lf 5033517067)) (node (lf 12282388627) (lf 129749620228132) (lf 12282388627) (lf 12282388627)) (lf 942183) (lf 3490073)) (node (node (lf 5570453523) (lf 129749620613156) (lf 5570453523) (lf 5570453523)) (node (lf 1468229559387799623) (lf 828760191729549360) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 16712016041) (lf 3539279)) (node (node (lf 14698111123) (lf 666607514057605128) (lf 14698111123) (lf 14698111123)) (node (lf 62127843434513) (lf 8117504248913009967172) (lf 62127843434513) (lf 62127843434513)) (lf 1153054011597586640) (lf 3359103))) (node (node (node (lf 13221568645) (lf 123156980039726) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 93468420816916) (lf 57727649128457) (lf 57727649128457)) (lf 138003542139083) (lf 2105591)) (node (node (lf 9731940485) (lf 860280996443275272) (lf 9731940485) (lf 9731940485)) (node (lf 1499191) (lf 13556596772) (lf 1499191) (lf 1499191)) (lf 7315693637) (lf 3162407)) (node (node (lf 10268876947) (lf 129749620613168) (lf 10268876947) (lf 10268876947)) (node (lf 14027382921) (lf 936856480001851440) (lf 14027382921) (lf 14027382921)) (lf 9224444023324234301610) (lf 3391835)) (node (node (lf 1319055) (lf 828737101985349640) (lf 1319055) (lf 1319055)) (node (lf 50033618214931) (lf 114362765934666) (lf 50033618214931) (lf 50033618214931)) (lf 8121131109) (lf 100065222246416))) (node (node (node (lf 13355835527) (lf 131953610063926) (lf 13355835527) (lf 13355835527)) (node (lf 128654538793098) (lf 114359142055956) (lf 128654538793098) (lf 128654538793098)) (lf 761941) (lf 8658034785)) (node (node (lf 11745222791) (lf 105012755988492) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 1099008059235991588) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7449927719) (lf 3195187)) (node (node (lf 5838659591) (lf 1098986074036666436) (lf 5838659591) (lf 5838659591)) (node (lf 1486237360290619402) (lf 990907372917112880) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16175194343) (lf 3228009)) (node (node (lf 10805780625) (lf 8117504215927661133832) (lf 10805780625) (lf 10805780625)) (node (lf 1089990970954113170) (lf 129757136912476) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 7986798647) (lf 8855193843688383250456))) (node (node (node (lf 10268778631) (lf 123159664394326) (lf 10268778631) (lf 10268778631)) (node (lf 855780147877691534) (lf 936839987327189028) (lf 855780147877691534) (lf 855780147877691534)) (lf 1827023) (lf 3178761)) (node (node (lf 79724190736521) (lf 12818186276) (lf 79724190736521) (lf 79724190736521)) (node (lf 21072592938) (lf 129753513033766) (lf 21072592938) (lf 21072592938)) (lf 108807751488355205487820840) (lf 3260741)) (node (node (lf 84626873552489231146975240) (lf 14764728412) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 131405666967755) (lf 108863999754296) (lf 131405666967755) (lf 131405666967755)) (lf 111225344864161882050265136) (lf 3277173)) (node (node (lf 96218610196615) (lf 8707529812508821061644) (lf 96218610196615) (lf 96218610196615)) (lf 121510330785941) (lf 13872528070710259515496) (lf 8265123213309972791320)))) (node (node (node (node (lf 872488965) (lf 8855446054063609479208) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 114358605185036) (lf 57727649128487) (lf 57727649128487)) (lf 999917328870719638) (lf 7852630109)) (node (node (lf 13624254603) (lf 136354475212896) (lf 13624254603) (lf 13624254603)) (node (lf 133053122240658) (lf 12348489764) (lf 133053122240658) (lf 133053122240658)) (lf 1925349) (lf 3522845)) (node (node (lf 14161191059) (lf 93464864096298) (lf 14161191059) (lf 14161191059)) (node (lf 14430101703) (lf 882806686598234160) (lf 14430101703) (lf 14430101703)) (lf 7315742795) (lf 3293521)) (node (node (lf 156132798791692) (lf 74770012209160) (lf 156132798791692) (lf 156132798791692)) (node (lf 1513271052884099088) (lf 120959433146436) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16577896691) (lf 3506559))) (node (node (node (lf 882786900221427845) (lf 8265123225404600696878) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 128104447402121) (lf 936830091722620948) (lf 128104447402121) (lf 128104447402121)) (lf 8191345281055680184474) (lf 2056431)) (node (node (lf 1140973575) (lf 882810539452432392) (lf 1140973575) (lf 1140973575)) (node (lf 11437512781245968597014) (lf 990906273405468708) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 6778560549) (lf 3195179)) (node (node (lf 117108257235077) (lf 12819251250) (lf 117108257235077) (lf 117108257235077)) (node (lf 15637979273) (lf 1062957271447273520) (lf 15637979273) (lf 15637979273)) (lf 16175177963) (lf 3375457)) (node (node (lf 1564827) (lf 990866690986606600) (lf 1564827) (lf 1564827)) (node (lf 133605092925651) (lf 134153975529546) (lf 133605092925651) (lf 133605092925651)) (lf 16712114419) (lf 117657408552976))) (node (node (node (lf 7305658333200028598407) (lf 1687630) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1941645) (lf 9002956945263654748180) (lf 1941645) (lf 1941645)) (lf 123160135155924) (lf 17248952545)) (node (node (lf 1187857) (lf 9396019212) (lf 1187857) (lf 1187857)) (node (lf 66524279136281) (lf 891803990382477350) (lf 66524279136281) (lf 66524279136281)) (lf 16577798375) (lf 3506487)) (node (node (lf 12282175639) (lf 13557555274) (lf 12282175639) (lf 12282175639)) (node (lf 129207314800843) (lf 16375513136) (lf 129207314800843) (lf 129207314800843)) (lf 16040943791) (lf 3178861)) (node (node (lf 160531382312964) (lf 127552476479496) (lf 160531382312964) (lf 160531382312964)) (node (lf 51132995624981) (lf 134156257230956) (lf 51132995624981) (lf 51132995624981)) (lf 16712130775) (lf 1245208))) (node (node (node (lf 9731907717) (lf 136355548954736) (lf 9731907717) (lf 9731907717)) (node (lf 8781505959233624260750) (lf 93461709930532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 106390194929471084095471648) (lf 3178765)) (node (node (lf 114908697043081) (lf 107764957872164) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564847) (lf 11408900138) (lf 1564847) (lf 1564847)) (lf 16175145191) (lf 3211591)) (node (node (lf 10330428900450345582600) (lf 15839256684) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 131405532717255) (lf 8117504242315940200504) (lf 131405532717255) (lf 131405532717255)) (lf 132507192107241) (lf 3408249)) (node (node (lf 100617059360903) (lf 9395535884) (lf 100617059360903) (lf 100617059360903)) (lf 134705007206597) (lf 13872528070710125199416) (lf 100066832859176))))) (node (node (node (node (node (lf 155655) (lf 136350717116456) (lf 155655) (lf 155655)) (node (lf 1035927981531660455) (lf 93467883945996) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1098999269653364884) (lf 141303956185273)) (node (node (lf 11342585993) (lf 131955220676686) (lf 11342585993) (lf 11342585993)) (node (lf 1369121227842846736) (lf 108856349163556) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 1013431976714698912) (lf 3457297)) (node (node (lf 936828446616682632) (lf 115455096930340) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1459221260487139332) (lf 108863060230186) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 16175145189) (lf 3195211)) (node (node (lf 101715631349897) (lf 1099005865245966440) (lf 101715631349897) (lf 101715631349897)) (node (lf 8191291231262545068174) (lf 120958627840056) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 141303419347153) (lf 3187075))) (node (node (node (lf 2483134469) (lf 113261375242286) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 8560280119092047478796) (lf 26940786647049) (lf 26940786647049)) (lf 51133398278219) (lf 1056887)) (node (node (lf 13624500363) (lf 8855446078252865290324) (lf 13624500363) (lf 13624500363)) (node (lf 2007219) (lf 990899676335603748) (lf 2007219) (lf 2007219)) (lf 133056612319460) (lf 3522847)) (node (node (lf 14161436819) (lf 107764957872176) (lf 14161436819) (lf 14161436819)) (node (lf 15503777927) (lf 12348489776) (lf 15503777927) (lf 15503777927)) (lf 15906726091) (lf 3293523)) (node (node (lf 270351) (lf 1044909887320260616) (lf 270351) (lf 270351)) (node (lf 132505178595473) (lf 9003002007648207601732) (lf 132505178595473) (lf 132505178595473)) (lf 16577880243) (lf 92368640737296))) (node (node (node (lf 4764852231) (lf 123157516910646) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962468488) (lf 7674728321559367811092) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 6510321755) (lf 1958079)) (node (node (lf 5301985295) (lf 12818907144) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 1098993765584617508) (lf 135802102669479) (lf 135802102669479)) (lf 15906676933) (lf 3440943)) (node (node (lf 1677910035) (lf 14966784056) (lf 1677910035) (lf 1677910035)) (node (lf 127556637982856) (lf 1044946171204288560) (lf 127556637982856) (lf 127556637982856)) (lf 7584211047) (lf 3514795)) (node (node (lf 1318945) (lf 8117396129536604045320) (lf 1318945) (lf 1318945)) (node (lf 133605361377491) (lf 134154378182736) (lf 133605361377491) (lf 133605361377491)) (lf 16443547861) (lf 116557896908816))) (node (node (node (lf 79790579942186610048679940) (lf 1966192) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 61026184060967) (lf 8560280123490093989908) (lf 61026184060967) (lf 61026184060967)) (lf 794719) (lf 3219847)) (node (node (lf 44533509398541) (lf 882810540257738772) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107875993) (lf 101166210285606) (lf 101717107875993) (lf 101717107875993)) (lf 16577781959) (lf 3506491)) (node (node (lf 14429642887) (lf 13960208464) (lf 14429642887) (lf 14429642887)) (node (lf 128657491845258) (lf 107764085456946) (lf 128657491845258) (lf 128657491845258)) (lf 1974385) (lf 3375473)) (node (node (lf 1368103) (lf 6567707499954620760076) (lf 1368103) (lf 1368103)) (lf 51132995510293) (lf 16577781943) (lf 136349643374616)))) (node (node (node (node (lf 1138821) (lf 123156577386536) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 990868890009862156) (lf 1384489) (lf 1384489)) (lf 12618104422856248672326) (lf 1121531563521933496)) (node (node (lf 2885787659) (lf 123159530176596) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 393252) (lf 1466419) (lf 1466419)) (lf 876645) (lf 3375385)) (node (node (lf 1204243) (lf 127556167467044) (lf 1204243) (lf 1204243)) (node (lf 1630279) (lf 127554758180906) (lf 1630279) (lf 1630279)) (lf 16712081641) (lf 3359055)) (node (node (lf 828746454143238280) (lf 7231754255613330292744) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1712209) (lf 8707908139066776682552) (lf 1712209) (lf 1712209)) (lf 1085498367919587536) (lf 3416479))) (node (node (node (lf 4630814725) (lf 131953073193006) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 9932406804) (lf 57727112224777) (lf 57727112224777)) (lf 121510733439179) (lf 974943)) (node (node (lf 1140957189) (lf 666607518017028104) (lf 1140957189) (lf 1140957189)) (node (lf 16443187349) (lf 13288128548) (lf 16443187349) (lf 16443187349)) (lf 7047258181) (lf 3260709)) (node (node (lf 1677893637) (lf 778288) (lf 1677893637) (lf 1677893637)) (node (lf 15637995717) (lf 1098979471933243440) (lf 15637995717) (lf 15637995717)) (lf 16846250187) (lf 3408215)) (node (node (lf 1288081172622131214) (lf 8117315064743311228936) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 1080987069898670224) (lf 127556637229126) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 9224480056519836713138) (lf 95667175669776))) (node (node (node (lf 11208302727) (lf 116560447045686) (lf 11208302727) (lf 11208302727)) (node (lf 11745452171) (lf 8560172037099036901396) (lf 11745452171) (lf 11745452171)) (lf 6510321749) (lf 1056881)) (node (node (lf 13892722831) (lf 1062954524547579912) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 16375513124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449944167) (lf 3309873)) (node (node (lf 3691175955) (lf 13154115652) (lf 3691175955) (lf 3691175955)) (node (lf 58829979639883) (lf 1044949469739221040) (lf 58829979639883) (lf 58829979639883)) (lf 7449731119) (lf 3342691)) (node (node (lf 2214797329) (lf 8117450172732132589576) (lf 2214797329) (lf 2214797329)) (node (lf 981902380739747986) (lf 134154512400466) (lf 981902380739747986) (lf 981902380739747986)) (lf 8121147479) (lf 8265123208911926280208))) (node (node (node (lf 84122371432583) (lf 119860995244116) (lf 84122371432583) (lf 84122371432583)) (node (lf 96218744414351) (lf 91262686642212) (lf 96218744414351) (lf 96218744414351)) (lf 1843423) (lf 3293443)) (node (node (lf 82209907429036952849072140) (lf 1062954525352886292) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 114360350015526) (lf 16711622825) (lf 16711622825)) (lf 1908841) (lf 3178821)) (node (node (lf 31337759301653) (lf 1062964973599031378) (lf 31337759301653) (lf 31337759301653)) (node (lf 100949364644900102929465358) (lf 8707908135768241799218) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129722499121) (lf 3482023)) (node (node (lf 10847144907794660253702) (lf 81373255860236) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 12544308438262509764628) (lf 66528440393785) (lf 123155503644696)))) (node (node (node (node (lf 1204363) (lf 8265096200508301541416) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 8117450174931155845132) (lf 57727112241189) (lf 57727112241189)) (lf 135804116164807) (lf 16846250203)) (node (node (lf 9597722763) (lf 123159932829786) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 134148203610148) (lf 16308953267) (lf 16308953267)) (lf 942187) (lf 3391773)) (node (node (lf 10134659219) (lf 134153237332004) (lf 10134659219) (lf 10134659219)) (node (lf 1468220762757849094) (lf 882803388063301680) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 9150666052579048063144) (lf 3178833)) (node (node (lf 14698111115) (lf 81372987424776) (lf 14698111115) (lf 14698111115)) (node (lf 62128917192721) (lf 115461874925636) (lf 62128917192721) (lf 62128917192721)) (lf 7852679251) (lf 3383707))) (node (node (node (lf 10000375941) (lf 131953073193006) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999369) (lf 8560054943508725055508) (lf 57728185999369) (lf 57728185999369)) (lf 138003407855819) (lf 2105583)) (node (node (lf 79174300680324) (lf 860285394489851912) (lf 79174300680324) (lf 79174300680324)) (node (lf 31339772796967) (lf 1044946171204288548) (lf 31339772796967) (lf 31339772796967)) (lf 7315693605) (lf 3211559)) (node (node (lf 117108257235091) (lf 134153237332016) (lf 117108257235091) (lf 117108257235091)) (node (lf 15637995657) (lf 13153894448) (lf 15637995657) (lf 15637995657)) (lf 1941613) (lf 3473755)) (node (node (lf 1564833) (lf 882780298319101960) (lf 1564833) (lf 1564833)) (node (lf 12470512453668972429395) (lf 8117504252211544850506) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 8121131093) (lf 1179664))) (node (node (node (lf 11208417415) (lf 136351656640566) (lf 11208417415) (lf 11208417415)) (node (lf 1400973) (lf 8117504222524730900500) (lf 1400973) (lf 1400973)) (lf 123709890978005) (lf 8657969249)) (node (node (lf 13892706439) (lf 76972189581324) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 765703199339659302) (lf 1515577) (lf 1515577)) (lf 7986798631) (lf 3359031)) (node (node (lf 5838921751) (lf 13289119814) (lf 5838921751) (lf 5838921751)) (node (lf 1486246156383641610) (lf 14764703792) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 16175194319) (lf 3260777)) (node (node (lf 15100813465) (lf 8117513223126915891208) (lf 15100813465) (lf 15100813465)) (node (lf 1744981) (lf 134155183489116) (lf 1744981) (lf 1744981)) (lf 7986667575) (lf 95667712540696))) (node (node (node (lf 11342520455) (lf 131955757547606) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664260774) (lf 11140382756) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1843297) (lf 3211529)) (node (node (lf 114908697059469) (lf 6375735332) (lf 114908697059469) (lf 114908697059469)) (node (lf 2572338) (lf 134151559610406) (lf 2572338) (lf 2572338)) (lf 13282160193960349040680) (lf 3293509)) (node (node (lf 10330320810210796666888) (lf 14967079004) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 114912858300559) (lf 111063023042616) (lf 114912858300559) (lf 114912858300559)) (lf 111225898279995991998988336) (lf 3309941)) (node (node (lf 127005338443943) (lf 9002677717688710758412) (lf 127005338443943) (lf 127005338443943)) (lf 134704470319301) (lf 13872528070710259515448) (lf 95668786282536)))) (node (node (node (node (lf 1409359877) (lf 9150593959243499175976) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 8117504218126684389388) (lf 31338833174537) (lf 31338833174537)) (lf 1108007568553951382) (lf 1711438234930479196)) (node (node (lf 11476787339) (lf 136355548954736) (lf 11476787339) (lf 11476787339)) (node (lf 1515699) (lf 990893079265738788) (lf 1515699) (lf 1515699)) (lf 1990885) (lf 3359007)) (node (node (lf 12013723795) (lf 882810541734133802) (lf 12013723795) (lf 12013723795)) (node (lf 15503843527) (lf 891813885987192880) (lf 15503843527) (lf 15503843527)) (lf 7315742763) (lf 3342673)) (node (node (lf 156136825421844) (lf 828737101985251336) (lf 156136825421844) (lf 156136825421844)) (node (lf 15101206735) (lf 127556503011396) (lf 15101206735) (lf 15101206735)) (lf 16846332147) (lf 3539327))) (node (node (node (lf 1105927) (lf 8855446057362144362542) (lf 1105927) (lf 1105927)) (node (lf 128105521160329) (lf 9932505108) (lf 128105521160329) (lf 128105521160329)) (lf 9224371956933029675162) (lf 2056383)) (node (node (lf 3154255887) (lf 891817738707189768) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 1044949469739221028) (lf 101717107957927) (lf 101717107957927)) (lf 15906709733) (lf 3260715)) (node (node (lf 14295441557) (lf 1044940128856637490) (lf 14295441557) (lf 14295441557)) (node (lf 15638077577) (lf 1098986069003108400) (lf 15638077577) (lf 15638077577)) (lf 16175177957) (lf 3408225)) (node (node (lf 1237135) (lf 1044909887320358920) (lf 1237135) (lf 1237135)) (node (lf 118211795902611) (lf 9003056054142271029322) (lf 118211795902611) (lf 118211795902611)) (lf 16443662549) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 1736788) (lf 1122313) (lf 1122313)) (node (lf 15839084684) (lf 120956211920916) (lf 15839084684) (lf 15839084684)) (lf 15034196186) (lf 141303889133792)) (node (node (lf 26939175854093) (lf 1062926485121916940) (lf 26939175854093) (lf 26939175854093)) (node (lf 66524279021593) (lf 11140464678) (lf 66524279021593) (lf 66524279021593)) (lf 15638257863) (lf 3522871)) (node (node (lf 14429659287) (lf 13556768842) (lf 14429659287) (lf 14429659287)) (node (lf 120410416439435) (lf 1044956066809086000) (lf 120410416439435) (lf 120410416439435)) (lf 16040911055) (lf 3244397)) (node (node (lf 160535408869413) (lf 129751499767816) (lf 160535408869413) (lf 160535408869413)) (node (lf 64327135158341) (lf 9003056064037875679324) (lf 64327135158341) (lf 64327135158341)) (lf 16712130743) (lf 113259898847256))) (node (node (node (lf 10268778629) (lf 116562057658446) (lf 10268778629) (lf 10268778629)) (node (lf 26941189333009) (lf 11408850980) (lf 26941189333009) (lf 26941189333009)) (lf 12987084341976450596896) (lf 3244301)) (node (node (lf 114909770817677) (lf 108864469516324) (lf 114909770817677) (lf 114909770817677)) (node (lf 1613893) (lf 1044928579018031146) (lf 1613893) (lf 1613893)) (lf 16712016103) (lf 3260743)) (node (node (lf 84122774184073) (lf 15838576735) (lf 84122774184073) (lf 84122774184073)) (node (lf 113813078204559) (lf 8560226100085774745656) (lf 113813078204559) (lf 113813078204559)) (lf 132507192107217) (lf 3424633)) (node (node (lf 127005875364007) (lf 1044912086343516172) (lf 127005875364007) (lf 127005875364007)) (lf 121510330671253) (lf 136905775554793) (lf 1376296))))) (node (node (node (node (node (lf 155659) (lf 113260972589096) (lf 155659) (lf 155659)) (node (lf 1035923583082487942) (lf 828739301008605196) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1098995421161226388) (lf 1153058410315284712)) (node (node (lf 11342651529) (lf 136353267253326) (lf 11342651529) (lf 11342651529)) (node (lf 1369155862660497448) (lf 111055640854564) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 1153045214564941984) (lf 3522833)) (node (node (lf 936836693155233932) (lf 1564708) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 15369674949) (lf 114360618450986) (lf 15369674949) (lf 15369674949)) (lf 132506789388457) (lf 3244363)) (node (node (lf 6789122479188201341064) (lf 5460866824533992112136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8781650092566125297806) (lf 127555697705016) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141303419314385) (lf 3219847))) (node (node (node (lf 4630618117) (lf 116559910174766) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128485) (lf 9003001976861882023948) (lf 57727649128485) (lf 57727649128485)) (lf 12765570287955625001034) (lf 1056879)) (node (node (lf 7453250302387237781643) (lf 9150593986731289870426) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443138197) (lf 1044942872669356068) (lf 16443138197) (lf 16443138197)) (lf 1876069) (lf 3178789)) (node (node (lf 7748434236364146507923) (lf 114362027737136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 127008023109831) (lf 990893079265738800) (lf 127008023109831) (lf 127008023109831)) (lf 15906726059) (lf 3342675)) (node (node (lf 778273) (lf 6789149491433807593480) (lf 778273) (lf 778273)) (node (lf 16175079633) (lf 9003056050843736145988) (lf 16175079633) (lf 16175079633)) (lf 16846315731) (lf 92368640737296))) (node (node (node (lf 4765048839) (lf 131953610063926) (lf 4765048839) (lf 4765048839)) (node (lf 127555698237576) (lf 7748515297854340235284) (lf 127555698237576) (lf 127555698237576)) (lf 6510321755) (lf 9445859000902036996286)) (node (node (lf 9731956875) (lf 9127583752) (lf 9731956875) (lf 9731956875)) (node (lf 100617327796375) (lf 14764703780) (lf 100617327796375) (lf 100617327796375)) (lf 16443547845) (lf 3522863)) (node (node (lf 1677910023) (lf 891820491177246788) (lf 1677910023) (lf 1677910023)) (node (lf 127557309087880) (lf 945870276460675120) (lf 127557309087880) (lf 127557309087880)) (lf 7584211023) (lf 3539297)) (node (node (lf 270361) (lf 8560117987306438590472) (lf 270361) (lf 270361)) (node (lf 120410953375891) (lf 9003002014245277368400) (lf 120410953375891) (lf 120410953375891)) (lf 1117027414004498644) (lf 123154966773776))) (node (node (node (lf 9739988966106397196292) (lf 2031736) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 61026049777679) (lf 9003001981259928535060) (lf 61026049777679) (lf 61026049777679)) (lf 778331) (lf 3227907)) (node (node (lf 44533509398537) (lf 12819005460) (lf 44533509398537) (lf 44533509398537)) (node (lf 136901614297257) (lf 8560118003799113007142) (lf 136901614297257) (lf 136901614297257)) (lf 16577781927) (lf 3522875)) (node (node (lf 14429905047) (lf 14094426194) (lf 14429905047) (lf 14429905047)) (node (lf 1053962173398212746) (lf 8560226096787239862322) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 62129856946281) (lf 3408241)) (node (node (lf 30239724216359) (lf 7231790286609372577804) (lf 30239724216359) (lf 30239724216359)) (lf 64327672045589) (lf 16577650871) (lf 113259898847256)))) (node (node (node (node (lf 1204357) (lf 131952670539816) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 7674674273965792755724) (lf 26940786663461) (lf 26940786663461)) (lf 12617996332616565440534) (lf 1153058410315186360)) (node (node (lf 5033271307) (lf 131955623329876) (lf 5033271307) (lf 5033271307)) (node (lf 7717937171) (lf 120952453464100) (lf 7717937171) (lf 7717937171)) (lf 942181) (lf 3424537)) (node (node (lf 3422724115) (lf 127550328922148) (lf 3422724115) (lf 3422724115)) (node (lf 56630687948871) (lf 134151828045866) (lf 56630687948871) (lf 56630687948871)) (lf 136905372803241) (lf 3457359)) (node (node (lf 828750302635278472) (lf 76974940848136) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 62128917192783) (lf 111063828348996) (lf 62128917192783) (lf 62128917192783)) (lf 1153054011731837136) (lf 3441021))) (node (node (node (lf 9463472261) (lf 136351119769646) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061833) (lf 91269397528596) (lf 31339370061833) (lf 31339370061833)) (lf 138003542139091) (lf 1720445434319454302)) (node (node (lf 1206973497100812292) (lf 105012487553032) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 2007189) (lf 1044943972181000228) (lf 2007189) (lf 2007189)) (lf 7047258149) (lf 3309861)) (node (node (lf 5704458261) (lf 120952655151152) (lf 5704458261) (lf 5704458261)) (node (lf 13356277897) (lf 891820483057057840) (lf 13356277897) (lf 13356277897)) (lf 16846250155) (lf 3424599)) (node (node (lf 1319067) (lf 8560036922513145774088) (lf 1319067) (lf 1319067)) (node (lf 1728595) (lf 129755660517446) (lf 1728595) (lf 1728595)) (lf 2007157) (lf 95667175669776))) (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (node (lf 15772016811) (lf 9002893894868871446548) (lf 15772016811) (lf 15772016811)) (lf 6510321749) (lf 1056865)) (node (node (lf 11745222795) (lf 1062924286098661384) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 1098999263142838308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7047274567) (lf 3326257)) (node (node (lf 5838659603) (lf 1044942878508122180) (lf 5838659603) (lf 5838659603)) (node (lf 50033081278475) (lf 1098992666072973360) (lf 50033081278475) (lf 50033081278475)) (lf 110620845065368920025317422) (lf 3178857)) (node (node (lf 6509830169) (lf 9002893888271801679880) (lf 6509830169) (lf 6509830169)) (node (lf 1089988771796639890) (lf 9003002015344788996178) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 8121147447) (lf 92369177608216))) (node (node (node (lf 9731907719) (lf 131955623329876) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971431) (lf 828753594659684388) (lf 131403384971431) (lf 131403384971431)) (lf 1827035) (lf 3318163)) (node (node (lf 82209907429036952849072136) (lf 1062930883168428052) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622809) (lf 120957419880486) (lf 16711622809) (lf 16711622809)) (lf 66528037642281) (lf 3195205)) (node (node (lf 31338296188949) (lf 1062964968028889170) (lf 31338296188949) (lf 31338296188949)) (node (lf 100949364644900102929432590) (lf 107764488110136) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129454063665) (lf 3506545)) (node (node (lf 10847144912192706764806) (lf 8117234002149041668108) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 121510330785989) (lf 70926621122617) (lf 131951596797976)))) (node (node (node (node (lf 80273610948740) (lf 8855392010868080934952) (lf 80273610948740) (lf 80273610948740)) (node (lf 31339370061863) (lf 8707754992490189996044) (lf 31339370061863) (lf 31339370061863)) (lf 118211661586583) (lf 138004951548122)) (node (node (lf 10403029131) (lf 131956025983066) (lf 10403029131) (lf 10403029131)) (node (lf 16308920467) (lf 11945787428) (lf 16308920467) (lf 16308920467)) (lf 1594336947366314084) (lf 3440925)) (node (node (lf 10403094675) (lf 12819152934) (lf 10403094675) (lf 10403094675)) (node (lf 1468229558850871302) (lf 11945787440) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 1925227) (lf 3211601)) (node (node (lf 119857170497674) (lf 8117233999950018412552) (lf 119857170497674) (lf 119857170497674)) (node (lf 1513271053890756686) (lf 8117513256112264724548) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 7852679219) (lf 3408255))) (node (node (node (lf 13221601413) (lf 9150512897748741242926) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 828743699055116308) (lf 101716168335497) (lf 101716168335497)) (lf 120410684874907) (lf 2105535)) (node (node (lf 1171471) (lf 860288693024784392) (lf 1171471) (lf 1171471)) (node (lf 65424767508531) (lf 1098989367538040868) (lf 65424767508531) (lf 65424767508531)) (lf 7852564549) (lf 3309863)) (node (node (lf 14295408787) (lf 882810542271004722) (lf 14295408787) (lf 14295408787)) (node (lf 15638077637) (lf 990899676335603760) (lf 15638077637) (lf 15638077637)) (lf 7584194661) (lf 3490139)) (node (node (lf 1269911) (lf 936823494652854280) (lf 1269911) (lf 1269911)) (node (lf 12470512453668838203410) (lf 120959835799626) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 13724918087124272316500) (lf 113259361976336))) (node (node (node (lf 13355901063) (lf 8855401025763917086774) (lf 13355901063) (lf 13355901063)) (node (lf 1941675) (lf 115458653700116) (lf 1941675) (lf 1941675)) (lf 123160135155924) (lf 17249018097)) (node (node (lf 13892968591) (lf 882810539720867852) (lf 13892968591) (lf 13892968591)) (node (lf 31339772715033) (lf 828753594659766310) (lf 31339772715033) (lf 31339772715033)) (lf 6912794663) (lf 3408183)) (node (node (lf 10268893331) (lf 13288333382) (lf 10268893331) (lf 10268893331)) (node (lf 1486246157188947978) (lf 15570108464) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 16175194287) (lf 3309929)) (node (node (lf 15100813457) (lf 9002956938666584981512) (lf 15100813457) (lf 15100813457)) (node (lf 51132995625029) (lf 129757942218856) (lf 51132995625029) (lf 51132995625029)) (lf 16712130803) (lf 7600842268271616311320))) (node (node (node (lf 84122371432581) (lf 131956428636256) (lf 84122371432581) (lf 84122371432581)) (node (lf 1071961176664260750) (lf 990883183660941348) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 12986944728738600452128) (lf 3227913)) (node (node (lf 114908697059465) (lf 105015306240036) (lf 114908697059465) (lf 114908697059465)) (node (lf 2572330) (lf 828755793683021866) (lf 2572330) (lf 2572330)) (lf 13282196222757368004648) (lf 3342661)) (node (node (lf 10330428900450345598996) (lf 15570821224) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 114912858267791) (lf 7748569360841078079544) (lf 114912858267791) (lf 114912858267791)) (lf 111225898279995991730552880) (lf 3252619)) (node (node (lf 100616656707719) (lf 76969035464716) (lf 100616656707719) (lf 100616656707719)) (lf 117112149942421) (lf 13872496543863466164280) (lf 9150368779262130241576)))) (node (node (node (node (lf 2483101701) (lf 100067235512366) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 120955675049996) (lf 57728185999399) (lf 57728185999399)) (lf 1108007568553853078) (lf 208915800162396)) (node (node (lf 13624270987) (lf 8265105228598277226574) (lf 13624270987) (lf 13624270987)) (node (lf 12416606357) (lf 1044936275599491108) (lf 12416606357) (lf 12416606357)) (lf 1925351) (lf 3408159)) (node (node (lf 14161207443) (lf 12819185706) (lf 14161207443) (lf 14161207443)) (node (lf 13893165191) (lf 909828284765110320) (lf 13893165191) (lf 13893165191)) (lf 7181262891) (lf 3162451)) (node (node (lf 156136825421836) (lf 936823494652755976) (lf 156136825421836) (lf 156136825421836)) (node (lf 16174948559) (lf 129755526299716) (lf 16174948559) (lf 16174948559)) (lf 16443662547) (lf 83572547584016))) (node (node (node (lf 1006706695) (lf 1490998) (lf 1006706695) (lf 1006706695)) (node (lf 101166412513416) (lf 990873288056373268) (lf 101166412513416) (lf 101166412513416)) (lf 9224371956933029609626) (lf 2023663)) (node (node (lf 5301739535) (lf 909832137216704520) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957911) (lf 1062963868517138468) (lf 101717107957911) (lf 101717107957911)) (lf 16443580645) (lf 3309867)) (node (node (lf 14295408773) (lf 1062954527366152242) (lf 14295408773) (lf 14295408773)) (node (lf 127557309087940) (lf 13288128560) (lf 127557309087940) (lf 127557309087940)) (lf 131957302051044) (lf 3440993)) (node (node (lf 1564823) (lf 7231952413996934955016) (lf 1564823) (lf 1564823)) (node (lf 133605361361107) (lf 120960238452816) (lf 133605361361107) (lf 133605361361107)) (lf 136905641205973) (lf 131951059927056))) (node (node (node (lf 13745036271621) (lf 1753174) (lf 13745036271621) (lf 13745036271621)) (node (lf 1433647) (lf 127553281785876) (lf 1433647) (lf 1433647)) (lf 14832845012) (lf 3162371)) (node (node (lf 44531361898509) (lf 105013292859412) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639145) (lf 990883183661023270) (lf 12416639145) (lf 12416639145)) (lf 15638257831) (lf 3359035)) (node (node (lf 12282159251) (lf 1044946171204460618) (lf 12282159251) (lf 12282159251)) (node (lf 128657491869899) (lf 1062970465587003440) (lf 128657491869899) (lf 128657491869899)) (lf 16040911023) (lf 3342701)) (node (node (lf 1315106069458231300) (lf 9003001974662858768392) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 46734814781461) (lf 9003074085033454960744) (lf 46734814781461) (lf 46734814781461)) (lf 16577880279) (lf 116558433779736))) (node (node (node (lf 11342520453) (lf 117661569302606) (lf 11342520453) (lf 11342520453)) (node (lf 62125695688745) (lf 97859890708516) (lf 62125695688745) (lf 62125695688745)) (lf 141302345474257) (lf 3293453)) (node (node (lf 114909770817673) (lf 111063492804644) (lf 114909770817673) (lf 114909770817673)) (node (lf 178127595274309) (lf 7674674290458467172394) (lf 178127595274309) (lf 178127595274309)) (lf 136904835915945) (lf 3293511)) (node (node (lf 101715094462601) (lf 16376127604) (lf 101715094462601) (lf 101715094462601)) (node (lf 131405532717199) (lf 8707800052675719594040) (lf 131405532717199) (lf 131405532717199)) (lf 132507192074449) (lf 3449251)) (node (node (lf 127005338427527) (lf 1098955282677268492) (lf 127005338427527) (lf 127005338427527)) (lf 134705007206549) (lf 136905775456441) (lf 116559507521576))))))
set_option maxRecDepth 524288 in
private def p23982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30da62dc229150531662ff86050c8d2ea6049824a8da30934127836482171e143684105821606cc0824aa984fe1eb20c8c191097212d45d44191955212c4555418d831a06c40c84c57827a102a62ac12507a5314e33786ee98a300841804c4f80a6035c1944c4d802e2fb414c82ce9893026c1b047c3872a0e3c3e14c438f2a1b0a620c73d0d2b1e3434a4c3f82ba063a61ec5771877300c3864c378196042261ac5290ac530ce04d8362985f14b41af8613094930a62a4827f0aed0e1e23980d7070d309604d836497f3184c1df843c970b032c08247438e8a1d0a5b1c2d7107d078625781e08633135c02383188ebb074c0c7475184261c0e0ef86f980d219d6354866f8f0e19d2330c5570b1d0a262538289170e130454d8b6f005a078c1448b87097e2e2c357866f0dea1a9c330870309822dbc25e8b891866284454d802d094e12741828c4907aa0f745c28b8316ea0f4428d842306ae024c62146698a362dd2332c0fb01690a2614489c3153608b437c84a70ea213145c481df0d5619a43ae866516ea146c3598b248ea30a244e18a9b045a1be425381e10512270c5b786f9094e1846357866f0dea0c02306c6110c66183237cc01f153519965b182891386129c24d8bf916de131454d8b89045a0d8c0ef86a70cc21be43328c3716f119962b484a70d521aac33286690ea21d7427a84910a71308662286aa97f330fc5c58b630512270c5fc86ed0cc21be417e84ed09360d8c61b8348970b0fa41f183dd14862e145c1811b185d2fe6253849b06060f8c1ee8c3506c92d8e61f8b8b094e2d8c5b78c210512270c04d8a110036129c37a866f0d5e2a6c11681de96c70a244e1809b1422006c0528b010116005461f8b8b094e131454d8b89045a14740ef86a70d56198433487490cfa2d8c5bc861b170a2fe45c18595092e133c1958b7297f312741f78c2c96c7006c07180ae851330a45b784c517122d8c1448c2916de13145c48c3f171630942ca8b83092a022c00a84a7093a0c1c19c83d116f2108c2b4835717f214e2614c2fd185230fc27684c8985f12741ea83dd185d30966128c29171130e611381de9853129c61f8b8b051213145b78c210dea19bc3578a9b188230ea610c30105fe009c1ea8a11012e3082612c535187e13b425384c916c6146c19c832f16f22dcc2b484cf0a72125c3ad87850e912d8e1448b75013628440528b010a3a129c61486ab0cd22c943ae86b38ad614e2144cc3f1716309454d8c3d16de00cc00b86b318720a22359c5950b2e2e0c0928b6285132a6c3598a430052129c0f086a70cc21d2461e8b6f098a2e241448c5116010a2612a8a9b187a2dbc2628b8914221acc5218029094e078435486650d92126c592856b18aa0a2412f82528d67309454d8c3d16de00cc00b84c51712129c24d8943128a31340ee86a90cca1b246298b0104a61acc572826d18ae045450880f901691ace24d8a9b187a2dbc2538c4d03ba1a9c3308c531602094c12f86b309a207b40238c4e98af097c592856b05123156072833916f1314e54d8c3f1716309461e8b6f0066005c08c8b630b2e129c2628b89189a077435386610e92314628e8497099e313e1978b72989b30e454d4c4b8a3614e261eca9b005a30fc5c584a7189600c45218c3d183d312e54d802d184a30fc5c584a7002e30f4624cc1f060a290c1ee811b1705311e28e8538988709545804c41898a2a6c0168b6e984b31040268ae5094e2a6c10a802d16de13145c48c2503b931066208c43153531163bb875c9887013457284a7042a0782620ca9b0d5e19bc37a84a7184a2e24262830116dd30960268ae5042a129c35486650ea2013c5b984cf184a13d261fca9b098e2dbc01684a706022a6c2638b6f005a129c61ec6f50cde1abc61dc1df1873089c5924c3786d20dc45b984cf00860c5a61acb85085a2e0a619ca9b004a2e2c25381e3094e127435386af0cc219bc38186f5060a307c1ea83e307ba290c5c28b8302360f44211842d16ea023c28d83569863179c0b382ce985f2e0c616c42d07a130ae38187850dd930a654d8c27804a078a612c56b1649308e01384bb03bd308660f8a43002a00344a189450602009c0108a11138602540a0817d830205f40e14c1f896e00ac1f48304983b16042bd8646983712e40f14c198bce059c20e46898d5a1d8c34446018bfa18043234c17829617340bc85f9182b1a4c3a28780982715542c74c118aae09e2607c1490b9e0aec2fc86d50f2a1de2606c46d0911164e02a82088b1b163431a8592822f14c40528362822b045c08a81c297f72fec35943878ac20e1a605c2fb04ed302623985610715301e2398386980b1adc37fc7390dfd300e3ca876498031e143814bff8cc21be25fec4d103d92fee3c2874e8d731e1435c46d38da61c12391c51d049519ae33587228e13133c18b46fb8cca1d42369c6650df51ad635a87870da51afe38486be97f31c0c3c2875a97ef1e1c35a4401898e1004185427385f609ca384c66f0e111aee35a87870d752fd63c286b297e703c45f8c7410d0b1db43424bef82c2059400b4bed82c6057c00b4beb82b2055c00b4be980b208225f3c6df0f2a1e225c6c56f0ada2e325f2c05100aa070a5f1c2e502b606325f0c0370615261e5f089870036007c4f0498797c2264c012898697c3007401180291311) (q (ReplayFast.packedGroup 6 0x33040bd475f8d021d7a69cc5df0c8d0db62a6836c9a6f16943234d3589ee34ce37d86a88e871d0c23e4d318cbe1a9c0f14d2f8392152c696c45108ed30a63a0876b0d0a1cec6218283017a15246148c7d044203ba695c7110e9515e605b857899bf337c2ba4d2988fa33040bc4d2780ba07941214d258d621bda691cbf108f9348662186829a3f06f40c34d1d80f202cc0824d1b97da0b4268cc0850209345e062836e9a2b0e342414d138a221642688c25b0209343e29e84a49a1b02cc05880168eb7110421f83b908c1174e2ea81550825152e228864f0396119439d873d0dbe1a543b982f705ea06740cf86210c3e1e1c046851d0b2e043c29c875b0d72042c24b824b0522174c2a5874881030204685c1d3020134260ad82ce99cb151c672403584ba00d405a4d0781920422682c6210f231a6c3c84d0384a60972680c24904b933fe0d981bd031133f60ad82d099f701341034cf9866a0422666cccd08f533de26f820699eb151c1b64cf3889610aa678c12f033933be18d83890c4f18fc20f457985ee092460545738af2189c2b94ced8196302a675cc41033d33a60658cd899cf056c0c54ce5817e0db2671c3a919c3075c6064cdf99b611f266ec5470aed336e3a1876e99b3155c6054cd78ac2302a66ac54d04d51dc607787710aed334e33586f299a306f40c74ccf998a333631087730e79332e6328cc997e203ba655c6710e7531e6024804b0385313633686a2987312f428a4bf3872a2fcc6324c1b835a1d2a3b8c6870ee1303e2aa8388975300440444775896e1dd2554c5550b111fe618d841e8f3b02fc077479b950612dc54a47998c9e1e5e2288cc48f2b033c1394793875616323c6c55704e91b9e37387468f17092417b47878c3e12c4310427185f609c23c2c2f918991dfe17d8c788ea3007c3a844798ca611e23bbc2db181d1db62378caa85af1fe416b474585062aa239cc51f17511cde0148c1a8dd712bc61c447b88ca11ea213c467084d10ae233842a86db11ac1b646a18dd61a82373c6eb0dcd1b7637586dc8d8f1bac36346878dd61a1a0d6c74503591a663a286988e231d1438846e98e8a1cda349c7450d25002637480088d9f1ba436746b18dd21ac2340c6e90d0119b639c866c8e371ce438d467f8e7219fa392c7390e491dae3b6876a8e1f1db4387472f8efe1cba3b9c78d0f151cce3c687328dc31e3437047498f2a1d22338c7950ce11cc63ca87308e571e54395470d8f2a1c3236fc7950dbd1b563ca86d48ec71d8c3b947198eee1c62383c7770e0d1b2e3bb86ca8cfb1ddc33e454f8f0e153a38bc7870e2d1b263c386c8892f1e1424b465f8f0a197a38fc7850e3d18be3cc862e8ec31e74317474d8f2e18ba3a5c79b0c5d1d263c9862e8a9f1d842a744978e92125a352c74d092d1a8e3a58496835b1a8c0d646a18d4a06b234ec6a1035919c634e81ac801319c4004466d8cda0022333c6670011198e33180088cbf197c0044cc780720ff4185442988ce10a2206c469081910462348410881f11a4207441388d2104a1b7c46b06dd3316232847888ef119423b448988da1222424c46d109131c62388c7098cb07446324c558b563152608c4b5184d2fe62378bf888e70bec608427585f609d213dc2fb04f50e2e239838a887311bc21c438588e60e121c1c47307050e262398388859b0be416642d185f20b42169c2f905a510862388420883f11c420f441d88e21072165c2f905950b3e17c82ce883311c420c441b88e2106a243c46d090d11062378440887b11bc21e443b88de10ea21fc46f087d12162368484890711b42414cb185d232c260cc471183130c617c8c30880300e42004cc382ee330639f868f8efe1a3a13bc2030412138c13b469f8d3e06b236cc77f0db132fe2ab858a997b074c08447758b6e0c0c37a87749977043c3454cb9898a0c2a65bc04d00b20d12138c64704e2070a65ac05909d20ca2659c0d3019e005a658c2f90bba056c1674a5794ae0f841ee8a4894af295c1f48b94995f0bec0658c10995b057464a4b9787c22e5a655c195018e070a654c1cb194f1d1c652c19d0d371bac34d4ca383a6061a23ec46508f932865ce8a5f07ca2f4264fc5530aa2129264ec73f0efb1dfc3be4c9b88ca072c22784788ff3326c3e782db0ff1326e16e82d90fb1326626f8514992f01340188088979f042c3764ba594ce2e941ef8bce8d1700ac098868b060532462d58c9085af0b5c3f24c9588e2178c190841e992707540c54c91824a0f3a647c531094921260ea84868d831474046849704961d3437486c085af201416b8848991b046c1e84c8b990a321a644c0130111321e0268208990b139c271864699070a044174c8182360f3a63fc7570cf31ce433c4c0389be0812361cc030d8531f605e826a84f30bec13c4c7b895a13da63cc27518ef157c2ad84a489130e9c32d84889317262c4d980e3140d262e07280e7131531d631c86310c1d225e44b8445113131ce326861e98e3057420e4c6f804e0c12636c1af036e0622182c4b306091bd639c86f498d706bc0db818e98d3044401483e118361a24098468b8dee1ba434549d593aa277c1ee89cc97d313a45f44c678c7a18ec31c81fd05a606f413d42698a920a0405e826898cb119432a839508f5318e259830098c31ae43534c5f88e611c41944c5d83ae) (ReplayFast.packedGroup 6 0x83449289410ad617c40ee8d3309e523de35486fb1bbd23c6478890691d7350c0ef48cb85f20bec10182050026386a0f0c2f905f6232c47588f703c2004c026829b09421684102895311a2245410680211279078647b82f905f6080c105820d0996078447d895103ba23b635486fb09ea15ac49241e185f20bec10584a105360464101820d1be6240c488896d11da00b40f083df1a85240e17c82fb0416128414d81190996080c1068df3126e240c46f83df00560c0c37786fb09ea15ac4794937805a18440f048f79c160be417d8937127223dc49f802d12d6080c10681e1041a133c35486fb09ea15ac490496b805a013445a822d127b38340ef48eb929e24344c2893d005a37cc153896b11d60f7c6fd48cb92ee232c478894a92c300b430881de917f382c17c82fb040608146ea803d0022127c45e88bf06c60da438448ff9c160be417d84cb099e082c02688bc91e300b430881e29197232c70588af11fa24446ea84cf041a23cc2b584f50ea631144788c4b11fd23c64b08c4711e1232e70582f905f6232c106822d0406081447d88fd122200f4008849f0996008412988f11c2e23fc1b183690e122ffc3768c509c2f147404983010dda125c147865e9197232c4834e0d8d5e1bd462848cb9296314400f88ca92c30bec466c531014a094a465ce210ded1bf648b8e0b0dfa129c26084c7098a0bec17c8499040a0834105804d09360044129849d00260a6c465803d12ee255417d8253123e241c00f897f099e23340f086a717fe125c384851f0a3a0da41b18960919b165c49d48cb91a2233445e88cb115e22cc45a851d099e165c24b86a703b9259669984f48dfb1bf44b289169c0b147c1aa49658c8a18dc0da88c51baa00cc19d823712560c2c4bb8339010e30344b285911c0a15bc1fd8e0d112e25c237ec91700ba387c19b8e171c3a239c37e894302e21f6a37ec05d1c2e389437e89069c4b0be417d82031c26002c18546fd92ee3874473892b045a12bc00e8e0b12aa010c26782fb0dfa1d640f084f50d5e19e40348e238502208a70ec05d1c2e10041548e058c6e190430382f9128638143f888559c3a2152710c6b103c1387e0da805d038204244b2892b01ce1ed270ec2db10cd386e250829a9c2f06fc0da81890072385c18546fd803a083435881e1120d19ae33586fc9a6b12bc69a81e09c33007c0f04e17837e06d409e81889c2718dc17c86411c25385623580c50359384e17885c30c0d1c9639286ae9c2319b43574e0f85360ac2706c63d03760fd41fd843c9c170be417d8e0989d201641054e0782e219d2702c94312fe17c44bb4e038a1a181a700c011016937fe35386af0d56300433f8c4506aa02bc1c985389bfb13046634dfb9a86078a189c4cf062537e62168c2486af024c28f83569beb131c6fa4df7903e0b6c3ea4df587f62f826f9c2f91be304942d5829a9bdf149429f4ded89822f82680c0a91a0137ae0ed867d8cfa02ba6f4c42d08bd379e43d82db108d1b1e36387608d6712a4359467d8cfa1aaa6f2c4c51bb5378e35486fb0d563114257856b0a7212442794689810e063a098c02902621a240ef4de18c6e19043074ddf899e31ea6eec1e30b6e1d8c3564ddb80660c2a6ecc5970b6d375e2cf8c8c9bab0be417d8dd3809a080a6bec5491af9303e1d28c0e9ba30f242104dcf8cae143c2c54d378b5234da6e6c297024e167c1584d67802e32cc6b34dcb8052076a6e4cc0b04f2093c0fa84a49b8f18cc20f4dc5981a06cc603436d818a0db26e1c15d03113706319863f0b1536fe2e6814b082519d600f8229097201ac33a81de9b7b19643054dbb818e032400b407780ee01b400b4cab839232aa6a2c1d1072235126dcc5d502aa0aea6dbc14b0b9a10426dac6d90dc536ce370874c8d4b1ac43524db184522a426d7cdaf1b622a7c1128b289b6308cc1168a809b5f26cc4e38227133915c639f87410efa1dac2fc862b0ae136b623e8da51b571b743a34da997da005c14982ce9b4f2fbc20f4ceb99d63312091c2db0245369616d81490b9e0aea66ec4ef19b9368e0b384209b43073c0bc41238292365a08fc123023e070a6cfc3c108b936761dc84189b3704dc00b4d999a12056c151818a909f05240a5884e9b2f194c694c1cf1a51352e06a85551a9536563e08d93872221aa6c8c56101ae0e226c7c32f065a090a6c6c32f065a091a6c5c5110b1936263e5889b072a22726c3c0d303f609e209dc1350276005a691c1d11a4603ba6c2c3b90839360e232814b195611f26c0c04103dd35c62b08d709aff06f41694d7d850215d26b5cd6b033935ee228889a9af3057c1654d778e1e1d026bac167083d20de05f80bd106d33363278ccc9ae732cc13c4d7181ae09e26b7c193038535b63188635087e06e46034d638c6618d46b14d6b8d321b92682cd05033d35a63c8861e9acf09346054d65837210fa6b0c1f104ea09cc31f8d609ac707c413c8d61837a0b4266bc0d719ad357e05786810ded357637d86ee9ab700dc65c4d59806231e400b4d57830600c46aacc790111354e0dc81089937075c244417b839604bc0bd8c9a9aa31a540cf4d4f818e041a6a6c72f0e7d352e18f83889a930c6c19f4d478e661cf26a2c0bf01d9350e69283029a8306cc606472b8e561cec23e4d3f82ba107a69ec63305a134ee02e834482f7))) (q (ReplayFast.packedGroup 6 0x394e0d781b902011e562b1879506c539461b98c32931b26341804e4f821e386a469c4b511a5372663b8dc89b07073c6c143238bbe0c8a45dc025117511e632584789bc7089c6f146c38a921b0a6ccc2e11b31322e6ea8c8a9c6f136471b4e4d8ca61dda724c4bb1c9138d60b18e34926b088449a4c218aaa308247fc02d11fd37462ef8dd09c97072c6964dd783aa30fa1fcc3f91bad303e0668c0e9a970e7c6a54e49805a0c02723c1af0372041a722c4ad18a1390e6d7822304622692720c80707222032391c08d0e4538fe216836486472fbc00b8323083d35d62f38d749c7b136426d86468573173c15c4e3b813202546054e398c7e18ec2d68c9e9c6f148425e84a480a7014c0e14e3583ee0b426d8c22f046a36c2718ce311c6738cc07180e7141538ce4c780e5137138c65a48e2f93a2038450d4a6587c60fa45324e2d85c60bb41024e2b889e2972714c5590949389e31d8c069c4b02fc1c9854706dd35be2378d6e9c43170c3064c658a8e319270fc1cb033d38761b588849c37165c148472b8ca6073c3958db69c330a0c0774c618e6e318439c4e178dfe1aba6aec02b06061bb4085810f05223694345495187ae254245bc4af044e22da5f9c1d117e531ee6ae8c7a8ea301043a846eb804a1baa70ac36b0e0d38362688041044207b2695cd2b06dd382e1c880bf1a45336e01c8cb88aeb336c2ba4445911611144464c27895e309a6ffc6fb09e11c1e02384d7062d199e333870706a937ee0e78653198a37a664e85f89bbf13146634da388da11bc22e40c3871e1fba060c0c10186197a6c0c547017e306a6bec2cf05a20a546a1c1f90949319632a839518ca32ee66d857698971d8c3aa4c478a4a0d7a610c39f071111e6232844d0b6a11e464e85f497ef195c307498d9aba13d24c2c04703d9254e047851b1bfd2546212888a929f14941b14949893e081a298c53106c922ee25488bb128f34cc0ef4941811e02ba49ec22d1c310d56047851b06a924d62688d80924b08cc11689f6923b133c27b491797ee198a393c7270d621cda48ac5e71b452436194804f069123fe012801f131923c62168c8c91bf241c4a588df097600b41ea8dfa91bf237c4a546b58972165c0ef8291091f042c35341eb91e21a9c0ef848f09160a4435a81ea91e32fd408588f091bf241c46c88fd11be0f9447348df91fa239c4b883e911fe12ec016890d03be1a9c35c80651256098439c88df1bd2256a486c065041e084449a82ab124523fe12a891e91fb12ec4a348fb897600b40f148f79c2a1d2a132c2611255098e032826304ca306a478c1eb09260a42475cbf503d9239600780150169237e1ef896691af098414348d383ba22fe61085389177133c2b484f4916f15bc27a48b3811e0d52457c4cf09e91b4e36983548dfb0a043ea41e18b3e0f3a032c91705f20bec37e81e1180608ec03288b3129622dc0168021115d22de45b82af122922de25d82f905f6300c10681df0d5e1bd433c82f905f6137c105803d1806083445b806b05f20bec601823b118922de17c816b05f6137c105801300160c0c1ea8140916722cc4a582f905f6300c11d84df041600f4106890711ce22dc0b888c4916f00b425d88ba80cb22cc17c82fb09be082c008803d0016300c106823b1c1622dc03284b7117e23f445788df004205c41f488f111a3314c18148bf917e23140b888e6917f12dc01688bb83be1abc33c806b1189019647d88bb124a239425c801f02e2077c357867900ca036c07080b511ad22de4a584b705f20bec26f820b0026004401e800b1806083411c823b116e22fc05a80db118a232e01088ca917f12dc45f88f3115e234c01080e111970c0c6298068917f12dc45ec02d11d522de1ea81bf036a063c0a048b385f20bec6018239128513ce37f86a283c31bf40f084f3095e12b447d44f3929e12ec48641e192ee245c37e890703c218dc32088b30bd6232c30484c3116e247445b82f905f600b40ef88f70d521bec279805d117e132c123820489e7382c17c82fb11fe22f4279804d0aca24f410548b7841a08ac1168dd5116d232e48b85eb05f20bec47682ed040a132c46588bf045a231245fc02d117d232e17d891705f20bb4102849911da1bf445d822d123922fe0ef86a90df631ea459c9170dfa241c4688951005a22cc0ef86af0dea31440f08907005a22cc0ef86a90df60be417d88ff118a01341058499093e13d445ac5650a7d22ce01682f905f608341168203040a375446588ff0022127c45a82530b2e22cc0f186a717fe125c28f88be91a3245c37e890703c223441ea8941128f00b46fd49418dfa245c4a984c3123a08341168dd51175247648b8e0b0dfa251c267853505f20bec0ee86a70d5e1aa435c8bff0cf21bec27b84f50aca194429f849f0a4a149c1058949123a00f40268739062e22ec2a4836b003e1b0c03448d1922e241c4a082f905f6083411682051baa234424c84a10b8d25064a0895092db130c2e3896b894614fa4a8c6fd129525064b08906927f126449ec49f0a7d05de60a81768d870a046be86c318f924e61408826926f149461949118986171a379c6f30b2e1d8c2db490387d232ea47bc02d11ee077a478c04300d523b611b8dd483c3078470588f1128e253c47d8951099e240c45d822d003e23b40ef49039c16251c2678dd5046e) (q (ReplayFast.packedGroup 6 0x3c0c252852b186a091c0f2838d19c6020406d820d1e6a0b7c154829d177200f442b42ad803e1c0a0cdc19b020a02c468e8f1b0102036c106863f055a0b5411f87811e3a00f433786770ada27740d18aca8cef27440d18ab88cdf379c3f142ad8c6a066c6718f1b01b6068479580db033604142858d1d06820c2c77e863f0ab203341c28c250cde0ab411c8f1d1daa1572156c6ff047e157468683bf052e0ab2337c20d007a016c11c8a9b1386068e00f86f903b506864e88bc315722de425a875104722bb20cdc6350c8a190c31d8e3d1e360e842b1852b066e0e342768ce30102083431f825d015202cc05881a305aa08fc3c081e5033606840b887e108a20a160e58c40834326844ee82851395066e0d0819b10f21f8432887771089066e0e58e9f0e7a1a540cd41a38c6a1914321863b1c7a3c6c1d085630a56097407e80f5066e0e34276820d0cde08e415581a28cdf2a6c5c48b6f050b12d44b041a3841a036c0408f1b0c6a338c12e80b3016219bc31f8da70c8a190c11f805b05be0aa4686811f1ade101c22e81a30fc621ec41088971e7d068e14281a3109e1d0a337c63f1b4e15040a18bed0cde0a1443d87d910ee11940e58eb50ca620f2337c0551e390a1643181cb0caa1d0c6618d29003a0a14034804300822baa142c6770cde1b2c354828503b629f41308a7496d739c42b7856d17ad2bce4ee8af31595215e74d8e6310ae3bb400f81db16d61a9a42bce9b1dde398a3ecc5cd0b9e215a3a1c7e50e861f625dcc87b0fc621dc0e786531b5a211a5b5cbb9161a2dac049810f0cbd1e0671a8da88e87194472b87810e86218a79fcb0b04c22bba79ec0a7002d3cee563896117353ce60b88a529cbb06c472e4f2989323ca279bc011001607dc5f6805a9e6b090c12382df1e393cce097886e9e6338d43c24299894a0a646864efd83623bf2797c1c70fc13c662d08f188103020405980b105d62fac3ae408183a602040de82eb031d3cb626c84e304853cae4328863071e216a0d0c87703960682794c49b0ac5314e2598c529e4f18ec31f85ad1e4b0f0c00b4f1d8c8a18ec32186351e393c8e29483629e4319143218f1f812e02540e14e419c821e9a78ecc850415061e5f58187002d3c6e1d58d8a9aa706bc6a94f199db6101a78bc01502813c0616d8f009df706c477d4e7597ce188237fc0cd010a1bfa41ec7490e7520e62288cea904320f441c8e7510413c5622588609e03192c0e3812f0b6a3c02789c14b10e90ab60d881af0c7618fc2d682ad024d37a675a85cd1bd12436486833e9e230a5477f4f0f9572083c5764f0d8c6a18fc7014f0b810e3bda0c3c133030d3b4e1708ed29e130f142d64f07844a26aa782c511074e1632781c4a10946158a780c1490b9e05da77fc2cf059a058c1034efd837a042277dc1bd020d3be61dd841c9d7b114c75e4ef785d63b822fbcc9d0bed3bd63a487890c3d3bce26c85149de3114c6b5cd6b05e93bbe00f86f9127938a618d8eca8abb15747144cc1889e04bc23b8cc102e93bb6530856b14bd3bae1d4808518b93ba604382eb1bad3b9e0f9805a9dcb07c41738e909dc70b54770c13d03193b7e14a82cc9dbb32d41a34edb8b56129276cc1b10c4d3b5e289860e9dab0a541674ed3852a3422768cb87044e2a6a767c6350c7e16ec171860a9cbf397c3764e67896a077a638c3290689189673382270c492bc614685ac8c4b083c57845fb877631c22fbc5fb0c4a17da766c5cd0bf13b2e1dd84189d9312941dd8c189c87390c1178dae9d8f07542444ec58016082a761c2eb048d3b062da861e9d7f0eac04181049883310423b4ea9883e3aa420c4ebd8c3e1e440ce4ebb844e083c4d74bc18be22f0275cc3ab0a0a163275bc225159117d61198219044a29e20bbc1770be920c6419839110613ad6329847c9d67059c1694eb189a2259447d4e4188ea3902693cd27024532a6654847a9c3f07c41204c419882387a757c1490ca2048c6d0856f0d261e0472b4ead8d0a03a2755c1af08793aa60b083d09d4f0b7c12046638cde198a752c43f0872064c1e74ea38ca63a860e78dac9d3f195423e4c7f8db20aea0b2c165041522be63f88ae9d3b173c16d85f88b8b0c1c2e284c89d37276c2b589dc9d330c6c2b14e978242070a579c75115e53a5600f893d00861be24a3c947115d3a4e0bc8c150be93a460b382d09d1f19443bb48eb91d61a9a746cbf101d1261626b89849d1706c46064e898d921aa40ef4e87871a30326d9cdb305ed06862288e4b18820682742c3e911f93a0e65a8c4f04e53a0620e8cb49cff08c410b8a78971b18d431f8e7e96ff2e345bf856b16f939fe2e086089cfb0b743f14e7b80b2081a73cc9990436269273bc9a1043229d2706c04118a52fee2688e0d17f613d273ac1cf1ce7173c23c4e71978215ac5e14a6b949a29945354e6f8c6a18fc3074e6d81ca27ea735c5cf0292306a733cac9043629d2025c04d00960b4a568c653039e11f237fc3a102111aee35d81ec86331adc37f8318957f2afc2b68e66957f2b442b78abe9cd307546064e678ad62af2732c3a918b9398e564856b159539861ce8c0c9987330c23e479586e6045c3ca4e5f8d721ce272ec1bd020131fe63f80689cb718d431f86069cb319fc4a04e578b9e17e2629c02100d2314c62847698efa1da272ac0cb04e5) (ReplayFast.packedGroup 6 0x18ec31f84211c0b06dc21e438f871e203a520ce0514820f8c51c4e0587ce0f9459e4a9f8afa041253cc3a9020929be065810084372e1c10d8ae48aeb19542ba45f58bea3aba4ebc13f00750e3e406838f100d26264c489a2938f024c702499387c60f5c4eb4989931206644c946438c8a190c08f83ce8beb17d475d8e78935f074c0c449a785ae2c92345c11107be1a2a4d2c8fb1a4a392235ec7630d79266653789a7134a266410f899c934f269c1158211135d269e4d389c694df29bc11a821d045229e2537ceef14de088454f4eef845a084c57344e389c6081a4d3c215134d3bb610a8d348f371e6c25c84bb16793b7659a8b5b07d228f24dec9bd0456266a75ac9b915ba084c5464eaf93722d5c1108adc984b0a7461247d584fe1f52756c87704fe20aa612c2d305e12b8e4dc8a8d045a2d5a539c9c31536084c57249a995c629cc4d4899e94e708741148a7295c72b8c54c821313811566178829d1d6506862ac8c25034126a610889a89d432b945c3822113853a6625a84a915913a3651681711535369e01583e90ee92b6e021804115b516ae2d58da69bd702346f54e818966064270ecb59167e2d5c5a48b430ad23872703c9b9167e2d6c5468b25147a010c7034e758296217a6bbc65519750db66bb836c9ce3111c445484185b62102730c1cb1e5d0f3608f83cc94b312d43a84a4b94b20f745254e579e661f8a726cb35151a258625d89608d6b043c35a495196aa2cd45a1895116a138f65928b570be22d6a717c1190281337e32a8cde9c5704bc71545758aea11da711c0251a69380637c85ac9afb0b7c6be4d4385be059c7488ed51a85040e0d881bd020510362e6840c9b5b0934058825c824b04942034bc1889610a2414c085047d1b9e72586e705ed20966c2845c8337064c0cd40819ce202023ddcf290f3d1ec60ea8e608f2f0efc23046c989c23a62283c1b7037a029c5f543738a520dcc1af408181021f6a23aca0f01c22702040cbc10f2e219c04084750aa6154425286c91782155428380bd074e18d42a0863f0f7611ac32581c71cd620fa364cbc10aaa216a283c64b038e150431f882508d602fc735881f05be0a5461882cf1052050c7114475874e141a040c867038e2f042aa85530aa202042a0863f08ea0e34283864b0f5a1edc062846b094a39ac3d882df0d911eee16f8e0088eb219c0e387971782154c2a880810a8218fc3258e2f08d60e9c2838e3d08ea0b546d684a50d933b540a18167035a1eec2e6874a88eb02045e0820d08ea071c71e846b0c9615942a0828b0d921aa473587b105be283c54c802503b538f606287ac9c5f15543db4d93808e07ba3cbc8630396364c5e085650f2d364e5e085550aca21e471e854b1b26392a3cbc54b0f2d33c62298cf08f2f192c3cb4e238b9a306a6cace7505ed211e42387b09b0700bc05a4d27874e120a23acbc108ea218c12d8f049783388c7264939927221ba42bcb790fcb2f045e2479f8a4214fa23ace2f1a4e155423a87d70f3e07443f28653015211f43a0868510ae0174123485783a203a405f80bd10491f5e1c8885a8f3f0bac05487e51a4e155423a82d503a2194c23e87410d0a1e7c02e88568f3f07440748e57017e02f43eb44759a4e38bc7468e711c5e3a0469387e50102211423a81d90aaa194c79a8d95005e02d479081670f5a1edc3cf87bb018a360a740cd271d0238bc746c38d04b61632740c2eb0fca11d404081d905aa215c02e802f016a3c840a18d970f41215e71788569a4f349c738ce2f106d395e329847d1b2e1d040d48eac9a4f1f9471780811a4e393437e81cf0152091c02e8c831d6a1d0434280e9017a208a726c0810f6936561238241009a3c72693c2df1b2a020471787e50dfa211c6418d269b2b0b7c0408e2f0fca0b5437e87b1108a3cd43df805d1d5d349e3298d271d411f9671787e5106f021c76147e58fca38f40408c350c9e155441b81cf08ea38bc05488451af63cd402e8d951d1a11ea71ec0810f9538d62b68d049bd3194c6f44da7824a0f42423cda7108d38ce151818c9c5f02042888e298f6a388e71188649c033a2c76a4de78f821e7c6d6c2db0f61369e140881e99070e544324c4184c2318243ac8750f752ee65dc87bc90eb20a4140887497732ee443b4c358f82320c43d46fd8fc61bf43cf4bb9850220aa5cfc63f1c52157242bc08110ad280e501826114092bce4e88f3916f12bae7198e2e912f15bc72648579e6a21160058e008a0f141c29e858c907b146c4694821804a399a040c08501011f662288cce8e87130c29f4703859e08dc1694677805a00a452440818102191431d86430c7e19dc29e8c1d0afa041468e8efd01621c0c31f841d193e0f2419147038486155476e46778cee344404046f98236050233bc0810a420e84796856285331384194419b833611020d0c0cd0709066e21f83c108c1016e064805a810302040cd81a100b23cd20d0c2430337020431f850b0662041477e819b0472016478e8d0d059e06840928e80834313842ac831f0531066e06d8081066208fc16a81a1065a066c2b681051a3a142c31a8ce31e363cac05884e10c6a338c106863b0c7e156418f82ab053a129468685ad1e4e0f2c23088971e762f5425b8b9a83372b2c5cf84bb15e5020631a86450c8618ec0cd8243190a3c6c1a383a11e52)))) (q (q (ReplayFast.packedGroup 6 0x254c60846158c26185425247198aaa301a335c46908ca21ca1dac0cd07110c5602183b50cd60c5238ac0a306c910e60068f16872f136c2ef84a4862716d4443400180020c4c2b4846b08ca0e5c38a8bff11610d4e01b88ac86270004189894d06a60cbc463435380021c6448443138ad23db4484430581aa005a17fc65909050006000897d060a046c4c0803306160cbc1ea831306a625cc1f7895705fe25a21a9c11b08d6119c2348465071a110c20283531102224444a8b9f1dde12121a9c46b08d211941df83b9112621fc242855d1ddd0c4e08d803306160f544c0838d198e0c4a182c00112fa046c4c0838d060a331c66d83d506270fdc7c383130e420ed44b443138a46149421c4305800225f418984ed13020d4c38d83d5118e25cc48483ef127a0c144b4471b89da0c4c4c0846910be11ac232831b110621f42da871b110d0d4e08d898108d611a41c6844306a60e644448f5d10f90e661f388e886a711ac233846908ca10141a9889310fe2244241831d077e35b41acc52509490d4e235846706360ee4440431389da0e341a343058e4a0ed217fc3130cd60ed2000c94d12fa2604000895d0a4a0c140168027095611ac23288f511aa15bc1cb87170dde0bfc38f83dd1bf22412182c981095611ac23283010dde1c5c1cc8396800312ac2358465060a096400083010dda1bbc600871706b20e5c2b7891a800311ac2338465000200b41a988f50e0a15bc38b8396860b12ac46d8027060a30ac180435988d6119c049851f06b11c662b4846b08ca0e5c7c1871c8de31c5c382411b82361bc438c45898cae162238dc6591ec51bc6253871b0de224b2458c31312ad1bc62b48909044e1bc42358465072d22b604d80b48e3713144be4719823613044bc46f18e32077208dc11b12990d46235846708ca15bc1cb87150e3630043ab8351092222da08dc6f1023522ae23584650ad20e5a38fce4905fe0f8c48546f192123db41ccc56f12590c1623584671f15046e4c0849d023625e425e88c90dda1bdc3788c010d620e6446788b11f1a00b418288c1118610b438f873711590e6637787170dda300424d84a708d611940108cd311563e341cc80e311ba23544828df91201237637b86b111f523262538c51119e22c40168c628de31bc4467861b11911bc637883e312e51bc625388ab0c361bc4073892e91573e4c7c280e71265046e08d89808e3f0fcc646411b82361bb4724890882371c7c08d83dd0769046e08d8c011f1a1274455861b12e625a44ae83f311e122ae08d846b08ca22ac4708c1f0dde1c5c1cb856d11e922ae08d8f6d0ada392437b86b10e6e238a08dcf95094e3e4c0168cd31c921bb437b8c010d622ffc4bc84bd12de256408d873711dd046e455846b08ce118c018811b002e022c1a989630136028c04f88dd02fa308c106808892b311ac234803d009e0c544ac4cd387ba334a7c9cf93121d3e5606d8f851211334e1818cd3076b119c234859507693e4e25e89128de311ac23283990de20bfa7c8c09b002d0c16233846907ba16541828cd307693e3e04a809b180d3e3623584670a360d42189c46b08d20c4a7c5c08f06a53e2608d80169f0f11ac233846908ca22544408891090a0c6c0d8841a916b196c241472188d611943908717116a0e5a7c2c46b08ca392437883988e331c643554f6d88d611947b6475d80da1d727c1c6b11279353674f8d4d08253e0617c85dd0c8d343e29d8d0e8a6302942984f7f83aa12127bec50309f21292777c1b307112f965f2820a8c4b18947774f7b8bc6107a7bcc3bd1965377625c8ddc9eef034c1044f71822e3dc41b145a38b4e168c3234f758bbe191c2d3842095430f645504ac387ba2b0a7b9c94f022e3dc60678c0a9edf1bac11386ab0d960a1a7b6ce490de20e5a744ce89050d3dae26f820897cf071c0e487a08c3f192c17b8be70c3d1bc638c86f08b3716742cd864699ab195c3304945818a33524a1c9451286070a7b4c5d90bae12927b3c51305da091a7b2c15b03aa177465882e903160a9c6de4f638bb6181a7b0c31b0ff206f41c44f5f8a1a2fda7aec31b068d3d5e32a8f569eb70d741c54f598ca20e547ab873f0e821df43b585f30c5615da7abc1d1072a11f27aac5db083d3d4e1e584409ea30e742414f2f8fea200a49cc9390f713ca67948f2f0456087c5364f4f8a4a0d9a7a6c4e50c8d1fd63fa82810f493b9e00b8cb3009a09e2573c20f04462b9a038c0711dcd1b1e2a6874884d711ac2a686c704d53d2e6e680169483290459b8b6107d228fa794cb291e522a025a9cb3716a60f7c51f4f498a5a0d7a7a3c6310c72181a7a2c63b0c62163a7a1c1d51e8319646064f3b8a1e195c2c84c59897a127c2918c590a29384670881da915f010c2b584a9046622ba79cc64d0c413cd6262853e9d5b3ab44004e818a6a3a0277cc5df1df13b562f08ed49dcb17747724ecb8bbe3b2a68bc54d1a2d3cce32c8ce29da7178476945fb8bbe17ea748c5e71d2139ee2748e7a9ca314a47284dd182c2374216cc7fd10ce0b6441f4d779aee3a7a797cae104222a42794c21515ad34965958b1b140e2a042598f291a4a3042796c7fd10ce0b743ed4f298602392401389f892a3190c4a84f218862065a781c17f03853bbe5468b57042a2b7275dca8d15f62d6c51e8c6116853abe02684e29cf3) (q (ReplayFast.packedGroup 6 0x25fa269c8d9120e009c25986111821099612a88d905f623344ad8065037e07040da81bb0556241c4a1892b04220ad431481ea800f12cc03288a905f6232c1ee89671be624ec2cb8907005a001c48f88cd04aa256c46c851b011e1c6c60886a70d5e186460084970cfe0d5426b84d509a602bc05f8d2a800f241c01688cb07d2239c1ee89671be624ec25980650a3a078c35386b90216233c70d800704ca092a467c065037e07040da81bb056a0aa44a141e98216165c08784970cbe07a470d48cb91fa241a238c4711a71232624e853e918f102c71f840691830fec0d2c4c7061503c60188f8881d703ac0d280f09163052435040c38fda030c3f348ab958e0f9c566461d836a06fc0c445b38b6614dc30e48a38bc20a54169442b88f6351c21548a1808212b446548939b6a0aea448c28303ce02f42a48c7d1a4203ba440c2810a9221fe32a8f57072a32ea38dc4b50e3521f631f8eaf05a121661ee88fc907714941b248218ffa208c13f886490330b6c2da88428fe712f43f5c7330a7d1f3625684b717b11d3e5b78b8307be290a38dc0250e351cce24f849b0a291cb660c8be88e4b35d473d8e908e430bec32d85570c8d1c7e17c815f1d2e1c762ee82ce8e2f0a4c1654705810e063235dcc9f0b1507b648b81ec8cd7079c41f46298a36208401288d30d5e0a0472c45df85c233f22dfc4511119087e26882b5043e13dc3a78bf5021607bc00282908b73023432f45ab9abe3142233c26108cd0ede08883e10b2a0eda248c4c51bdd119e0468435886a123424586bb049510d60ef84350d4e124435c824a88c712bc116893d1a66247221ac8eb03bd10862ed841887f31ccc396437f8b7e16e4252437d993e1642193c1cb19d50c562638485090606bc32c83150b3e0fd42e34001800221f218ac43d0c62120a189c195119d069e0178f9082ef195c2e3400188d2217c000838d086d046e0eb8484800300041c6831502ee167c08d831b0e3d05de18a8001071a069c26384bf1a91046e1c6811b06fe05dc18a41a7871a0c5408d84630aba0c9c4588615094a0d6c60381c106fa191a08dc37f062a0c4c08d800108ce11941c681a711450dfe1898721062a0e341bf831b0e390dfe18a83130236119421a81b906fe108431c83f9087910d61c683150626046c232831b071239e41fcc3b911190d4630a84a506b610fa18ac66b06273454189831508aa21fa18ac31302360c52189c38d181a06c40d98cee834f0fc42ef4177885a177a08dc177023619aa0bbc7b1023611a43f58001034e18a42d7835082370e3408d81b3037a0c4c0bb8c0d08ce119445383998bb61fe20bbc38d08ca119c000811b06260e6418d80d7107603343e681c1036606e42318177195a22046ba8be510b20fe448c8dc303ce021c40c41ab867e376c1a3417787aa00042d7862d08ce069c0d5862908ca1fcc21a885905b604bc0bb44358b5e24542d58c3105aa0b7c749806310310e6608d81b31d0d0c4e08d8399084210d41c6837d07060d6c2f180010626131c25f833e886b0e641c6811b084222041bec639082a0df2210c1c1037a118c1c686470636108421a83828733046c0de863f0702107a1a8c4531ad233c208dc001071a046c1a883990b3e177e18d8880873318fc1ea831b1d510d461c6835086b3130c1ac411b871a046c1a8c31b07110c4e2cf84a4823700041c6811b098e12fc189837b067d046e000838d0236167c2ae43138002131c25f8313129a0d447c6895f120215a47b6435198021bb43828717115639244874313800212fc26189631306244c1a88932823718fc440841d06f62242000c87d00020e341898c0d036a06cc0d887250732046c23183270bbe18fc2ae83c50839177e30a8647180e177c1ad84a490fb11ac42d4313871a1c9400083990c662284449846b10fa00044498659130211ac18948a188aa36140d8848491270e341cc84378c6a18cc7b0432789420c9c458439988d2217a18ac469111100064608315071a23044c0872500020e6446488dc873300044608725023611a4232838d073210dc18d831f063a228430a8403080e0df4221812911260d7409fc13f1b35224e0d38c070c7e15745788d6a886f0e641c688c108ca11a444088928733000446087250236118c2348465071a0e641a088db11420f041df855d07060e241ae8437085a06cc0e08d5908150e66460831588d2119418d889280032304392811b08d211941c6839900020c5418d831f11420f041df8309002e15741ae80d1180d0c56234846511b622841e083bf06120fbc2ae871d07120d741824001873200044c0846b08d223844bc832d118e25a418a895691c30cec4bc43999302046c39288c1073200041c68979065a23761c183850c7e06f43fc866a91b70f14458439987aa0c2c01c839912e610b447483e112d1235601c830a919f064c00b48c9929a0f741f18969085a25ca461c2ef031923062358465110522c62ae838307120d6c0de88ad9ef61292448c1b7037a389c220437d83720df42204881883610640de863f07111c96392887f88ce11a4448472588d60e3439087250636119c440472588d6119c3928c0d0c6618d443f841e8e4b11ac23381b10366107c31f872490ff06f4392c38911011c86232846711291c7e1c183850c7e06f4210471d87060e1431d8d648e37) (ReplayFast.packedGroup 6 0x13bc3b8490f858a0822485c0a9033d24261c886e6920f289c4ef80e116c124161d3866087bb2f245cd83dd17a9240e0ae841a920315541c148fb8cb6349a478c0d718111aee24c84a109f21aea475cbe91ae12096412846091c7130c0bb48e18b821832469c82304fa1ed2462c3a50b1922ae06683a5020d206e3ad845c902f11440e58ccc8d5b1964307421b8d5a39fc10d47bf885e185a340c1d71e8119ee0018d6e885b126429f43c58a42148c323429182920b6c6d040f18366095c13940af815e23143fe40af878a2fa402780af00fa0b8414882c91b5102be5f4867b1832105c2168e7b0aae0cd419985910cb6159402780f1011200bc27488e1015e3be4687467b9cf619ec47046119cda2ae2216c0f10efd0a461e28be901e20ccc19a804f00fa0b8465882911b5218f446943c5809e13a45f48e7b01e2238419a800d019e022476982e102ee0a44261860d1da6343c469417798ee12942938c0a815f013c07880890032325c73d88e106660cbc19a86810c2239ec2ab859103d205dc65a825f09d2343c1e282570f7e27b4524842d015e28ca3dfc45b10ba22ac65088eb095e3a220bbc4c30b3e05da340c0f1192e0ccc3df8e57085b294c07289ec81e3013c27488e106660cbc19a80db010601ec0428e7b0196238c7238efb020e075c07880171ace093431f85570ac2029c0f48cb50d0223c40a0842d11f6205c475886e902f206c40b8e2b0fa523ee0f48e7b04be10b447d8901177e15bc5888a25015e2e8a480c1e9085a24042b78ca10b7d24060cc8a1a91f723ec4f58a45015e28c247dc56f13e228d40578a4c91e3361462340f191c2021473d80f104ae33b2078c0150666021473d80cb11c6041c0eb804f11c2239c12f863f0aae09bc2b081e9196a03c41e386f71e9e130c79588ef978a294c5d98ab918c22c1a471c08517d239ec0278d0d02be238a475cca1044e23a64558a2c885b10b422d48e78a42149c67648e3809e13a462f80150196021417d833301f235bc08f816d070e07a2470c333066a2dac19a83330b1a21923bfc7b50efe1ff246ec3bd02c20bf246dc5bb0b82129246cc1d7020d234e402887b05061f02467c1b30315232e6b881168da31b441c348b794c20fa45ed44e589ca176c1944301804e0c02375c8b71a661baa145c6ab0d960a2a462c3350c49209e216845c84ff209c13f886e917b195c1be48a9904e09f43dc48a78cae3c342c8485988c21174416c42d080d207e6cf84609033066c22e47e5896e240a0f5c4a303d50c861908ec88e5b1d14396882c8eff0a0c432472d84fa1efa314c29318610a461488629066a2e1c54d822712c11bee62380a684c32b941308b008def0c840b0841d07921292367c027095a13444c646ad844e2b9a344c96115350a46314848d05211a062cf83588cff155c040467b996a184612b8cd6852319ec2f8829109ab2b341578a2c852319ec2f8862909aa2b341528a97021e00ac11884ad06021bb437b86ef02161b3c37d84f509261344148861114e919ee19a8ac88c7b18cc31f85908c530cbc19a8b9d065e2dbc1978aa309aa0cbc2f88ba106662e441528b65095e17c45d0823103ba1a9c35586a902161b2c37d88b70926134457486110522043c1578a488c230acc704825f050d17be25d88bc891b088c4b040af804e0234057867b0d021ae437b824b091a0c022f6ce7b17d2335c6188cb489ab0ccc19783350bde134c2f68b6b0aca17ac26a8b910fca23f41ea896c8bdf2de42b78b868bdb2ae42b78ac889ab15bc4b08b9c89a708c41118ac888cf155414c44358cb2176c3074433819609e217ec5db08390b961448515170d0ad60ad859284cb179c759426398f639120f7c3a1076907ae127877e83d31cb465a416d86ca05b44a441bb8a5a10cc1b2416f8a063da20b6c53119ae0d82098c4331e91044e1048c0300a2302a023c1d502b60b94344400788963412002c22d1d29000e0dd8003127637cc31e8005087a25c40da8637090e259c03281bf03820be432082a505460a74483897f11ce10144a1860b09720f6408882110262112c2288819114d0016001893b1be6259c4548065037e07040da81bb05f20bec002897f0b2a0a8c14e890711ce250c25c802907c2044410881df02621ab40b6816f0ec616dc2f785ed05b6207c131892a800b000c49d800712960be42d0829b001e2302001c90700ca06d40dd81bf0382000c154894304220ad4157897f0972001c4a5803903ba1a9c5fa810b1c36001408981ef12ce13441fb86f912ee0cec0c740038006236448388e70052001c4a5806503d2095c48f892b011a083c1308435008e01044aa832f118907a600188d9120e239c014897b182212d4353825d021e019417d88cd04ca256c4bf851b011e07a2001c90711ce00a4003894b00ca07040da8255006e247c12d892b12f6083c1308e670a3a1a9c35c8bf504962614001808b12aa2ff419580b512ee0cec0844007920e001c4bd802d08ce0bf449d82af11ce043c12b891f00ca06fc0e081b5037624ac107826103d60ad4155894288cf241c26982fd127625fc01684bb000e25ec03281bf038206d40dd8257123e078c353810b11fa0fa447382a912860ad41088e1b1256001423344d3800e25ec12d88d885fb37cc4b382a510b225fa003c4d301520bf446f8007055e))) (q (q (ReplayFast.packedGroup 6 0x2ebe4ee8bd7159600145d74e81951a26e45ab8005167d271e4e384069947136c2f4418783a6061c6514d698fb621566b488549cff157c1674d098abe3422467c1bd119d39e617582b09cef0aa40c44d7f9afe11ca484c55f05a5212e428884b12121eca299c53309493746738823e94ef0ef420d4219844a086453b432386461bdc6e847978f2e1172683c06f1a0d2b4e00186468bf319442fc44bb896e12ec7408ad29ce3137c5f241878272061a736c59b0b46101a733c29d0552049a72cc63f0c6a182a1cbc533072d392631c8e488c0f3da43034e57823e0f4a724c5330abd39167b489429c33000c70c4d6580223592721ccb7041538fe2d183ce92fb18c44be4e2780aa080a6a7c2df1a9d386e07e80f5038538662af86469c07396c700c2fb04ea302c0288da28bc700442f14df9827606226f9c2d1053a0b4a6f5c8db1cb5373e1138d349b8f2fa41a24dc59032005a6dac2fb0c8e09e42af84e7041136c6057833e9b47308c1044da183b20bc416181c29b3f0f9452348af948e0fa45d245e3801622ba238c4710bc612926cdc2af1c01364e1a28349073e32d26b6c5ad023e0eec0b445918cb60e9c2c84d6b8c2a3c226b4c2db107d157e2f285e109490dfe2af855b06fe396a296c52d0c8d359600a81689abf03844fd4897912e3a8a31bc6370c8a162a6acc0030385243e273890e9aaf07940328c4b05920f142524d55996a0d126a7ce09068922be0098ee6803b00744574d4999ae0eb23e2c7cb0b6a1f126a3c169038534e61c583ac9a6f228c1784d33846e33ea698cd21068d34ae0c2817f18b1349e0c2817f0385348616f8e089a3f195c73785909a2b2fdc30684c31ed1344e0dc81bd024d0d9e30a83669a0b33ac1684cf9862610f2678c1b50382041a675c6330c7e163a673c63b0b5a31da50dca1b03322efa669cb5b151a263458b483d8ada20f2666cbef083505f6051809f02f9332e5928a9b041e2b92664cf0f16911cde71c858e891f123c39b4a258026004427c8a2486cf14b41b34cc38c2a10fa5fec08f17f92bbe5778ac7041e2d52660c4bd1bdd32f624284830362371a1b6c36d1c9532ee0af8126997306cc68f4ca985f2056c0e14c098cae143c65f4a67826604e46594a5b83a6032c0e14a4f898a05da525c453181116e6659827a80ab015402881c2808b009c2cb810f07d2307c3f286ed038e1dd40858e4f0292192c3108d950ee616e4022869e8b5700842d54a479496293c52d83e3148d293e1eb83d9149d292e5258a66994316f44714c8d81ae308260ac6531d3a305414840a18142070a645c2ed0c191e0616f878086c30d8c1b0852d08793216199841e98f73a344d0446d896a0772029c46d00a531e62368d5495cf11b457349eb88da27aa578c46d15e10f1623683c48e3f11b438f43cd88da0f3262fc46d1ee931662368f1e8b4711b42d1459b88da166a5f2c46d17c931462368c58989b11b47c0417d88da05f2625c46d1a6d047e236811e988f11b46ab4c2b88da31e2138c46d04e1308e2368c84983b11b4645460188da1802608c46d1839045623681148c8f11b432341c388da070a4dec2d51b62390c4de4c098c963b0227bc4ab0b6e312c27b4c05809a08ec67b4c01910e1f2c1c8889a8cfb19f4613493d927a1a9a5fecc11004a19f24bac49d0a2911b62368da312e92f6e0138302978b13741944b9f804a37722d5c0e30b5511be0148eec839f052c0e7446d88da11bc5c1c45108962252212c42507b6222a5b2c44f1ce12d1e2ec85d70c7e343c6e740cd819a0e8467c83889623236c3054af1801a00440508089030a3c0a573c02f1aa9230e09e88c2955339ec6ba4a9781a2035409d4a618aaa0e7c6894a5783a203b2526c6591b8929161dc841a863305240a58318946b2fac0c4405380ae014a519c50909fa1292518c2e119cd10ae0e5842a944f0e540e88cca89e713cc18b4a258a0618540cb49ed87e6320248bc455090e06c46c243198632245a4f5c4e11e992616602898493bf021c7b349c78b4e10bc1e9498d8052260e2cb8ddc8193195c06449818a1a176c5fb497d8c7616423ecc1cb0fb120e624e897c8feb072c41c430189660c02332c02f0cc901c606980708e8b1d143fa475d82b21d72390c46d0e411c5e0af87168327064c7a9497f839632a23ecc64f0fb125f62508f1892f7071c6604979804a37aa0d0c1a1076925de0e38cf092e7178479847858bc21e124b8ccd71d0525be32d8e6892d3122422e421d843a29d22bbc4ef0aed259e1e9840481931434554406d83a6032403680771a1a353a064c105197a032468648cb919639524b1c4df0476321a4afc3fb197125762ab887c92b712ec2568a9092b32d1c5a78a3b18d22a22396c72d1e5d255e230843a82e305c44dc4955897a14fa4a9c51305da253604282469293195c65f49438cae380a49ecc01138d24ee32c8ed69267177416846638cc601aa497c30f076631320e7c1cf198523de0e88cc88a9b153447b418b836e062a495c5dd1b79247e48f8223042e29d248fca8d04222b72180c36b060230ac1aa491d804a023c69846a5896a146c35281e29073193c41c491b9cee083c78349198c7218c4305491789ae364a1efca571742298c1ef8bcc922b086c794457583a20e542ba4913839a018c70c47718ca202fc1c985470506) (ReplayFast.packedGroup 6 0x153477e82d3059e1ff41558e7b1d7202cc1a0832706151cde55c8b49044a2742193c45113460c9c1f786490e6d1d7e5a589d3044a2aea369cbed059d153603b80f901f6096c2c6806d043233ac02580f3016202cc12a8ce9180a3a1a259ceb713b5100e220843f07de118203bc07707b71e4c29a87d910c50e9673087e110e620ac43c88690b9a052c2a642bf9da22c9215ec49f1a0501de57783ab00ee14f429d8efb00da086415e8c0512110af603b858100f215ec29e853b067608646c38caf019607f46da84a50b3a169c30a845d080622341ee885c80ef01e410c8efb00da33ac16982cf05f2137c7238a5b19f61d7c16a805d055201dc65d8505094a0f0c090cf1710c501de0368efb043233ac03c82d309be1fec67d8ce9049a01ec773406d857a0afc03b806d04320be42ee80f5016202cc5f680fd038604846868bd70cae15fc5128646857f0864036807717ae0af410c806d0bba195c03b82f90afe191c6258f7d0a5e097215ec06d0cae01dc10c858d0b1e140c78440cd9c3603ec1708c6a80db0eac10c80cd052601b20c3c3db1b3e2e62066c18700f2303c10c855500ee23141d28ceb057a033473d8cd7049a016415f8187181e01dc46283a5066a041215fc0b31b51033616881b101990af615e82bf1be5080611189b8830f01e403b820104320a740c383258ffa3cb475a429f9382089454c4187816202cc5f682f901f6061c682420187560802144cf2d0511080614e807700f208642b28efb020a33ac2c682d106763014674811701b63cb4259407780ee086429e853b0abe0a4c14a8d0d1a1e327c10084fb064a13aa0c3c0f901e6013436981c280ef086414f81d302b614f429d855f05f23b4c17082931a1e327c67e806d0402161432386170eda01dc0c3429f843214ec14f89ed1a2a25024f6c53d0a76157c17c857b0b02160c6258efb1a1e137c1684941853e14f410c853b0abe01e42b2825719d227b472e89bd05a239ec1528f2d128127b612b8ce9053e14f410c853b0abe01e41d58efb05a233ec2658f2d0dd525ce1138b7c8dd72de45c38a11164a1bac54d42a193b22d541198bd0853f086417c829f0af6160462584fb1a1d0a7e10c82bd057e14f429d855f00f2228c150829f1a1e327c27583ab020a02bc1978edd1ddd01e610c82df00f122ae22089ed198501e678d825b1e3614f429d821905f22a7c03c855f1d4e07e46878973018e3b540d88efb115616142be8647185e095c7464ea79e1a2a7c753853d0a7630142c18efb1717157c1684a9f8a7a14ec0828e5d153e157c2c28e7f05a207e46ab46d382423432334c44107de330a259c4b30cd22e2210cc6d30a221b4c10c894c928f2a6c47e8b6e92832e2c5088b8715362dcc2558025128d1b4e369894104aa33a2369c6d30ff93afe13581c2982b04840e146d384321b4c601891e9283305457748f38dce1fb23afc24f19d10c065b78b7314222e245bc830116e912ce5b78a1117122dd425980270a721d7c4a04217972629541f48bc684230194108821711e52c464b1891e91f323e403244f989f2160429d816f16213056369896300ba086475f850d123e13b460a4ec980de34325f7c6570c112e5e29d8d148da71e4c12d86d28d9f36c436746d38da61e4a4b2c15d1a7e190445646d395de1b4c12b8ce88da72e5c6e982190aca1b4c4b24b9784323b2256fc6150b59086610c8f1b172e086412c8ce915be0eac28883471c12090a5d5cbef08392e965e88ac7175600144ec4533993e14ca5cbcadf15df0eac082481b9a8e206c2054adf810a086228fcaef0ff90866787808307563bf428f4213843226ec56f8213151d22be5d288af172e291a78cc1d31cba39da4e3c9c708153c3e78782f0885f118421784068aa3195c2a8858a9e1f0eac7874f178fb62174327817a9e1f143431e82ab12853c360f88cae8d131a245b74f09852a327a783c0ff01ee070a238c4710c8d1aee32b86ba9ddb0794032804d1aa60152698c239046e34c252dc2b503a6015452d8206983b18e42af8c1c91f3248c10788f89d6b3bb459249ad8a0a1292083cefb020e0b4c0638293002d268e4ec8ac7044a2d5210cc219135a083c4d1491b92363ad2781c233044e268233ec08d0cf93bbe0578eee923f247c6654ef99dba3bbe54688fd16693bb64e1822515353b5e4d28b1a9d930eac68fc50d1a3d229e28688a69d83000c30043978c720e5a6f5c1390266005a2a8c5510aa637aa2d0c5a1193d19f6012867c9d670e6c2af84ea92cb2e1c54d8a1115ca12bc61384d1042a25924d5c229042226aa74bc1e5040a308e0328c22955339ec6f942659552099274ac34700ae06221b3c20700220d9a746c1b7014e2fb2744cc9107bd3a1e17c8bed002e070c09082d29b5f257c19f426b86261c52062c64b0b9a03141354ccf8c9e333a6a3c40b080e10c422e4c2b9856351a44ac1e7128922365b28895089222324dec9bd1b5d3a0e2cd85c6915b317c45649e18056278253bc16114ed26be1ef885c8ff7155c75746cf940e2ca458d89150d9e2b5a378c8110fa21fec091880c80af015c0ae83288da7020c16b451f855226ba049c51f01260dac3698e14808b0664022439b85f212942af8c4b1dfd0d561b583550de20e6a60ac7fb101a1f4460a881097af0b8c32b86bb1b82162c304855111b5)) (q (ReplayFast.packedGroup 6 0x57c30382ab053a0aa402284910d9d11be268821508de34d401289e28c0f013c1978089003200c4155829d15ea3b7406689a50c0e1dd257ccb9b134a2b1a57aca95134a2cf2578ca0b147a06645aa4aef8aba0e22570cc7704f12a7e54489a516652a4619c83ca950f203c3d3839510192a164108a2591ce14fa3c9cd871acd190e5d383e71745137643284ef10cd024e22d89a5165e2cc456c8b3301262be2129cb39134a2a42083c15f020e289419d825305ae190c25e8ef31872137c219882110d1094e0af8a251872137c26e84db067a1ccc25e8ef3020e0b440de8efb04f20e2428f82531e5a0d8c3c94a25944a0ce4083832f1e5a2a0e5c38b73099e1baa13bcdd5009a374c065827694cf07f42524a25820e2892321c10702be3cb43bf8b24820f057c3f9864305e2057c53d81d714ce0ce4019806f19c6236431980cb1e6a041c24f8d3294cf29ec178864303ae01bc67183a90c6623640658a6694f7057c3bf83cb098a0ce41978033011201346f7853f0a4e1b3a533c07b067e39ec0834a5b96822b845a68afd01262d12464c4a3119128be0078c8890df102c203845507a51116222822717b22f441ec8bca8c87057c12b8642888b21bc43884ef088a2f4235fc79b0d7d282647489a50601190e32e82a9053a0aac17882f905661ff431282c505860f1429f8499094e12742628cfb0d7e02bc3bf8d7519da032c19f80ff1e0e351c42e864307bd23d673d84e912e11afe5468b5b162e28f459a8edd0052393c5e783028c0f165c53f455187aa3a2215fca9b16de2c94768896082bf0124303833d0aa21afc024833d02be09241d3838d1e5a0afc03c46bf80920b540af8249074e0ccc1c6805d05e235d4479886710c639d46cb460784ae057a223cac911fa2e720afc25d02be195c024833d0a7614f468a82ab0c0d0d5e39c86bf06ad011622389f711ea2a0c53f8a851456011454a46f19a1e37020afca2f0f1a012419e83a706660e3402e825d0a7616142be853d02be245475986f082bf14f4024857d0b0a14ec0008339067a0e9c199805d05e20be46ba855f0c8e083c2d482d3036e06c40af8c47141128be000804906720cf41d3833300ba325c6ea87fb009a0224007825d0a76161429e88f9145e321c25082f105ae383c74183d5128d28be2c286471aea2824512c3cb1e5a3b443fe4a0985aa0aac4e38120888f26945978b3915b2282426782151c4510ae223842a91f318cc60e41eb893607aa2f3c5e71a8520e625188388423084447c479983961e620acc39319c901c60ac80708327184c0c949ed80fe01d400b49c183ca308a2b8c6510ae1250e3288cdc8b6719442d949418a423142484c22117f5234e51b8b1b15023a1459648c59c82203245ecf2d164911be268846e8093000402488a9805e21e628f80b4841f14f46878c9f09d50126107853d0a76012428688bd1ed216ec4a1466b904619ac3fe46cf967e2bec5a48b4301262b72024c20f0a76000429e804905e2157c154829d0556012c04480330d9e21ce19f80af1df11b3e29d853d0abe0be42c0857b09f6304468785a71cda26ba132c8670b6a2172024c0010a3e0994019833b0112012402684730d9d1f8622e8bbe8d9f18f40008d1b1a3e0b5c2a6c6111649099668f820f0a7a14ec2b28f2d04ca1f8419f86cf009e39ec2748209196a15340f447e1841e000468f8f2d0b0215ec27d8d0f0fc21844434ced715011f8617d85e30b36312c3f0808884cb347c1078f2d04ca0cfc0578b248fc300c415842658002352c04480310aaa14f429d858109f60cd46878c21191a07041cd8e6d0b460b5c13247938c221d3e58e8b21163e2b5c0498af68c23234c3fe454d986207f476d451f801a2ea21e5ca8d134a2cd2128c01704a21e5c252430197362e841f38a4884cb2c943a78736841f163419d826500fa083c1808183030a05fc1e5445b950a2a1c5368a89012629ea1e5c0010152237c193cc590169083e2c68327180a099419d80010602060c155820e87870274578420f9df21ff42a6820f0c221ed2180c2650b1a0cec193850d19d630142ef82d906010c9e2c68ceb04ca01cc03e8ec70a0a13ec2ab8d6702ae0c9c0c1879303d611cc25281b9052e049c1e183cb08b6223428f479384ca1634675832705c2258a193c55700e601f46b3832712c61db623983ab94ce233a193c0151b5109962c6833b04ca30141d5850d064d083e1078a2f1d0a2bd22a6caa3041e2ba21d5c58d04ca301419a850519d600041d5865b0912163c0d888a3193d0eae2a683aa8e6f22a43ff454d9be623340de83850ffa33241edc8630fae1ed21d5c2f904ba07646f9802f036e31e2132c58d06760cd42868ceb1e8a00043908557191a099423981bd1be60c9e17882d70603332c34442658bc60224017825d049e00c417d805d04da099416a82ab1b42351c09042659ee23cb4180421985563be2066cb3d162a2a0c4c68a3880f31b9c40640019936000203bcb630fb500061ed850d000101b6171871c800301dc10c82f90002056c066800103a608640ad807700da01e412d82550b1a33ac67482d31dda33da000c07704b6153403c83ab0ffa1cdc193807900ee0954674879307560864675806d0a9a3bf41698cf71a96000413283a590f2192c1d2432780f201dc054825519d20eac10c8ceb00da) (ReplayFast.packedGroup 6 0x2dac0008d0d05aa02c4054815f0236110c460845f060e09541aa872b038e067c34b868f1e2605e20afc2f1100602a4155875307ce1acc22288e88053011412980f301ee0ce4197802f042a00a44d380b10002346c319863f19c20e2448a842c805308541f2804504a603cc07c806f01ee0ce46868115023e15a40b682d71ba609dc6438a3716462c4c0af8259022e132c2cc8a8116562c7c01486a482db011412980f901e601bc68685690162000407b8339065e00bc3c28bed0da635bc2f2816d034233ec5278e1c842b0114129800101ee0ce43aa825b16922b745ab8b59042a2a323aac04501ee0cbc1298339005e01bc07982f105f203e416181c3062631640d0816d0002096c70e475385561acc20242198c7e392207bc04504a603ec10c8db101ed0866154804504a603ec6d882188d7f011412a86be8e571f3c3ea87e286ab0d54676890f19cd15a608e8c1487cf1fd4452421984a6086407bc04501f6000412d80f687cb0be416b892284a722a40224121947a2cd45aa8a8d07ca23f207bc869153e094c090856901ed061e4578a4707ce061a379c72b10191afe13b8e548d670be45f68d6f08b910c621883d28c87231c20384a306b60f4a092c12515710c0653583010c85041e7a081b1020d193e03b88688a5b20b420544dd8a5214b21c8c39109b90bf61e382fc82f73c8c0bd4627806623021c8c7c30f920e4444245b7900e203c1c987a6846308c41118abc8a732ccc5448b4f1d0a28ea27bcc4d1b4513c64b98a98824b25845c8411982320492269cb490c4a0e3a267c40b092b1e5c20344938f421fbc1ca87ec891b0be42ee83c488b7189c456442d871e2d221aacd3715c100b601686f2860329ac53283e517b90b961e2853e857f124c08b4217862610fc0538dc482f730bc323415f91d63642066c45f18aa101a03dc24f14cd012e2ee8da8808b01ec025832f06760ce4066804502be2dac54184d31005033603d804b06760334470860d0b86376a07bc8031cfa21ea03dc04b00f60cf407b860d0bd6057c1e5804504ba2084157824f11b6132c15f84d31006398c24686771a6a2e7207bcf2d00f60cf402582be80f7057c022804b01ee0f2c0bd845b09b213b403d806f0c7e0974410852b049a36a410b828991b6396210bc2d705c905ee6d883ca81ef057c1e580f7015e3bec037807b067e012c022825d1042093c2198d6712c60a4c38e82891cfd03de22d83ca819b22f4025c2ab0552033402582d5008a0d5407b833b1cb6057c019842d0676017419c8f3316d621dc327817b0fc503de1aa80f700960b8c4b1804507aa057c066833d08b63ccc72387750c7611841808821119622dc21f888d10ca15b410b427f84fe1ffa249cd9111990d5602580cd05c6011435f829d015e0cec72d825d02be00cc21680db0bd6124c19c83b509ee2afc057833b099e125455889ff15820d5408b8ab6899f27f455e8aaf06aa045c55a4495896202bc24a84f1099613442678c8714e1125625887550ea61d8c62285b7092a1aca27bc539004a00a44f289e913e227d42cb84cf044e13da29cc4b503c6378c06d83b50a7228a45fe8117177914e625a81e30d5631146f18ddd130612545b3856d0a71124e057833b15961f1c2498025005227ca249cdcf0d52124c5d88b9f142d1f1e5348bdf131a2db238dc8fd004e2782379c0250052279a35fc04502be012c066825d053a0b8c410824f049a03dc4b18a330efe01ec03784331e4e217207bc15f019a011412e882105f602bc19f877f00f603da354c4cf1b9d13763e388830726226210ac569042a200a066c045009617ac15580cd065e0cec19c8b5714162d645468b3f1692309c74c8569099e37fc35440cd8f360a741548edd019a23f44fb8a93152a29fc3798c6e81ff258c5f4833e81ef1dfc410806f01fe03dc1268017091f047c20389ae82432a4c4d28b3a8097012c0af882102420ce4025804504ba23345ac8b49151a282c38d8b428243012c0af88210795012e022815f091e012c19d833916d62192025c48f008a057c025833d10ca1ff473184dd134a2e72025c04b05e2032c03d806f05520a7415582d5008a017472388d91b5a005c65d881f08160482247c2f105660aa414e82ab147a2c5c5468b5b091e393a025c45b053a0bc402580330d7d012e517851f01123b9c31f804a8d7f0aac14e82a90d7e0bc24a0c4a112e91afe15986be91cf0f5c5e647758866208233ece2f1b35087e2568599043d041e499807780ee1ff2022c107008a1dd405788e7098a19f2473c775020e01140af88e7067a23845428a7a91cf041c3ba80af067e12f40af877f12d628cc47388208eeb041c02283cb098a0cbc33ec33b067238840d5446f91e20eb213ccb5b166a0f8c5aa404585560114083827902be20840af80330676396c21684c5144910b628f8a2f1dce1cb213cc045020e0b8c0af846f0cfa0cf407b8e5b104209e4473842d190d19f62378045015e057c678833f0c0f25044aa446f808a116e0af877e808b041c171815f008a0cd419e833b0c0d011615483cb065e041c02282e30bd6057c19c80db04ae09dc2488a5b08b611bc500867d15a90116548815f008a0cd419d810705c6181e4b182571982024a022c15f127e057c02286070a4e3cd419f4607865e0f2a022c10705c6321c08385eb0a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x342c63682ab18ae101c1a4834506e20eb23d1c4610f0b09e43ff47759966302a3b4ca8f12c22cda3b1ca8f16ba08b44dd47559b76342a3a9c09f129d1c7e5378d488e2b1da42fc4707873a35520efc93d03bd0c861908cb489f30c141c544b7896e13e21b8c81f06e10e6e1cd82d28d4b1a94323430581a20c1237cc5ef17211afe2fa87fc8d67141c0c446a59382158a34bc5a70f7d0dde49f8def03c50dc618f837706e23cf22d5cbed05a512be3e684b9095e2e9a27cc08d0b550f5e27c83d70d2d0f8e2d18c8087bb0f8c1ee469795422aaa27ccacf15862a921ecc99313920f644e743e38d2e0f8c27c469791ce2e8222dc1e517d2019420f863308b515ce27785728ae313bc2b8464f996e080a1ebc3e307ae2b12320c7cd17b518a617780288c072b344d28ba088e318e431f864108e1149629287148a5f0b84014437585f60eb41ba88f089f30f645ca43758a4a0dd475f416f89f205bc5cb852e848b00042b287a91a5e20520f1c615088105be0f1852f02de13e4122853b0a7a179416c44f989f2160c29745e58abe33f227cc23f024213e4000854d9c621e92050c09d014114ae0078e3e89f3096c29744d380021842153c0e1139905be0b782a7172e134c0b7c2a709f20a9c287816e873706f44eb8e8c854f0e6c00081e3054e091416b853b0a7a157c1668295193e1c5c74882f913321e9412d8e310b0a14ac323439b89a60a9e0f1823f05ae05bc27d85050af6160429d8d0f0736157c70c85a91afd09864e580e11425078e2b281e3054e153413042a79d4215942f2426193862b945b78b8704c20a9a2f2cb1b15ae2ca4540895b1d6116863ec87aa83c714440f18a730a9a1e342c18001164a270c5bc826101ce1e8a2a6c25703c7078c269452f847e05ba0f1c23f03c5136e4c2870689a709140b744ad8fb2203220bc1bd1d190f9604f81c2854f12b4484416f87ca05bc1a28d93196e39ec5f489810aae18a46b382a7027206321f2c41702de370467e8bf705b20f9220bc16f1b822fdc153cf2d07c909de203841704ed09660ec8326843f3124299416f8a1a05bc32d821f098212241d38ec704b206c42c782d71daa327a12cc16f074e196c33080010a99087e0b7865b120a078c0b78489074e3b1c0d88ceb05ae094c16841e382de0e9c0b7865b0cc2094c29741bf896a22fc0f1416f89b6063421681bf0a06137c10f82a709a608142bf8cd904b205ba10fc4db031a04e409e84750a0a087a2ccc5570f25087e26d818d0272140c26f842d00020f9416c8ed30b3239ec103834100220e3405a825d0492184410f80788b3301ec66c452f82422c944e18ae5008214ba281c1210ff9136e28684da89a7140c35d865719aa33ac2c78c031dfe1684305416f8cae24643058c4d02de134c102452f96de2e245bc80e718a514ae15182a50aa2271c3ff44db9e5a270c10084db066e0f9226dcb2500022de407387a4845f088c117899e89a7093c08943bb8776101a08ac7a7101a2044462880b03a237a206cc0d9022912fe1d38348891f1e841c987e688eb1304185444582ba35d47bd820884b3096446d42a78cae0a9a0dfc1b5037e063a218c3311a7110b60d98cd0854f32c42ee82a70c1510562a58798881323f44df43e7933623f44da4171964a05c451e42019d6a080475a822f043d0f9654d89a516dd0d564e88ab91786296457643078712035467b4229951226dc1148b2084f7262c23a8b208243048453940d78ac2035c13d4277880e102c20a88248227137c08941978c8e27ac2f440538022004c790805280ab00440cb805480cf008403342598a5614bc30042539cf60d0210fc9b904522a32090c9ab0241087602a8cf6840308044d042158a92337a090c21d134104462ae838281f7117472b840881f3043c0888b6881ef1ed41c9885a81e720c43d7406f878a2552016c02d03c501262b08298808b102c21884068053000c022802f00520484129806f01ee0cf402480f901e613f430188db0096258c0f5882081e7011401480f3097e0cf4024894119322b8441040f9808a00bc014812104a601bc07b833b01f2180c025864e81f3011407980f900de00a425f8121067a012419d802f0a2a326426d8e8705e2193a07bc045005e03ec0148045067603dc1298ec9022a123a0afc4610b7e2be2090c0b10a3d03ee07c887881ef06e40798ae6805300a4129804501f6057c07b80af0002085472d877481ef0484197802904a63ccc02280fb02be085472d83b501ed0486022825301e603e401485eb005e0964710821f04a600a412c8e211e66048212cc2a904a600a4799806f008a03cc07c82590243118409042598b86384c203811f1a19087e0a08e2f0df204544948065129624c4490821f1245086e0018114842b170410a415f808a00bc026808901f203cc686802902be1c7c10d415f808a00bc026808902be086e12a8276842b170c0d5415f85c600a207bc00109a500a6022825301e603e4037800101ee0ce4017802902be343410a825905ae096c10d8b7f1005096617c85691af1085600080b105e23a1c31f877482bf094c037815f042a1afc6e94215808a03e40798dd51a1a15a4058802f0da618fc2f28cfb02db0954676415f808a094c07c80f31baa00a40378d0d0ad2047c08a80f706720cbc017805d05e20b0c12d8d751ade) (q (ReplayFast.packedGroup 6 0x25c41c08987000a092c35c86a703b628b40cc89fa8497092c39c808d143100164d88b0d140a29f458280e100090e0612f801997aa2b1c52e8b0b18c22eda003c01905c2001a1bbc1d50311001e00c8007009213141858033001e002c15484910a7e24fc4648523041207ac396816b18da0dc41e883cf080607546e1437186e22a3200cc0070092131418580330032002c49f8377040e17d439682f105662a340ed86a717ea2b745ab893513710dde00380490552131429f852704be12443bf8eba800f0bac0034375976a2aec5848bc718c229521b8ca3d16b631a45a840e39376038c50640078092131418580330486079400582a905aa0b7c49f820b000e131418580331ab638c43da40079ab6131429f8527127e23240bb81bd036606e4248830b0066003c29a832b0e3e001c1e883cf0846330c20f84430b920dc43ef8843029217bc15d437184be0dc41ba812f0fe10dd62da8bbb06ae2c3a1b8c99514be298c5288a2d0b6a118a003c53506ee117c2438649000e2d445a18b55084a28f2003c45f06e221b43ef81c70896001c3f187b886e3114c52e8bd507c22f2214cc32b09f20eb213cca97180d085e0f98d6683db0cac69c41839ace082a02bc8c91bde04441c84049809212f402b823d024a1faa07dc4af0f9a2aac2558aa681e3023c0f6404981f61484322863b0c6a18fc02b8085009224fc4648743042e03c43dd8d3304f2060c0c280871a7e2124205833f0e5a1e541bc8ea5079909e602b80f101f6085c014820d0a421d0c72d808104f20dc2078c21701f618d402b8085009203c40bf818500e601f44248375067d03c607d821700ae02140248029046e158431a833f075a03c4243421781f614843a18e5b00ae085c07d8087030614843a180850efe3be210bc0fb0a4224fc02b8029046e012419f879504b6015c02480fb0a4224fc3a1879f094e095c14c83d5067e00a403f8075041a02141548217073a158c12f8303860619dc38d8aa2842f18ec1d6845d06f2085a14cc2650c050496176862882470c141c440fb927e015c04280fb030601cc043825705c20aac10487c91df103ee155805700520aa411b80850fa9013e5dc8c350dfa048c423404980ae021402b8825066618d409281831cd2021c0578049063614843a183910a71012602b8125010e02bc03e8825066618d4734818502fe060c27085210c8a013c02482990f4e0e040e1831301f51a2e3fa88fd0d162a2a07dc5210c8a23243a1845d01f62542364c31303c5049602b802900fe08dc41283330a4218d431f87070d920c6c22c801517560ef4092445980fe27b4126849a824b00a411b820d024a303424181b10366117c20e8273078e1162092c39102491c1e41285210e86396c02b8029041a013c0248706904b015c04282ab104a015c04380af03063be237cc6f91571209615582a900ae00a411b87d584ae09d43ea47bf8f7e30d240ac6fd186a211c0e385cf0292192c74941a7860a069c1c24459849a27b21e6c459079a22345a9885c900f23940d34085810a200e04180288fff083472647f5945623f451c47e381c227621e2cf6f13b5015e1e280570f87096c53c40578556015c3f185130f8503de07b88648fc70aa402b87f3047225540f587d59c523be23e4c2750e591f1e48d85a0878b0f143e1c0570006181a1e2c2ab00ae144c02b82a905be1eac4aa8523097a37bc464865d1036328c00183c48f7f0f2c30185b512711e9e1bd85628ed3246c7264707810239321eec3dd00060f8a36bcdc70be9138e2358d8084c3393413089611abe268224dccb304e511fe0f98016832b065451f427194da23f456c41439696287407089d280af09c40a1893f03aa0d241a2839d00ae39da1b9c1d51bf1050e15582710ed2095c13881430552090c3d3827304ea11fc0de863f1849050e1548ef902861dfa0cac99701c227ba0a1c4e304ae07cc12d827105aa0bb415487c7093600ec66b81f103e6079446485350e0e0d243da86d7032a253c7b9826b06e6005431f863b028630b43df46d7880e0ef46b388650a821f6c433885b107e071c328846b017e39aa0cac195135d050e1ef843d083a210c221814310e2192c2e782bb0dae1dcc310419580761f0c00b8cb307a2065405347c784b60aa401d88c9127e09c43cf81771ace06e40de8e670f871c1c1de83c708be1efe504885c8f47075c537476987520d2223fc65905c63d1c70142e588fe0b92383c70706911d8e76c8c0c8bdf1b5c3b98f39111d0c0e3b1830315462e845818c61171d0c0e2f783031566397c53e4763945a17bc524453199ae14c4478427184ae09c2190c3211c11138e162834482cb079403284a102ca317a1b8cb350bde2a32138c25b04e10b166908e7a81ab0e141c180d509c5089e1138233131109fe3b1876884e31efc1b882710552118415582ed1cb609fc17682c484ff17d413a87a304fe3ab4715872a8f7f09c4154896d0f5711843d4ca0902bd09c615482710486353c01d824303e60aac205840708ba207c42c842f1966085a138c6bf04e20b161718dc684e30aa41558407081600ec1b88e130cba0bc416182c5078a1a5c138881f08ba21646dd8cb7042d09c632e81d904e21e9e3968ef884e3351c138437185d60dc41548cff1a160aac1708dc70bea09cc3ff872d1db90dc6154803b19fe) (ReplayFast.packedGroup 6 0x17ba02ac53b01a6131412d82570a6a0bc417c855f00aa13ec2c185810af630441968d0f0c2a167462585a301c623ec2448ddf036206cc6f98cd91842081c1b3803d0c2228f45ad8a8d1686282c07c84b91239038e014845d1706050c4d185a080ab038c47d82f101c60aa414e82ab05661594014825b0ffa0a844c3805508a203843de40e381a6131429d82f10abe038c185846100160df42c884a10aae081c01485590465038613e80e081c70bc406983ef183200a412d8257053a038c1a388f5030f17d42a640e387f60fbc2628e390b2211746ef82b30a76096c12b85851c3218546338029130e00a4308805481a70124014825b04ae0aa414e82ab0076038c2ab8cd90eea06e40de81270bde095c024878d19b2034c4878cd70aae0bec17881fd1a1e169c2d183c91822161448640e387360aac15480490052096c29a80e30a1a12fc230819481c70e6c15582a9009214ec29e802904b614d417882f90abe13a411383010b0616042bd8c110b46184c0c387370a722bd43e2888b0896038a180c02911f60652113c25b0a6a343c1be84fb032b09fc1808a41044e065213fc5bf0e6e09fa274c53d0a76157c17c846108be0e9c1be86130c890df61d3865b0a7a343c27d837c87370aac02485ef05560aa420580490a7a14ec178855f05f20aac14e82a900520e6c25084710cb60e9c1a4857b1cd90e6e024853d0a760bc42af829d0052096c12b8d0f193e13ec2c886d3104e13a41cd46d385560aa420343a59cc2333c1d246d19d8a0c2a363c247048201d44e0820a859f177416746b98a021ad60fa824081d3073407446a7866e0ce4123469784820cf411f467990c62d9457c464598220d22274c4fb09d20d121e2c5111b26090a070c64501c20f144d046779be207e476d46698b5a083a324c3ab19b1125624a846084670e9c2c88467068d0386112823301c227f2322ca21124a263a2f6c5ed02dd18a613e845110550c8e29e853b079a06bc0d881b3192a1fe46878d6b0df60c8a303c60716a90a9e16381c2832b11842d081950b7e038c122419588a62904483819507d20a9a303c9d901c2287a23fc1f90b0a15f41cf8e191aae30bc23f447188ba1e5c56f41438286038e23880e287c70f8c2d38cad1a1d105e0148077082d17be29e853b1c8916d62ee8eff0da600543ba456f8a7a14ec2868f6917dd158e5e283408a5f131466d830b00fa0632237c33108dd149e50d8a5288730fec48841418a26183206cc43901b20502292c84110d51486422880680a323c402844bf8a1a12fa025c2e30095141e291869685fb058417e44f985be14ba270c1bd1ad912de30a88aa8647127419143978c7e0e5a257c6150cd112ae28084a4883f32141238331083d0f5e2af83d6822304445e244a78c6a1dd218fc31f024512065c98961157511fe2af82ce854f0a9c50a447181ce03944c844179636281c57b89b3165a12dc59042cf882e0b3a218ce370861035e36880d688c7320c3da442587ca359441d43e58a4a0f9441d441b83e23a421f0c4a10bc23bfa1ecccb318ee302a1ebc4171af90f466c381fb0c7e346a1e7c07d00e6005a1e6c63308e10e0622985be86cb26f464c8120831306246b08e1f1ac618e431f85270a1638620edc3d711fe076c357867900d60f644ea42e58abe35f2116c24d08fd07b6649818d00fa141a0c4cd6103e2093411f82d100fe2fb2092c39d1499001e0c4800505da012400384c50c0e06d419b832d1e82015c4934007800a049417182ed0092131449f80071c5a1afa0c4c049098a001417682e30e5a001e29f893f119207ac7bb8176800b0124003822d065e0ce412b8005098a0b8429f893f0922321c0f5872d0d9d001e12b822d000a0aa402484c505c214fc464893f0f3e1fcc29180070fe612442628cff18da302c334872d040a17d40c48c0716922a1c0ea8e94831333fc30e8491098a07b40ea8dc3031217a40ab82e512cd0a6600a812707820d92135c1b904d60e12125c339066e090a116c2eb000903561c38e7b01a90446182855d180d01461c1838500a23c72002c0050fe6001411c820d00920aa41968337092204445a48a3d167e2b745468b431b96385c70a411184b60124002833b041a0cdc262853f0a4e08e40f586fd186a08b402484c50a7e08e40f58c350c960cdc464832d0922044419d84ed05aa0b7c42385cf04960e0443a84691d9a2bac3bc87b70d8e1eb2125c53f03d630d442385cf09da2ee42288dfa845b356c49c85b5161e2b3457589791445013e0018258800b001417882b300520aa4027825b053a261c02aca8d16ae26e4116824a809f1dfc002c2df0092131429f852700aa090c197833909220174002800705520b5402783810d9e30d437e864b038e21d460b82990ade21921c0c38107de32f21c0c419083618cc745429995da294c5d9881515723104583404f80ae013c5a4424b96b628f454686b5162d015616f825b049608dc00380051c120d1c154893f041601547148af080ab004c0f2806508aa120402a424b85be001c0248237000a382418484c5068e24fc3cf84910416004c14c40058092131400281eb0a7d00160028049098a097c154825719ae1e7c7b98eba800b07cc0fa8237041a096c00382a90092131412b88c90a7e1e7c24881770a2e06f40dc825f0612359c73383ef1ef2))) (q (ReplayFast.packedGroup 6 0x6418587aa8033001c0168d3105560a7417582df055207640038511048601d44be863d0a7a095c00180551a1e11c42d684e108160efc1f2832f17061b3c79f801880ab0f54288863d041a154c2758d8f063a0f6c37c402d8556001c154853d04ae0e9c1cf85850afa00b412f82fb0f1a33647b981f50372343c2d181e308ba0712016c3a70556001c16f82a90a2214f4016805501a6092c3d540d38da2390a02ac02d1a1e15f42c2839f074e0aac15480070a6a015412584ce80ab0bac16f81e5058a059403285a3080a110c02a83a4805b0e9c15580070552144412d802d08c2034c12587a881a708dc16280af88c20e04037c607174900b62658007074e16141cf82ab0552144429d8565041a096c12b853507aa01bc125840b10b203ec77c84470606280c27a87570eb21bd43588641005a2a8a037c4a105d60b144e084e70c2e367402a813107490156232846908d6227a003c055000e01bc014833b067a0cd4057850d09fa3d0c25e88c900ae2a7c39683ab02ed02be02a806f005202bc76387f2815f015403784bd000e14d43f9853b09f616042bd84ad005212941088c4b1a122c42037c00701c20154057850d04ae034c7a081b30cb20bfc0af82730e5a06c44998121097a37bc0da8f4304b61e7c03781250bfa105c6ef8b4902e2123c3e9415f8a1a12f44aa879f091a044a070c1c100aa02bc27e850d01a6001c4aa852311922a1c25e879f1bde096c12b853502be038425e81e50226019430081ed001633dc12f8177037a1c7415188ee83db044c2da82a305261dd467b872d007a2a244db8b4f02e219d20e0c055015e143406984bd000e04840c38def01aa0e420c3c229045e0a7a07fc1b11da902be12b800700aa1ff425e8365024214ec27d857b094a02bc2f0811281a701540698583097a001c12b89550f3e03fc32c848d0226140a057c0af0226302c0de8ed481ff015419b8583097a23246f7846f08621cb40dc81b3038208743b440d380aa160c3f940af9e22300a02ac18701a603fc02a802904063d0c54380071c4214bc0574187800e03fc02a80291cde31d46f0807301a6095c48a84f70cb207f40c3893f0722335c67d4187830e08c42784187969a2a241158b2081ff080c02a8029030e39a431981d51b3218d4069800704b6095c464893f190e245413a80ff055e0d640f640ff8e5a03fa0c3c203000e14d40c380d3127e232402a802900e6001c12b820719ae0eac5278391015f0cfc0578a9e84071ff40fec007122a015401480d304ae07f40ea893f190e33ec6cc83ab0c7e302a0fec055005201cc003891501a6095c49f83ad19ae081a0edc1710fa1065e1958ba480ab001c02a40ff9c7a2042069c53b0a7a001c12b80ff054a0abc0698ec71a12065c4be818d00e601f43248dd3122a076c2de859f08c214bc0d58cf9015e2e0c5a9880883b7001c48a863d1a1e083c18e80af118a2d220cbc00701fe0a9429d853d01a6342476382af04ae14d40c683390c92193c0c3c9150959057e13d87a481ff14ec29e800704ae034c763815f054604f46848cdb08c2061c0cb80ff035624540578784832f17b41a1418781a63b1c0af813d08c2336c003853b0a7a0a8c68481330272095c1c685850afa1dd40c383331ba6259448a83dd0489061e069815f0272095c099857d0eea1614763813d08c2336c003853b0a7a0a8c684816b04b626f40b7827f03ca080c74b8065007a0f8c0ed415f81a63b1c003856f0a7614f412d82570562057c31e818d00e601f43248187032e056c2f28d99052636a44ae8e7b035e06cc05381230696231442b8813103a0db43fb419784ae001c29e856f01a6057c1588ec7031a061c324807d00e618f40b58df11ba6065c197830b041e101414b845d002e07f425086c906ba23120fec8571009065e2038196830f192476382b1031a01f4039816b122a1fec73d8203067e06ac1498123030e07f43148e3d1af507f63088e3d180225641f78b4a830f1f043088e3c82bf001c15880d31d8e14ec29e8257071a16142be818d06720ccc32489650aa2057c1228c57023220e422e842f1c320a6a0afc2b10aa2084448a88f90c9e191c14989c702bd034e003802900ab26f43fe400781a60aac00384fb1a1e15ec2c0858300aa096c12b853505523b1c0b582e102261e340c380e10676065c00185a2832f11841ef85bf0e6e1e6c3458b36830f3b1c0c3833b092a315a0c3cec701c338c43e340078556001c155825700aa14ec2f780e112fa3b1c1548197030e097c2ab8cd919ae3dc40dc843f038b2e0c00c418780aa061c1708dd30c4a1ff20cbc055030e01f4039817f030a0a7417082a904ae14ec2f780e112fa3b1c22e8461062606540cb87fb11da1dd47134197853a0aa44be863d10e60cbc1f78668832b118414c8818830f0154170825b0bde03841a38be9030d03862be858500aa3b1c12b82a905c2038419c819518ae1ea20cac45d085e38040a1c6111df1038602a8ec701c21ff44d1813188a2218a070c57d00aa1614154853504b60b8412b8cff19b2050c1cf8ec70aca110c23083ef061203840988e970d7d03860b586b3038a0384667880081c306540708370832b333c3de41438c3a3b1c1a2814318ae06520a1c45d08c2216424a842f1036065a071c401000d015602a80d38556001a02ac0550556) (q (ReplayFast.packedGroup 6 0x2fa423988cd10361c64308811510962d2413881e701e5019664780a51e49014e00280570b1a144445382f100aa095417c858d0a2200a41a085051e8a33ac205803b00ca2164029406589121c840d88aa880a7101c20581d90f2e207c13b805302210156002805704ba02a446f806500aa06140bf802f064d0156002805700aa0972032c58d0a2200a402ac3410b1a141427d8f45080e2394422805507760ee418d821e80ab16342058bc508ce304c7c786430cb6015202bc06505c20bac1778057074e102c203849508ba207c21783b900fe0cf42bf858719461874323407f800a18dc03f8073078601f400b407f99fe364c239814280cb015c1d384070816351c12a845d103e0ee403285110a1a0cf4178803b0b32050a032c1d9103e001431b806509f200a44f6809d185501961e2806480af001402b83a70816110c203825d01520a746a388df08ba0ee402a807f1cf20b840628665030a05fc04a81c2818b0e9c1c686d7050a203203fc84511ca0e9c03f82df078a05a4017825880ff00a4032cd930d7d015627d850500a9015e296839f022e312412e4055892a1174217853280a31f4440586f31021011600a83bd175500b60f88d70804b0d8421d401999862e0c10940078016004c18f4005800e00640128d8d005a00142898e6f1e761834123807f12be0bfc262825b0802015c293402d8032001400382ed0d4d006600380050a26083412b8019098600b4024893f0f3e091c03f8045067e014466b89710eea10d417e88dd0722115c5c1848080a30064002802d0986001c28980490482091c03f8def127e096c12b8e43054a0b3a022c007000a144c0168049048e0064261879f048201fc043807500ba37bc49f88c90b5e096c12b85351c420abc15282cf0416060c66b88e3075a06e40d981bd0cb224ec21a8487024e172422183af0c461e3c347872f0fb6213c0e3841102ea04bc444402d800e001429d85131a2a009600382ed000900660038005003201240a040198bde001600282af008a0064012825b119210e45784025800e009400280191e1625b2012c005054a0abc028801904ae232449f896d06120fd471484c31942344c1ec400584ae096c003820d0032011424880051b1a01540168b4915f6282c5ad8a8d16862cfc25c802506d6077a02ac005008a01540038f0b0a5d0156002801900aa095c12d8007041a001401680451b1a01945088a9b160203944bc406595fe2a645078b7112f2009413d833b10ae1aa45be405986762bca022c007041a3934002802d0032001c12d8257008a014600c800500a2015602a800680a30014003820d0d110116043818d18d610b4761823f068204cc09c84bd00b2005c6f780a6800b0064002402d805a0abc0038019005a011434b81e500ca095c46480c5010e31ac0998051008e075409c82471ce212f41ec40c5818a00b400c8045000e1a9c10680d3031235a434440d38f7e3932028c8c9000e021c2168051048d031601683d5000e006402286a70d2e096c10686890c061ed41308867047617c422340559ad206247144051998210c2022c0e3009100b600c804512da006400380050e0a0064002800707aa1a5c0f286a7071a083429a8e4d005a062461a864b0f6a21943618822808b001c00c80050d2e0794353825b05620114464805509da0cc419e803b00a2154400387051df221c43ef89390c961ddc0c4884c80ab0ac4123807f066601442a8885c80a30ac46ba8df11c1e005466640458032001415880070d2e079403286a71e16101c20588390232141c6f882c9058e107c43780450cba07641d6864706f2070a002c2ab00090066003851104ae0064123808700fe034c31e897d00a2155c66c86b90eea06e40de8d0f1b9a04dc33e4051800e144400c824103ca091c03a853b0a7a01442c885550cfe3c742f3885f10b6219c062882280a3001c2888019048e01fc29e80510616034c31e8075048214ec12d825708c206ac70485e71b520f5c65a835d0cf1014600385110032091c03a824100a216441be848901fe3c72028c0070a22034c4be863d0032091c03f808700ea090429d853d04b6095c0ec805501b21554530843700a236a407d80151706048c1978af880a307940328e0900a209ac09180e10849036602a80070a220064123807f048214ec29e825b04ae0364003851100320904123808701a601d412d812480ab001c2888019048e021c0ec80d312fa18f4120807f00ea14ec29e825b04ae25a4189805501f6049610584cb1ad21baa07dcda906ba0f5a02ac321067e36bc6ce8ddf0806015415840e1878210f206cc2e503f20f5c0db8d0f17f20d7a02ac1e500ca1d4c153805481a7001c2888019048e01fc12b83a7073e1a9c2be80d30d723dcc3ba8d0f032611745c18af881a7001c2888019048e021c1d381d90a7a090403f82570a76096c23f85850d4e0e7c0f2806500ea082c36384a10c2e0c4c06985c708c203641588e0f0cee00541b0895681a70f5401640558ea60d8c00a8c2a805b35a44a34019800e144429e825705520a74155802d0c7a25f400c825f0aae1e3466c8cd70e423dcc0fa81b91a1e11c466181c4803300b4155829d000e144429e825b04ae34c4121807f0032164424488b50aaa154c71c8323121a0fbc6f24019800e14440168d31048601fc15582a90a7a) (ReplayFast.packedGroup 6 0x11606380f301ea0e343fe80450bd63cb4063810910c6007412f81311c9621943ed857109de14dc0ab8dfb050a1b9c2d885cb0d8103d6063877f01fa00a400e810901ea095466b87fd1e56061a084c0c70efe00740eb83a901f503d6063801d0efe020c0148e65018e1dfc04180450ffa0b544318e6101ea0e3409884770e76219436f85710a6a08e207ac0c7003a1dfc07e80f504aa335a07ac0c7003a1dfc0418029026201142f582f101ea07ec07e8d0d1aa60b0c3fe8e67103e3cac3af40f5808a17ac063877f0106007401482f10866395431f824d053a065a079c0830efd031e06388630aca1052063c001003a196c03cc00512090116022886700f214343bf407990ce3ccc000801d01061f6c0e38865018e02a40e0825f10c604c471a8078818f0004042801d0382020c12f80ff0f460e347308863026221943ed807988f61cf43b986950e761b7c40b86e705ea067c3c38c7312ee1c8c35e8dd8808b219c03c8045010600a40394079808a3ccc02280830fa200740e38001101a114403c8561018e0e3c4048e4b025e329a03cc01d101a1144000880f0c9a33b412480790ada3652063c37f003901163bf801d0cae155c092401d83ba38a40418241003a218c73084510f321cf434a808512161e6439d86df08a204141c68238803b077471483a9000607747148085020a08c468e81d70212031c68380171aa63bf437f8ce1023618cc02280f51bea00746d48094808b0114079841c8483077471485350fb2218c0efc0850f850776120800103ba159411887db03be218c28880050b1a0e342a58ad08487001478241dd83ba219a120c2310467144441b41df84620774040865b074e077a0eec23103ba08ca11cc285046f340417b41dd83ba08c2119c9531c5108c62698820845f0bb421a422b8aaa077a113c5551b220c1a085c9b316422cac5898ad7165a2c7458f8adb0b2e135c2588226811f023c33340c18a4a1f72048c305070900ae2588597183e369c30c86ed00561bba01fc053075900ae3f281c70216393c2cb810f07d200ac06082f70a3a125c01f822b099a39aa01fc03f0122197a060c5cf0292043c01586e30dca1b8436c877d035a1d346ae8e9d018213342b3851904ce153a116c89305ed08ae45887831d3908a6001832681130214044422786d6146c279421f9cf633dc1a1421398fe1b12108c6510aed083e1718932841312847698208840f1c9c1db4045801e011209cc65b027103261cf80c8822b155c08a420381a23d6a072c53d01c907f6188892e83f308341b241a7805e069a0fac42907f236da0f6c5d90c1d077e0b6858e83bb2d1c28782ed17ed076632585cf0c5d074e28584aa838b039429f40cb81962b820e1c0cb1b9103f604180fc8383193443241b997f20d420dbc0850009026e006809b0d9106d60b182ca834708f4014419b851e0bd20cbc5ab05a602cc72e40fb819603ea0cac01d048d064e4e18b8715ca22845b74191800600720c7c29507c1062661d894283072e0c3f0417781c60fbc295416d800200120b2c0e70559057e695851e82af17dc568414388c6218a088c2410051037e06f819e8203040408840538002014a09cc3a3182504ce15d81e51ae10496002858a823f06a46914119805226e208bc5dd12750456288859082230e7418d84371a820e22080c39d063618d43b140ff8106346407ec029020903ee0418029021103d62b1834881b311541dc8917090e18e4755406583720192062c40b0a0e101a033c21905a50076154801d018a041419b820d0472000406d804900ce0362062c25b003a08e40628067041a036c06c40f3878e117a062c23904aa395412d80b30a160bb400080db066e0cb41858d531dfa03141aa805b01020ed46868e6707de046c795401d853a0072072c4c50091036606c896115d21d444e540d9954629d470689a0803b007412180d91a61038e1f7830a81b3041412a80b104863bf46a98d1d04be31740f980d919da335c00b855b1e4606540cd8b8306ea3174037c0011e55007600e825b0002012407184c51ca6090c1d4853f058a1244291840300dd038e26280e180022892057c5cf0e2900761d480af01fa03d412180db003a07cc686811f0ad2095406c8ced0c7e39442d6819b103231dc5c181970991007612182c5041a036c74080db01c22ebc74c801d0516077200ecac9145a2ab400e89a081b318ec0b640af81b2090c12e826f049e29bc0eb81f51ca60e847b880af049e07d40f9832b065200ec26483cd0dee08b2057c34500de02bc2e284ae81c32ebc74d8e630ad6068c0218bac81b3090c16f8e5304ba092446680d903ae04045f280c70579036612182c501b2036c5d78b4314162ff454640d984860bb416f81e5071a0362037c45d170601ba06cc0830002218c433886511e6225c41f40d3874231c2062c9b9151a2b7452c8b588107020c062818d02721d740e9818f02ae34343aa40c583a6020c06280b101660aa451a40c581063c62052cc9d0bf1027664882b0812b3744123406789760642010c0670042234203fc04904b901ce5718f03096501960de81270609015e602825280ab2e0c22e821280a70aa402982e11d8e015400280570b1a141427d8f45080e102c03f807300fa019440c825080ff3b1c12480050b1a144427688a71e8a0f5416a8cff0682)))) (q (q (ReplayFast.packedGroup 6 0x64058833b006e0cdc2608501047e022c009878103ee096409f82b081170cec11f8501003202c419b8efd1aa6000404080370982074c04580911e960ac468381f30b4a16a407e81988123354c61984af198e046c027408b80022322009c23f1aa6000425185e903860254105825b03ae004c07e8e0f02e6331c25b804f9706013a033c01901620cdc19d8efd00020cb401b84c11d9629dc6ba8ccd192a3d541fb851505360644158404f934604ca00cc33b065a00dc2608019016a013c66380e30116083400e8e07167e26e45468a3d053a010c00f80f91c21013e26080190a0237b41a98037016a025c257820d04b60cdc78a8132803313045f0835304aa096c19d832d006e0cdc26088e5108a019c24d8019198e0aa4151813d07ee02440858633072e120c027410b8832013c6de88fb05ae1cb4085409184320b32033cf6b19ee1e4c2cc83d91d9e3bca00cc8e506a6095412d8081067600dc19b84c10936006414e818d0242076c090818d0e5a1d143e7850d09f63d1463d8533052a0b5c5218b011b961aac36588d715c900664728037093602d404b835306760cdc26082b1012206c403381690e5a143427d82f1095e0ddc5c1845d00322efa0b4c4c10362019c5a48169003211741c884fb095d05a61ea81d505e217ac0b4409191ca00dc24d80b5012e21141a9833b066e130404880e303421cb45a4891b0b6d068627d809b12d10246260848500322d2439684fb19862e0c5df4019867613041c888c509f60062040c081065a00dc19b835311ca0242040c337065a0ed426c84c100020cec0d082850a2a0ed46c8808103222f840d08d530372331c70342858c6a18fc3058be10c7618fc2ae83bf053a16b2050c0a10ee909fe00e8ef884ef09fc3b6827f0756155c14285e304fe09dc3198cd9049a258c03e8da8850b09fc13b85870a2200042168cd904aa38c410087a484ff1444137827b80520c9213bc16d0cc20cf428882010ff909d60d686e505ed09ce0f38c7d0c560aea102c20d0a1a1aec65f82050c4909c66fb882e84df0004002850d129109166a8824484db0074592426b803a2d620c5c1af031505a66698a3c809f05a402742678842167c75441fb83f6012a130c01d1c99097612387fc823f0a0c1ca865300c60b7408f8d9684b30b04164823e845b2fc47ab41d9845a0762015c22d0055094e1168c1a84a308b4458424b845a3bd2124c22d0e910916116869e835b08b40d64241845a19c211cc22d0d4108de116862e846308b43b04157872a15ca06cc0d90c6618c40ab422d803a24b2013c02718c5084e1098c7c843b0b547968077042f17747af4187841a020c01482d5030d05960218164837718ec0dd8c0683bb05746428c3e821314d4084412d825a19b20cfc2ab0321000e0018d26832b000c0ca417d800605f20bbc00302ed028600180a0812b000c04a419980061a920cbc003043905ee001817a82e7000c26e415f80060f0a0abcd8507723812099cbbf176e2f4c563883d16a9049641e8b7481fb075c32e40f5867a2d22079cf2d0bbe0b6206ec7db00c61ff2054c4c502da37ba022c00302be360a01ac00d002a03d200ec0f3015220fc01a800101ba0704022801d005a07c4219854101fa1b84433885b10be11ac2e6874c81fb00d400e804503e210cc31f8e5504920bcc14682df059903760548045003a037441f40a9806a020c3ed80350002070400e80f30152219c0f285cf1ae23954219885b049215042358db281e700d44a9804481530004022801d10ca219c44b8eeb10c500d63da8035008a02a41758be701e620fc432804501520bac3ed814905da070416a801d10ce173c271885b19ae35c412481e5045903ce01a80a905be011201ac045006a045400e40358262011400e81150069037616f841a806b04941c680f30aca03f42b28035024a0e345f38045041a007412f87db0f6a218c143828508ca194c66286cd12fe02ac06e80ad025619b40a38caa824b01140028d8a82131cf434a873b0dbe08dc0cf4035808a0bac01a40f3808a0074074c2ed00062d1c2878c090cae155c304859b0d6a343a067c1c90fb6020c3da40c78b863962054c7b5008a007405481f10e2e116411f40a9806a1f6c41f80a9018e215434c80ce818f1b94054801d10ca031c0e082f705ea092415b8cd70e96151c42d40a981522192067c0350fb601142898e2112ee2172054c0350fb6011441f80a900ba08fc12381e509da3d9c7478866815300d43ed8149008a0834054899d117203a406786da81d3011411f81e5006a1f6c6d28f6710cd033e0e68693035a05cc05c80bb025a04ac70840a9806a1f6c0a481cd008a083400e80cf02e604b409580a9049209346c180f305ee1b8c37286d901d206b2079c0dd017202ec70889f881d30074235862d0266216a054c1cd003a335c07b885b08d602fc33886830f1203a4054819904ba14d40e08620819f00d43ed8149039a0074346868f0dbe033c0a4801d018e15e434e40c7803a11ac063885a819f158442d846b017e1a7201dc309007500d6084818d01e60114084801d047e05b40f9803519b209346f540358106033c65c826d00690426043804481fb1f2c697889a81e7219404187b501e6219c4ef804481eb085c6b940f38ca217ac02281c91e161c1442e826502523af2063c78b19ad) (q (ReplayFast.packedGroup 6 0xad4050407f81e603040af807e818300746924057867608341304021810a03040618087150e015c010833d07220cd46c880c503ce301400e8adc818b20cc41a83950f5d015e02b84f904d9015e04280c10186021c02b8a868187007419d87ff0051030600e80f480af007419e8b4905aa0cf4042820d06760e4419a8d9100ae247a01fc5db1e860bbc0ee402b8c6639a2000c2a9003a0cf419b839f074e05b400082ab053a00fc76e85bf08c20f9c5af8b37163228fc0158b60816b379c3378393018102760f0809c815308d411082ba814f127425184a10b26116a021c0310085026e2ee85c305c636f204bc2d705e209b2048c511044d01164018044810300041214079838e033a008c011013501a60e480de80cb36445f480d680b7196c000807880b316ec2e08dc880770ec40fe40338636022a00fc059003e00745a483370075007e1c6800b001e0cec019896f1e5a007a02cc511001d00ce019832d001d00ce00785110676007c000821d07b600662168c20801f002c002801d00762d242c680590032003c1c88d891c7a1004467818d0e0a0cbc5438d9107123abc312400f80320164002803b0b1a00745a4800b1efe016c00780330c4e0c2c71e832f010e126444e87cb10220e4c31288871b2233ea02dc03b00323dfc00e800b07f6016a00cc059001e0cbc002803b0b1a00745a4800b0222013400c808100d238f444e87cb0726019444340699bea120c0348635070603da040c04d16920e44032c8e5034d006602c800f005208341978033000a00ec2c6801d1692002c04080190722362471e84c7080206941fa85bd15de0a94032408195022cac5948a0711762c7200cc03b001e00a4005801d1ad2006402dce3d10cd006601988c1090a120c152801880b30214007c00b003a0164007403b8672002c00e803b00b3100471e8247137a204201dc339001d002e0058339066e1834200800f831a007412389bd03b5002e04884c106760cb42868513001e016c23a88d517c2002c0c6808100b21fb43f487d1089a26a467b8b851b2200ec5df40818a1a063400e80ff02e2124a02dc00f01221434196833b003a0c242e188c3018e004c07f8b4909260e440b88137024500ee6fe844309da00741c880590fde1fb43f38c650f41003e048851309fa0cb419d82ff0cb23d0c7a081af03623d5400783fb00b6007a007cdfd098211d422f800f0c2a025c31f8e590076020414440979d82313456985d71c1d0246710809105fe1ab432c84351e82183463a8e6f11c206ac22f8f6902ee06bc0d2844100160d6c2724091809e38840028e6f11c206ac2c48be1065e024408289bd150d024671088e103560cbc123408b8aba07ba040c49f02e6078a010c7b310a20e544294005800a05b40104069810a1482033c03702dd00e601c803c80b73cb4495807680ab13ec4d64017860a005c02a8c068087001c044804304f101560518d5880a304243cc404f803a2d22021c17d0275006631981b10e05001600c8004803f013c1c689c3065a2dcc0218a9b003e2c9410080e702ca01a424584b50ce62e245ff831706d20dac5ba8005126e0412027c33716f1012e10781630e2e012668681028077167c0f083f107a612942948cc2806f09dc67b402588aa0362010c021004a001406d8085006e00ec01e8337065638841c08ba4807b00741e5403b806e0014042803d098607e401d825c807b00140428037007626f40ca87fc807700140428037097a0cdc0fc8260806f001407281c50a46012419583371bde02140108025006e10fc5c180db17490086002804f010a0084012846107e6377c22e893f07aa0ffc01d84bd1982012a01dc60d01b602141a283a1048e07a44cc819301060b5c60c80d3054606d2010c025119224fc010835901522162010c005010a096c01284610076117402a881904ae00dc6dd80a7002e00f422083f1075e100c3ad83d51192013c04180db071a383c1e8805106623cdc3fe805b11a605c43cd83e70042316a02dc72b18f6088c112840880a30214041860d048e26f402840558a461d0c79a80c4809f0014042802501ca012423083ef08ba24fc6f7804b83c600de12d8e52804b077c0024019810a3442009c4c117c2006419d80130322009419b833b1dfa020c00084c11e66338c1788c990c6637ca012c0190676004c0c880b1066e354c0008081098200941c780370096326448d404b8676130427e85ff0c0a38b40bd84af00a900de04080190676004c0c880b1066e354c26080e1006e13f42ff860502f612bc22e804e804b006419d8013032202c419b8d5301021304012803709fa17fc302817b095e060a01bc00112823264065402580320cec0098191066e00044108b4880270064058833706763bf46a980830002020401b84c10026144c799805b0e3a012c1e8808b004a2de4061882102e1009666383f7004a019a045c06f030e022c1518af28117020c3e8405b8032020c009851300ee004c063891900323ccc28983370676354c00080810982016c66383f7087a019e5c18b7b153a2c9c4e28225071d016e00c800101020cec19b8a43056209546f88113080a048422e838f08462ddc54c82071701004e00c80b1066e0cec77e80830002020419684c100261ccc64c8c331716016c16b813f03f2096c54d8e0716f204945c4401380ce) (ReplayFast.packedGroup 6 0x2fc2a38e0b1c4a0c3c1288d7704c620fc5c882e700150116018885f007a218c0e8886500663a7c39f872f0012208c022830d0ba600b441f40458012208c1b4802d0a2608343ed803110be052c01e886303a221940198e9f0e7e1cbc36e8009107e174c26d8db905aa002c710885d12f6144c69d40318fb60024411886310ca00cc01e81d1006206a405f885b0ac201ac03a839902c2144c18d82d5001638840a08345008a0262035c7db10c6219432a8033007234a403b8167073100c6343803d04a2244c41f8ee50ff900260198865007a218c00e80090fb6152405e81d11d3e008444080310e761d1c02f8c4304d231f40468251048224d405a86b6801321942a4803d017a218c32a803303a200740b58e9f0042085444080310e7630a42548c430dbe09a463e84d100820022008c14d0cc5002628e808d003601ac33186730336125a001c07d10c6219432a80110066022c02e803d03a20074001818b012e0f3c5f5810d026211ec5f98a270e7e1cec05680ab035202ec05f872f0dbe0024380870b011e02444308093103e0252047c08f1166150c2ba409381260256093828d05e9024e1d783c710be103c3848bd08007000c432886300ba00f400e8451144e024c05f8823012a216a001c34b013a0f3c051809f000502760bf818510c6219432a803300ba028433d809c8143218c01e801d016e04c451340978066013c04588cf010e1ff4019886500ba00f443181d100920ccc04b81b1014223c41c5882310fa224441f40a18caa0d2c1ae809d8856218204bc3330092022c467818b010e1ff4019886500ba00f443181d1195220fc44888230ac223c4101834b10c2024601e81d11d3e1cec3988cf28117017401e886303a200740c0809110ca00cc32a808b010e0f3c3fe817d1c163a7c42d8c29104602564788333070d0246431803d00a2017400e81d10026216c3ce86850e82392a045c01d043604d405b885d089e289a044c653007a0074705805d1dc200e2028c7d700260142042c7731495020e43f8e9f0c56029203dc3950b9a35340d4803080e70b9c08b406784fa09ca02ac28302ad00e606e803c806f01245a44031872a08b452b4021872a23dc7ab4019874e013a009c39f0025005632b816d040a0ba410b401380260054018801902ba33fc6774019806e00842828031003205b46c580130aaa001c10f80911ed623d4104807a806f00c400c816f0556005413f40318032004c00a8021066a308446782ab00a63b1c3d540198182004c00a8cff00323082009c02102da04e400980310556014c00a87aa802714440b680c900620bc40d182ab002a15941968013184202444808987036606f4451848900aa145c1ad803908ae223401b40398a2205b4064832d00620bc4610809101a215541848123052633ac2d54037958e06fc5e940318a2205b4064827a80330cb40104015807200c42aa80071bd6034438c816d0aaa001c11580311b1600dc6f58015094e048c73d82a902fa05bc00c8020806f05b42aa80070062362c154858d0032019c19a82bf120100c61548555000e05b46c5803100e608ac31980c90b1a14141968037184206f46f9809680e705b46c58555000e05bc10f82770b19006619d832d0031005e10d8016806300c404440338066050a037c03317cd01460198462809700cc07b404980660eb201ec7b5006700cc042819f010a1ff40398033013a0aac009803c806709b40428051012a254c0198049010602c4025806f01aa0dec73d8b851c7602cc0fd408392a6020c03b406f80a2022c5c683b480930124061403392a60124050808300de01dc4a980b10a1213f4042805100960354647803311ea022a058c051031e3b540d880fa812b01440428049012a3bf44a6850b041a030c041801d1ad23b54045832d1c9902560418f2c8093027402481d7010a014467086331a3a02c43c08094809301240eb808500a2354c07d8e7b032e0312024c26d10520144340808305ae338c319808500a20b341688163023a012202cc5db0a260bb4645841f037a0162065cc43128a0c6412040c78a220e3401040c5810a01441a340c380de0282060c33b004102d60a281470cd9029e5f48445014e34fc0ff86f081430144027409d810a0414028c09d08a2014204ec3a910c502662ed8266806f137c01b8514812b354c61b8094812702f41408a2680a3072c028407f8a8e30f467a407585da09b202bc2751a020912028c0510fb101362e884d70825011610189ec805f0e4c3ce402b803a0462010c0050b1900460428021067a0cd402b804d005608f42898075010e360c4728521034e01140088485009e120c0d88d3d01690046042833b067a0cd402b8021009a00ac11e81b70a26142c2808d830a42011404c88e508b2021c017807f1ad23a4416682a3054a21bc066809d002101fe1cb8219194500be017821904e2379c33782810125011604c801d0e9d00be04986fd186a0b6c76f8846805700a40108057009a00bc19e8335010a39a40228d8311ca148431a80990b721cb4015874e809b00bc04284df009a08ec04481d5056a08a2015c07f01e600ac796407f9e86041a02bc021067a0cd40db808500ae00a47a1873300fe340c6c8801d01ee2d2203fc021067a015c0148e690c6a18cc7a181d500fa06dc042833b00fe005401484df180a))) (q (q (ReplayFast.packedGroup 6 0x217c01e801d10b6012c05f87710a8e01fc1088061069a0d3c3b787670dd21c443b98bc106de16cc01d400b80121f6c0008f65107e00f432c87b110b602fc001885f02aa01e476388650a8e17540e08252801300f400287fd00c605ac01540058012219c000800510ba114c00580470fb604bc00887911495002e002800910ba09940048867107e3c043ed82eb0e0a04a4229820d09aa25841f687290d360042002c001000a01e40048867041a000c42f803d003a3c2c3ed814b04d60984546846d0d5e002c4308f1503ea2d5402b83b307fa02ec05c812d1479002e22a8b550c362d6c15586a706290026000865900160bb4004400b8002002c040882310ca1524001885f00e620fc2ea85131916170c0e085af10ba114c125400b80020454432800310be01cc41f85d502aa00f4005830d12e2313c126824f001e1b6c009885b0a8e389438781c1046d004e0008073107e144c32c800310be3d441ce85611ae206ec0f28ad31b723da416a88e0801f000432c803d003a1a643888e2510b63d441ce87b108862d2403780690359002e289800b05da003a005c0010006217c039883f02aa144c01e801d067e0d141c6839d00ba021c42d87db017e073407782410d05002627f81ec8007000c000803d003a04046ba885b061a0024433800b0fb63b1c023886500961ff40c48e24802301e40ce400b8012002c42e812f000630641d7807904ca114c1f58ca50e51002e001800118320ebc6ba830d0202216c01e802510c22f0439a870f1c4a219447d805b01020fc41f780530e49002600180010012026c42e4009800600047b287db00f2059c097806d051a3bc2001c00910ca000400c800910ca031c0014009800215940048101009500260018001002a219c41f85cf0aca070400588230a92000c106800103b208c434280110011002e0008003022a002c432820d107e00f4009810110b6012c0ac8713002300f405f801d00f200bc076823904a2006c05581510021004e001825f0026007c43083570002009408a804b003a2d2442e845300b2219c132861e803f000400181150026007401e800b00f2216c05f800510ca00bc02e883f0846007c78a8ef70fb6052402b401f90ba1124211801d08be2d5200ac513045d004e08080008017000c000800b1dd21f6a005c0790d0620fc000803d0292040442d80bf0481000e3fe883f000200f400e80030fb600e403b81cd029205e4346869118861b543428067104609b4178826f10ca00bc004c10110b5000e41f800103aa000c01f886680071ff4001800100f200f4763810110ca1dc442d40038002007402e8dd705aa0bbc763810110ce219442d804b128613bc0574001807a007443181d10006004c42d800900160054433865300022174705805d003e217c010883f05b239ca010c2e11c6630c200fc01510ce0004010873f0efa218c00e80030026216c01e86531c16217400487fd03a217341328479046a17ca000c863002a219c329800900161ff4001801310b600f402881d1003a007c16a82e1107e173c000885f02aa37a40108e0b1b5602a2000c0090016001401e886300a2000c027801f00021714170883f002a219c32987fd0026216c0e8801d195a17ec252845108f61cec62188951046029c0f5401f8012218c00a88670006004c044885a802b002400587fd002a000a004c03d0006004c42d801d10c601440e880210e821a143ce805d0e761c34288800910ce03a44118d17061a0d14176801e801300f4001801310b60074431805103a2008400487db0e761c3410680bf0046032c68b402380121f6c01e80030026216c00e886300a2074401087410d0a1e742888565000a208c5ac8b57095224247518add03e220fa004c233000700f44318051003a00dc011800910ce0bbc431803d00a2219432a81d108fa1cf434a802300060634094813103390026431803d00a2219432a81d108fa1d043b586850e7e1cbc011816b003a0024186831b10be173403d840d1a9a06a40a7815301de006c05586630cda015427782111eb2150c2a284b10b2a1a8a004c86308a217ac432803d10c6007401380090ffa13bc1328f588013008c0018009104601c41758561031a00d46f540278012208c478834b0ac20da4431803d00a2219432a81d108fa1cec398873f0db21cbc0118003004e217c0168029040614c2016c0230006219401e886300a2074400e87fd09de3b8c041402990460834038813b0e0a2f8c16a883f0ba6136c6dc402782ba240c52283af084e2182011c00b10c6219432a803d00a2074423e8747004600c443340238fb6008c42f814b10c600f402888650caa074423e87410d0a1cec386873f0db21cbc347800b041a002400e85eb1b7e009c41f88551d460a4415c81cf0082013426d805f021e35140788158804f002c0048823007a218c028801d005a00da011c00b0fb60024411803d10c6014400e8b49009235c401681e5107e3a8c02c8866801700e401e886303a20074028800b10b61e743428741004300f4431805103a234b2005c863007a1ff43ed801310ca047c433805100720744002801d1d3e008439f8741035202ec05c868f0d0a05e40ba80eb05aa002c014802313ba272c01386ed0256197a018c03110be1f6c022820d0bd600f443181d110ca00cc74f873b0e1a195400e885b0092) (ReplayFast.packedGroup 2 0x217c00588670b9a000400487db1d8e2194002803d003a003c1ce8007107e0b640328155104619ac2a48212800f000400487db001e1ec431a839d000a07540ad8007008628c2003c39d0f6218d400381d506e60ddc00680d1002d003e430800100121f6c78a80050ffa3b1c432800b10ce13bc0e080790006)) (q (ReplayFast.packedGroup 1 0x9940e085f3010a1dea003c0050ffa000400487db1d8e219400588670006217c2e681c1003a001c22a8f7f071a0e7442d8547128609243b240078006) (ReplayFast.packedGroup 0 0x80090fb6002c433800310be001c42e80050ffa3b1c43284ef0b9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23982 : (runProg 6 (evenMask 217) (s23982,get4 s23982 0) p23982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h82 h86 h88 h90 h94 h100 h102 h108
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4517 u32 32) u38 38) u96 96) u102 102)
  have u81 := (R (R (R (R Z4518 u32 32) u38 38) u96 96) u102 102)
  have u33 := (R (R (R (R Z4519 u32 32) u38 38) u96 96) u102 102)
  have u97 := (R (R (R (R Z4520 u32 32) u38 38) u96 96) u102 102)
  have u14 := (R (R (R (R (R Z5139 u32 32) u38 38) u78 78) u96 96) u102 102)
  have u29 := (R (R (R (R (R Z5654 u32 32) u38 38) u93 93) u96 96) u102 102)
  have u62 := (R (R (R (R (R Z5724 u32 32) u38 38) u96 96) u102 102) u126 126)
  have u13 := (R u29 (R u15 (R u14 Z621 14) 15) 29)
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u61 := (R u63 (R u62 (R u29 Z3128 29) 62) 63)
  have good : Claims4 f s23982 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5264 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z963,(R Z6918 u88 88),Z963,Z963⟩,Z2182,Z3108⟩,⟨⟨Z184,(R (R Z5791 u38 38) u102 102),Z184,Z184⟩,⟨Z1192,(R (R Z7203 u82 82) u88 88),Z1192,Z1192⟩,Z2495,Z3380⟩,⟨⟨(R Z400 u88 88),(R Z6203 u82 82),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R Z7429 u44 44) u108 108),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u100 Z2683 100),Z3651⟩,⟨⟨Z602,(R (R Z6687 u44 44) u108 108),Z602,Z602⟩,⟨Z2022,Z7672,Z2022,Z2022⟩,Z2896,Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5440,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R (R Z7028 u44 44) u108 108),Z980,Z980⟩,Z2241,(R u62 (R (R Z3201 u30 30) u61 61) 62)⟩,⟨⟨(R u65 Z237 65),Z5839,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1318 90),(R Z7251 u82 82),(R u90 Z1318 90),(R u90 Z1318 90)⟩,(R u113 Z2531 113),Z3463⟩,⟨⟨(R u65 Z449 65),(R Z6350 u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u100 Z1799 100),(R Z7505 u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u113 Z2727 113),Z3699⟩,⟨⟨(R (R u14 Z697 14) u30 30),(R (R (R Z6759 u44 44) u82 82) u108 108),(R (R u14 Z697 14) u30 30),(R (R u14 Z697 14) u30 30)⟩,⟨(R u100 Z2063 100),(R (R Z7762 u44 44) u108 108),(R u100 Z2063 100),(R u100 Z2063 100)⟩,(R u113 Z2947 113),(R (R Z4742 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5600 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z7094 u88 88),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,Z2347,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z315 15),Z5999,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1371,(R Z7277 u82 82),Z1371,Z1371⟩,(R u113 Z2570 113),Z3525⟩,⟨⟨(R Z507 u78 78),Z6454,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z7536 u88 88),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,Z2806,Z3761⟩,⟨⟨(R u79 Z754 79),Z6822,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2116,(R (R Z7824 u44 44) u108 108),Z2116,Z2116⟩,(R u90 Z3006 90),(R (R Z4857 u32 32) u96 96)⟩⟩,⟨⟨⟨Z153,(R (R (R (R Z5720 u32 32) u38 38) u96 96) u102 102),Z153,Z153⟩,⟨Z1130,(R (R Z7165 u44 44) u108 108),Z1130,Z1130⟩,(R (R (R Z2400 u78 78) u102 102) u126 126),Z3318⟩,⟨⟨Z365,(R Z6103 u82 82),Z365,Z365⟩,⟨(R u90 Z1423 90),(R Z7317 u88 88),(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u113 Z2632 113),Z3591⟩,⟨⟨(R u79 Z551 79),Z6622,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7563 u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u127 Z2852 127),Z3820⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R Z6884 u82 82),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,Z2146,(R u127 Z3057 127),(R (R Z5008 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5278 u38 38) u102 102),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z967 u81 81),(R Z6949 u88 88),(R Z967 u81 81),(R Z967 u81 81)⟩,Z2187,Z3119⟩,⟨⟨Z188,(R (R Z5796 u38 38) u102 102),Z188,Z188⟩,⟨(R Z1205 u22 22),(R (R Z7208 u82 82) u88 88),(R Z1205 u22 22),(R Z1205 u22 22)⟩,(R Z2505 u108 108),Z3417⟩,⟨⟨(R Z404 u88 88),(R (R (R Z6215 u44 44) u82 82) u108 108),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u100 Z1753 100),Z7470,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u100 Z2687 100),Z3668⟩,⟨⟨(R Z613 u108 108),(R Z6714 u82 82),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z2028,(R (R Z7680 u44 44) u108 108),Z2028,Z2028⟩,Z2906,Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5458 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z984,Z7035,Z984,Z984⟩,(R (R Z2318 u13 13) u61 61),(R u63 Z3235 63)⟩,⟨⟨Z247,(R (R Z5935 u44 44) u108 108),Z247,Z247⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z7255 u82 82),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,(R u49 Z2542 49),Z3489⟩,⟨⟨Z459,(R Z6378 u88 88),Z459,Z459⟩,⟨(R Z1817 u97 97),(R Z7509 u88 88),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u113 Z2738 113),Z3715⟩,⟨⟨(R u15 Z735 15),Z6772,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z2074 100),Z7768,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u113 Z2956 113),Z4777⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5606 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,(R (R Z7132 u44 44) u108 108),Z1023,Z1023⟩,(R u14 Z2355 14),Z3264⟩,⟨⟨(R u79 Z331 79),Z6015,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1382,(R (R (R Z7284 u44 44) u82 82) u108 108),Z1382,Z1382⟩,(R Z2593 u82 82),Z3546⟩,⟨⟨(R u15 Z518 15),Z6538,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R (R Z7547 u44 44) u88 88) u108 108),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,(R u63 Z2815 63),Z3765⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z6842,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z2125,(R (R Z7833 u44 44) u108 108),Z2125,Z2125⟩,Z3018,(R (R Z4873 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5728 u32 32) u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1153 u31 31),Z7170,(R Z1153 u31 31),(R Z1153 u31 31)⟩,(R u63 (R u15 Z2420 15) 63),Z3322⟩,⟨⟨Z375,(R (R Z6151 u44 44) u108 108),Z375,Z375⟩,⟨Z1430,(R (R Z7357 u44 44) u108 108),Z1430,Z1430⟩,(R u113 Z2636 113),Z3613⟩,⟨⟨Z562,(R (R Z6655 u44 44) u108 108),Z562,Z562⟩,⟨Z1977,(R (R Z7618 u44 44) u108 108),Z1977,Z1977⟩,Z2871,Z3828⟩,⟨⟨Z937,Z6892,Z937,Z937⟩,Z2156,Z3068,(R (R Z5022 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5283 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z972,(R (R Z6977 u44 44) u108 108),Z972,Z972⟩,(R Z2212 u44 44),(R Z3123 u108 108)⟩,⟨⟨(R u1 Z206 1),(R (R Z5802 u38 38) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z7212 u82 82) u88 88),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u49 Z2514 49),Z3436⟩,⟨⟨(R u1 Z415 1),(R Z6226 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1783,Z7483,Z1783,Z1783⟩,(R u100 Z2692 100),Z3686⟩,⟨⟨(R Z617 u108 108),Z6727,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z2039,(R (R Z7749 u44 44) u108 108),Z2039,Z2039⟩,(R Z2910 u88 88),Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5473 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z988,Z7075,Z988,Z988⟩,Z2328,(R u127 Z3248 127)⟩,⟨⟨(R u86 Z276 86),(R Z5963 u82 82),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z7264 u82 82),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,(R u49 Z2546 49),Z3496⟩,⟨⟨(R Z483 u26 26),(R Z6390 u88 88),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u100 Z1850 100),(R Z7523 u88 88),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u113 Z2745 113),Z3733⟩,⟨⟨(R u79 Z743 79),(R (R Z6788 u44 44) u108 108),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2095,Z7796,Z2095,Z2095⟩,(R u62 Z2966 62),(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5621 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1059 86),(R (R Z7140 u44 44) u108 108),(R u86 Z1059 86),(R u86 Z1059 86)⟩,(R u62 (R u14 Z2364 14) 62),(R u63 Z3269 63)⟩,⟨⟨(R u79 Z341 79),Z6026,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1392,(R Z7290 u82 82),Z1392,Z1392⟩,(R u49 Z2598 49),Z3553⟩,⟨⟨(R u15 Z529 15),Z6562,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R (R Z7552 u44 44) u88 88) u108 108),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R u127 Z2834 127),Z3794⟩,⟨⟨(R u15 Z767 15),(R (R Z6864 u44 44) u108 108),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2134 u97 97),(R (R Z7843 u44 44) u108 108),(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u63 Z3035 63),(R (R Z4928 u38 38) u102 102)⟩⟩,⟨⟨⟨Z175,(R (R Z5736 u32 32) u96 96),Z175,Z175⟩,⟨Z1174,(R Z7179 u82 82),Z1174,Z1174⟩,(R u127 (R u79 Z2446 79) 127),Z3327⟩,⟨⟨Z379,(R Z6174 u82 82),Z379,Z379⟩,⟨(R Z1445 u96 96),(R (R Z7389 u44 44) u108 108),(R Z1445 u96 96),(R Z1445 u96 96)⟩,(R Z2668 u36 36),Z3635⟩,⟨⟨Z579,(R (R Z6674 u44 44) u108 108),Z579,Z579⟩,⟨Z2004,Z7653,Z2004,Z2004⟩,Z2880,Z3832⟩,⟨⟨Z948,Z6898,Z948,Z948⟩,Z2168,Z3086,(R (R Z5027 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5303,Z35,Z35⟩,⟨Z976,(R (R Z7011 u44 44) u108 108),Z976,Z976⟩,(R Z2236 u108 108),(R u62 Z3188 62)⟩,⟨⟨(R u65 Z226 65),(R (R Z5811 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1277,(R Z7231 u82 82),Z1277,Z1277⟩,(R u113 Z2525 113),Z3456⟩,⟨⟨(R u65 Z440 65),(R (R Z6275 u44 44) u108 108),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z7497 u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u49 Z2701 49),Z3691⟩,⟨⟨(R u14 Z689 14),(R Z6748 u82 82),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R (R Z2052 u36 36) u38 38),Z7758,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u49 Z2932 49),Z3884⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5491,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,(R Z7085 u88 88),Z1005,Z1005⟩,Z2342,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z302 15),Z5983,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1364 u31 31),(R (R (R Z7273 u44 44) u82 82) u108 108),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u49 Z2550 49),Z3517⟩,⟨⟨(R u90 Z499 90),Z6414,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u100 Z1857 100),(R Z7528 u88 88),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R Z2776 u22 22) u38 38),Z3756⟩,⟨⟨(R u79 Z748 79),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2110,(R (R Z7809 u44 44) u108 108),Z2110,Z2110⟩,Z2994,(R (R Z4852 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5643,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1112 86),Z7159,(R u86 Z1112 86),(R u86 Z1112 86)⟩,(R (R Z2396 u78 78) u102 102),(R u127 Z3296 127)⟩,⟨⟨Z349,(R (R Z6082 u44 44) u108 108),Z349,Z349⟩,⟨Z1403,(R Z7310 u88 88),Z1403,Z1403⟩,(R u113 Z2621 113),Z3575⟩,⟨⟨(R u79 Z543 79),Z6595,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1897 u33 33),(R (R (R Z7559 u44 44) u88 88) u108 108),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u127 Z2846 127),Z3800⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z6874 u44 44) u108 108),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z2142,(R (R Z7847 u44 44) u108 108),Z2142,Z2142⟩,(R u127 Z3049 127),(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨Z179,(R (R Z5748 u32 32) u96 96),Z179,Z179⟩,⟨(R Z1180 u88 88),(R Z7185 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R Z2477 u44 44),Z3357⟩,⟨⟨Z390,(R Z6186 u82 82),Z390,Z390⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7401 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2678,Z3642⟩,⟨⟨(R Z590 u44 44),(R (R Z6679 u44 44) u108 108),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z2013,(R (R Z7668 u44 44) u108 108),Z2013,Z2013⟩,Z2885,Z3858⟩,⟨⟨Z952,(R Z6905 u82 82),Z952,Z952⟩,Z2172,(R Z3096 u44 44),(R (R Z5236 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5265 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z964 u81 81),(R (R Z6927 u44 44) u108 108),(R Z964 u81 81),(R Z964 u81 81)⟩,(R Z2183 u108 108),Z3112⟩,⟨⟨(R u100 Z185 100),(R (R Z5792 u38 38) u102 102),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1201,(R (R Z7205 u82 82) u88 88),Z1201,Z1201⟩,(R Z2501 u108 108),Z3392⟩,⟨⟨Z401,(R Z6210 u82 82),Z401,Z401⟩,⟨(R (R Z1736 u33 33) u36 36),(R (R Z7448 u44 44) u108 108),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,Z2684,Z3661⟩,⟨⟨Z605,Z6703,Z605,Z605⟩,⟨Z2024,(R (R Z7673 u44 44) u108 108),Z2024,Z2024⟩,Z2897,Z3864⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5455 u32 32) u38 38) u96 96) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z981,(R (R Z7030 u44 44) u108 108),Z981,Z981⟩,Z2295,(R u62 (R (R Z3202 u30 30) u61 61) 62)⟩,⟨⟨(R u65 Z238 65),Z5843,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,(R u113 Z2534 113),Z3465⟩,⟨⟨(R u65 Z450 65),(R Z6354 u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u100 Z1800 100),(R Z7506 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u113 Z2731 113),Z3703⟩,⟨⟨(R u15 Z727 15),(R Z6760 u82 82),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2064,Z7763,Z2064,Z2064⟩,(R u113 Z2952 113),Z4769⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5601 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z7113 u44 44) u108 108),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,Z2348,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z318 15),Z6007,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1375,(R Z7279 u82 82),Z1375,Z1375⟩,(R u113 Z2572 113),Z3536⟩,⟨⟨Z512,(R (R Z6474 u44 44) u108 108),Z512,Z512⟩,⟨(R u100 Z1867 100),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u63 Z2808 63),Z3762⟩,⟨⟨(R u79 Z757 79),(R (R Z6824 u44 44) u108 108),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2119,(R (R Z7825 u44 44) u108 108),Z2119,Z2119⟩,(R u90 Z3007 90),(R (R Z4868 u38 38) u102 102)⟩⟩,⟨⟨⟨Z158,(R (R (R (R Z5721 u32 32) u38 38) u96 96) u102 102),Z158,Z158⟩,⟨Z1135,(R (R Z7166 u44 44) u108 108),Z1135,Z1135⟩,Z2401,Z3319⟩,⟨⟨Z366,(R Z6115 u88 88),Z366,Z366⟩,⟨(R u90 Z1424 90),Z7336,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u113 Z2633 113),Z3593⟩,⟨⟨(R u79 Z555 79),Z6623,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1920 u97 97) u102 102),(R (R Z7573 u44 44) u108 108),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,Z2855,Z3823⟩,⟨⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R Z6887 u88 88),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,Z2153,(R u127 Z3061 127),(R (R Z5009 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5279 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z969 u81 81),(R (R (R Z6954 u44 44) u88 88) u108 108),(R Z969 u81 81),(R Z969 u81 81)⟩,(R Z2188 u108 108),(R Z3120 u108 108)⟩,⟨⟨Z194,(R (R Z5797 u38 38) u102 102),Z194,Z194⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z7209 u82 82) u88 88),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,(R u49 Z2509 49),Z3420⟩,⟨⟨(R Z405 u88 88),(R Z6219 u82 82),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z7479 u44 44) u108 108),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R u100 Z2689 100),Z3670⟩,⟨⟨(R Z614 u108 108),Z6719,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z2029,(R (R Z7681 u44 44) u108 108),Z2029,Z2029⟩,(R Z2907 u88 88),Z3874⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5460 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z985,(R (R Z7039 u82 82) u88 88),Z985,Z985⟩,(R (R Z2319 u13 13) u61 61),(R u63 Z3241 63)⟩,⟨⟨(R u14 Z249 14),Z5947,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z7256 u82 82),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,(R u49 Z2543 49),Z3491⟩,⟨⟨(R u14 Z460 14),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u100 Z1845 100),(R Z7510 u88 88),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u113 Z2739 113),Z3716⟩,⟨⟨(R u15 Z737 15),(R (R Z6774 u44 44) u108 108),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z2075 100),(R (R Z7787 u44 44) u108 108),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u113 Z2958 113),Z4780⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5617 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z7133,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,(R u62 (R u14 Z2358 14) 62),(R u63 (R u62 Z3265 62) 63)⟩,⟨⟨(R u79 Z334 79),Z6018,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1388,(R (R (R Z7285 u44 44) u82 82) u108 108),Z1388,Z1388⟩,Z2594,Z3547⟩,⟨⟨(R u15 Z519 15),(R (R Z6550 u44 44) u108 108),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1871,(R Z7548 u88 88),Z1871,Z1871⟩,(R u63 Z2824 63),Z3773⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R Z6843 u44 44) u108 108),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z2128,(R (R Z7834 u44 44) u108 108),Z2128,Z2128⟩,(R u63 Z3023 63),(R (R Z4874 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5730 u32 32) u96 96),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1154 u31 31),Z7171,(R Z1154 u31 31),(R Z1154 u31 31)⟩,(R u63 (R u15 Z2421 15) 63),Z3324⟩,⟨⟨Z376,Z6158,Z376,Z376⟩,⟨(R u90 Z1434 90),(R (R Z7365 u44 44) u108 108),(R u90 Z1434 90),(R u90 Z1434 90)⟩,Z2645,Z3620⟩,⟨⟨Z565,Z6662,Z565,Z565⟩,⟨Z1978,(R (R Z7624 u44 44) u108 108),Z1978,Z1978⟩,Z2872,Z3829⟩,⟨⟨(R Z939 u17 17),Z6894,(R Z939 u17 17),(R Z939 u17 17)⟩,(R Z2159 u44 44),Z3071,(R (R Z5023 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5290,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R (R Z6996 u44 44) u108 108),Z973,Z973⟩,(R Z2214 u44 44),(R u127 Z3162 127)⟩,⟨⟨(R u1 Z213 1),(R (R Z5803 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1264 90),(R (R Z7213 u82 82) u88 88),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u49 Z2515 49),Z3437⟩,⟨⟨(R u1 Z426 1),(R Z6227 u82 82),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z7489 u88 88),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u100 Z2693 100),Z3688⟩,⟨⟨(R u79 Z657 79),(R Z6731 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2040,Z7750,Z2040,Z2040⟩,(R Z2911 u88 88),Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5477 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,(R (R Z7077 u44 44) u108 108),Z989,Z989⟩,Z2329,(R u127 Z3249 127)⟩,⟨⟨(R u86 Z285 86),Z5970,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1341,(R (R (R Z7267 u44 44) u82 82) u108 108),Z1341,Z1341⟩,(R u49 Z2547 49),Z3498⟩,⟨⟨(R u90 Z488 90),(R Z6395 u88 88),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u100 Z1851 100),(R Z7524 u88 88),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2750,Z3735⟩,⟨⟨(R u79 Z744 79),(R Z6794 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2096,(R (R Z7798 u44 44) u108 108),Z2096,Z2096⟩,(R u62 Z2976 62),(R (R Z4829 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5622 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1075 u81 81) u93 93),(R (R Z7153 u44 44) u108 108),(R (R Z1075 u81 81) u93 93),(R (R Z1075 u81 81) u93 93)⟩,(R u62 (R u14 Z2367 14) 62),(R u63 Z3270 63)⟩,⟨⟨(R u79 Z343 79),(R Z6034 u82 82),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1393,(R Z7292 u82 82),Z1393,Z1393⟩,(R u49 Z2607 49),Z3555⟩,⟨⟨(R u15 Z530 15),Z6566,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z7553 u88 88),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R u127 Z2837 127),Z3795⟩,⟨⟨(R u79 Z789 79),Z6865,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2135 u97 97),(R (R Z7844 u44 44) u108 108),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u63 Z3036 63),Z4934⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z5739 u32 32) u96 96),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1176 u88 88),(R Z7181 u82 82),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u127 (R u79 Z2447 79) 127),Z3351⟩,⟨⟨Z380,(R (R Z6178 u82 82) u88 88),Z380,Z380⟩,⟨(R (R (R u29 (R Z1468 u13 13) 29) u30 30) u31 31),(R (R Z7390 u44 44) u108 108),(R (R (R u29 (R Z1468 u13 13) 29) u30 30) u31 31),(R (R (R u29 (R Z1468 u13 13) 29) u30 30) u31 31)⟩,Z2669,Z3637⟩,⟨⟨Z586,(R (R Z6675 u44 44) u108 108),Z586,Z586⟩,⟨Z2006,(R (R Z7655 u44 44) u108 108),Z2006,Z2006⟩,Z2882,Z3847⟩,⟨⟨Z949,Z6899,Z949,Z949⟩,Z2169,(R Z3092 u44 44),Z5047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5307,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z977,(R (R Z7017 u44 44) u108 108),Z977,Z977⟩,(R Z2237 u108 108),(R u62 Z3194 62)⟩,⟨⟨(R u65 Z227 65),(R (R Z5812 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1287 u81 81) u93 93),(R (R (R Z7233 u44 44) u82 82) u108 108),(R (R Z1287 u81 81) u93 93),(R (R Z1287 u81 81) u93 93)⟩,(R u113 Z2526 113),Z3458⟩,⟨⟨(R u65 Z441 65),(R Z6295 u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u100 Z1796 100),(R Z7502 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u49 Z2706 49),Z3694⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u30 30),(R (R Z6750 u82 82) u88 88),(R (R u14 (R Z692 u13 13) 14) u30 30),(R (R u14 (R Z692 u13 13) 14) u30 30)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z7759 u44 44) u108 108),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u113 Z2940 113),Z3885⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5499,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1006,(R Z7088 u88 88),Z1006,Z1006⟩,Z2343,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z305 15),Z5990,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1366 u31 31),(R Z7274 u82 82),(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u49 Z2551 49),Z3519⟩,⟨⟨Z500,(R (R Z6430 u44 44) u108 108),Z500,Z500⟩,⟨(R u100 Z1860 100),(R Z7529 u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u86 Z2783 86),Z3758⟩,⟨⟨(R u79 Z749 79),(R Z6802 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2112,(R (R Z7811 u44 44) u108 108),Z2112,Z2112⟩,(R u90 Z2995 90),(R (R Z4853 u32 32) u96 96)⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z5717 u32 32) u38 38) u96 96) u102 102),Z139,Z139⟩,⟨(R u94 (R u86 Z1122 86) 94),Z7162,(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,(R (R Z2397 u78 78) u126 126),(R u127 Z3298 127)⟩,⟨⟨Z353,(R (R Z6083 u44 44) u108 108),Z353,Z353⟩,⟨Z1404,(R Z7311 u88 88),Z1404,Z1404⟩,(R u113 Z2622 113),Z3578⟩,⟨⟨(R u79 Z544 79),(R (R Z6610 u44 44) u108 108),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1911,(R (R (R Z7560 u44 44) u88 88) u108 108),Z1911,Z1911⟩,(R u127 Z2847 127),Z3810⟩,⟨⟨(R (R (R Z885 u17 17) u22 22) u26 26),(R (R Z6875 u44 44) u108 108),(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,⟨Z2143,(R (R Z7848 u44 44) u108 108),Z2143,Z2143⟩,(R u127 Z3050 127),(R (R (R (R Z5003 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z5750 u32 32) u96 96),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1181,(R (R Z7188 u82 82) u88 88),Z1181,Z1181⟩,Z2478,Z3372⟩,⟨⟨Z392,(R Z6194 u82 82),Z392,Z392⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u100 Z2679 100),Z3644⟩,⟨⟨(R Z591 u44 44),(R (R Z6682 u44 44) u108 108),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z2015,Z7669,Z2015,Z2015⟩,Z2886,Z3859⟩,⟨⟨Z960,(R (R (R Z6912 u44 44) u82 82) u108 108),Z960,Z960⟩,Z2179,(R Z3097 u44 44),(R (R Z5238 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5266 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z965 u81 81),(R (R Z6941 u44 44) u108 108),(R Z965 u81 81),(R Z965 u81 81)⟩,(R Z2185 u108 108),Z3115⟩,⟨⟨(R u100 Z186 100),(R (R Z5793 u38 38) u102 102),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z7206 u82 82) u88 88),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,(R Z2502 u108 108),Z3395⟩,⟨⟨(R Z402 u88 88),(R Z6211 u82 82),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R Z7456 u44 44) u108 108),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R u100 Z2685 100),Z3663⟩,⟨⟨Z608,Z6706,Z608,Z608⟩,⟨Z2025,(R (R Z7678 u44 44) u108 108),Z2025,Z2025⟩,Z2899,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5456 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,Z7031,Z982,Z982⟩,Z2300,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z239 65),Z5847,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z7253 u82 82),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3467⟩,⟨⟨(R u65 Z452 65),(R Z6362 u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u100 Z1801 100),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u113 Z2732 113),Z3704⟩,⟨⟨(R u15 Z728 15),(R Z6761 u82 82),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2066,Z7765,Z2066,Z2066⟩,(R u113 Z2953 113),(R (R Z4773 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5604 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1021 u88 88),Z7130,(R Z1021 u88 88),(R Z1021 u88 88)⟩,(R u62 Z2351 62),(R u127 Z3261 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z6010 u44 44) u108 108),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1376,(R Z7282 u82 82),Z1376,Z1376⟩,(R u113 Z2573 113),Z3539⟩,⟨⟨(R u15 Z513 15),(R (R Z6476 u44 44) u108 108),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z7543 u88 88),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u63 Z2811 63),Z3763⟩,⟨⟨Z758,Z6825,Z758,Z758⟩,⟨Z2121,(R (R Z7826 u44 44) u108 108),Z2121,Z2121⟩,(R u90 Z3011 90),(R (R Z4869 u38 38) u102 102)⟩⟩,⟨⟨⟨Z162,(R (R (R (R Z5722 u32 32) u38 38) u96 96) u102 102),Z162,Z162⟩,⟨Z1136,Z7167,Z1136,Z1136⟩,(R u63 (R u15 Z2411 15) 63),Z3320⟩,⟨⟨Z369,Z6130,Z369,Z369⟩,⟨Z1428,(R (R Z7338 u44 44) u108 108),Z1428,Z1428⟩,(R u113 Z2634 113),Z3595⟩,⟨⟨(R u79 Z556 79),(R (R Z6634 u44 44) u108 108),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R (R Z7592 u44 44) u108 108),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,Z2859,Z3826⟩,⟨⟨Z917,Z6888,Z917,Z917⟩,Z2154,(R u127 Z3062 127),(R (R Z5010 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5281 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R Z6955 u88 88),Z970,Z970⟩,(R Z2210 u44 44),(R Z3121 u108 108)⟩,⟨⟨(R u1 Z200 1),(R (R Z5798 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z1235,Z1235⟩,(R u49 Z2510 49),Z3432⟩,⟨⟨Z406,(R Z6222 u82 82),Z406,Z406⟩,⟨Z1765,(R (R Z7480 u44 44) u108 108),Z1765,Z1765⟩,(R u100 Z2690 100),Z3680⟩,⟨⟨(R Z615 u108 108),Z6721,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z2030,Z7685,Z2030,Z2030⟩,(R Z2908 u88 88),Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5461 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,(R (R (R Z7048 u44 44) u82 82) u108 108),Z986,Z986⟩,Z2326,(R u63 Z3242 63)⟩,⟨⟨(R u14 Z258 14),Z5959,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u90 Z1330 90),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u90 Z1330 90),(R u90 Z1330 90)⟩,(R u49 Z2544 49),Z3493⟩,⟨⟨(R u14 Z470 14),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u100 Z1847 100),(R Z7511 u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u113 Z2743 113),Z3718⟩,⟨⟨(R (R u15 (R Z741 u13 13) 15) u31 31),Z6775,(R (R u15 (R Z741 u13 13) 15) u31 31),(R (R u15 (R Z741 u13 13) 15) u31 31)⟩,⟨(R Z2080 u102 102),(R (R Z7788 u44 44) u108 108),(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z2961,(R (R Z4802 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5618 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1052 86),Z7134,(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R u62 Z2360 62),(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨(R u79 Z335 79),Z6022,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1389,(R (R (R Z7286 u44 44) u82 82) u108 108),Z1389,Z1389⟩,(R u49 Z2595 49),Z3550⟩,⟨⟨(R u15 Z524 15),(R (R Z6551 u44 44) u108 108),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1885,(R Z7549 u88 88),Z1885,Z1885⟩,(R u63 Z2826 63),Z3774⟩,⟨⟨(R u15 Z763 15),Z6844,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2131 u97 97),(R (R Z7836 u44 44) u108 108),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u63 Z3024 63),Z4894⟩⟩,⟨⟨⟨Z172,(R (R Z5733 u32 32) u96 96),Z172,Z172⟩,⟨Z1167,(R (R Z7174 u82 82) u88 88),Z1167,Z1167⟩,(R u127 (R u79 Z2437 79) 127),Z3325⟩,⟨⟨Z377,Z6162,Z377,Z377⟩,⟨(R u90 Z1435 90),(R (R Z7378 u44 44) u108 108),(R u90 Z1435 90),(R u90 Z1435 90)⟩,Z2647,Z3632⟩,⟨⟨Z568,Z6666,Z568,Z568⟩,⟨Z2001,Z7630,Z2001,Z2001⟩,Z2875,Z3830⟩,⟨⟨(R Z940 u17 17),(R (R Z6896 u44 44) u108 108),(R Z940 u17 17),(R Z940 u17 17)⟩,(R Z2162 u44 44),Z3075,(R (R Z5025 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5294,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z974,Z6997,Z974,Z974⟩,Z2229,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z5807 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1265 90),(R (R Z7214 u82 82) u88 88),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u49 Z2518 49),Z3452⟩,⟨⟨(R u65 Z434 65),(R Z6230 u82 82),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z7491 u88 88),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,Z2695,Z3689⟩,⟨⟨(R u79 Z659 79),(R (R Z6743 u44 44) u108 108),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2050,(R (R Z7754 u44 44) u108 108),Z2050,Z2050⟩,(R u49 Z2920 49),Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5478 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z990,Z7079,Z990,Z990⟩,Z2338,(R u127 Z3250 127)⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z5978,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1343,(R Z7269 u82 82),Z1343,Z1343⟩,(R u49 Z2548 49),Z3500⟩,⟨⟨Z489,(R Z6398 u88 88),Z489,Z489⟩,⟨(R u100 Z1854 100),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2753,Z3738⟩,⟨⟨(R u79 Z745 79),(R Z6796 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2104 u33 33),Z7799,(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R u62 Z2977 62),(R (R (R (R Z4850 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5623 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),Z7154,(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,Z2375,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z344 79),(R Z6035 u82 82),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1394,(R Z7293 u88 88),Z1394,Z1394⟩,(R u49 Z2609 49),Z3572⟩,⟨⟨(R u15 Z531 15),(R (R Z6582 u44 44) u108 108),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R (R Z7557 u44 44) u88 88) u108 108),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u127 Z2840 127),Z3797⟩,⟨⟨(R u79 Z791 79),Z6870,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2136,(R (R Z7845 u44 44) u108 108),Z2136,Z2136⟩,(R u63 Z3037 63),(R (R Z4955 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z5740 u32 32) u96 96),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1177 u88 88),(R (R (R Z7183 u44 44) u82 82) u108 108),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2454,Z3352⟩,⟨⟨Z383,(R (R Z6179 u82 82) u88 88),Z383,Z383⟩,⟨(R (R (R (R u29 (R Z1470 u13 13) 29) u30 30) u31 31) u61 61),(R (R Z7391 u44 44) u108 108),(R (R (R (R u29 (R Z1470 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1470 u13 13) 29) u30 30) u31 31) u61 61)⟩,(R Z2670 u36 36),Z3639⟩,⟨⟨(R Z587 u44 44),(R (R Z6676 u44 44) u108 108),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z2007,(R (R Z7662 u44 44) u108 108),Z2007,Z2007⟩,Z2883,Z3848⟩,⟨⟨Z950,Z6900,Z950,Z950⟩,Z2170,(R Z3094 u44 44),(R (R Z5211 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5308,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z978,Z7018,Z978,Z978⟩,(R Z2238 u108 108),(R u62 (R Z3198 u61 61) 62)⟩,⟨⟨(R u65 Z232 65),(R (R Z5814 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z7234 u82 82),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,(R u113 Z2527 113),Z3460⟩,⟨⟨(R u65 Z446 65),Z6310,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u100 Z1797 100),(R Z7503 u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u49 Z2707 49),Z3696⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u30 30),(R Z6752 u82 82),(R (R u14 (R Z694 u13 13) 14) u30 30),(R (R u14 (R Z694 u13 13) 14) u30 30)⟩,⟨(R u100 Z2061 100),(R (R Z7760 u44 44) u108 108),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u113 Z2943 113),Z3886⟩⟩,⟨⟨⟨Z88,Z5503,Z88,Z88⟩,⟨Z1016,(R (R (R Z7090 u44 44) u88 88) u108 108),Z1016,Z1016⟩,Z2344,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z308 15),Z5994,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1369,(R Z7275 u82 82),Z1369,Z1369⟩,(R u113 Z2568 113),Z3522⟩,⟨⟨(R u90 Z501 90),Z6438,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u100 Z1863 100),(R Z7530 u88 88),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u86 Z2792 86),Z3759⟩,⟨⟨(R u79 Z751 79),(R Z6803 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2113,Z7816,Z2113,Z2113⟩,(R u90 Z3001 90),(R (R Z4855 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5718 u32 32) u38 38) u96 96) u102 102),Z141,Z141⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z7163 u44 44) u108 108),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R Z3316 u96 96) u126 126)⟩,⟨⟨Z356,Z6095,Z356,Z356⟩,⟨Z1414,(R (R (R Z7315 u44 44) u88 88) u108 108),Z1414,Z1414⟩,(R u113 Z2623 113),Z3579⟩,⟨⟨(R u79 Z545 79),(R (R Z6611 u44 44) u108 108),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1912,(R Z7561 u88 88),Z1912,Z1912⟩,(R u127 Z2849 127),Z3813⟩,⟨⟨(R (R (R Z886 u17 17) u22 22) u26 26),(R (R Z6876 u44 44) u108 108),(R (R (R Z886 u17 17) u22 22) u26 26),(R (R (R Z886 u17 17) u22 22) u26 26)⟩,⟨Z2144,Z7850,Z2144,Z2144⟩,(R u127 Z3051 127),(R (R Z5004 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5789 u38 38) u102 102),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1188,(R (R (R Z7197 u44 44) u82 82) u108 108),Z1188,Z1188⟩,(R Z2479 u44 44),Z3375⟩,⟨⟨Z394,(R Z6198 u82 82),Z394,Z394⟩,⟨Z1712,(R Z7408 u88 88),Z1712,Z1712⟩,(R u100 Z2681 100),Z3647⟩,⟨⟨Z593,(R (R Z6683 u44 44) u108 108),Z593,Z593⟩,⟨Z2016,Z7670,Z2016,Z2016⟩,Z2888,Z3860⟩,⟨⟨Z961,(R Z6914 u82 82),Z961,Z961⟩,Z2180,Z3099,(R (R (R (R Z5259 u32 32) u38 38) u96 96) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5277 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u81 81),(R Z6947 u88 88),(R Z966 u81 81),(R Z966 u81 81)⟩,(R Z2186 u108 108),(R Z3118 u108 108)⟩,⟨⟨(R u100 Z187 100),(R (R Z5794 u38 38) u102 102),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R Z1204 u22 22) u32 32),(R (R Z7207 u82 82) u88 88),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,(R Z2503 u108 108),Z3399⟩,⟨⟨(R Z403 u88 88),(R (R (R Z6214 u44 44) u82 82) u108 108),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u100 Z1752 100),(R (R Z7469 u44 44) u108 108),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2686,Z3665⟩,⟨⟨Z612,Z6713,Z612,Z612⟩,⟨Z2027,(R (R Z7679 u44 44) u108 108),Z2027,Z2027⟩,Z2902,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5457 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z983,Z7033,Z983,Z983⟩,(R Z2317 u13 13),(R u63 Z3234 63)⟩,⟨⟨Z244,Z5864,Z244,Z244⟩,⟨(R u90 Z1324 90),(R Z7254 u82 82),(R u90 Z1324 90),(R u90 Z1324 90)⟩,Z2541,Z3488⟩,⟨⟨Z455,(R Z6374 u88 88),Z455,Z455⟩,⟨Z1808,(R Z7508 u88 88),Z1808,Z1808⟩,(R u113 Z2733 113),Z3706⟩,⟨⟨(R u15 Z730 15),Z6767,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z2073 100),Z7767,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u113 Z2955 113),(R (R Z4775 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5605 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z7131,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,(R u14 Z2352 14),(R u127 Z3263 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z6011 u44 44) u108 108),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1381,(R (R (R Z7283 u44 44) u82 82) u108 108),Z1381,Z1381⟩,(R u113 Z2575 113),Z3543⟩,⟨⟨(R u15 Z517 15),Z6534,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R u100 Z1869 100) u108 108),(R Z7546 u88 88),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,(R u63 Z2814 63),Z3764⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z6826,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z2122,Z7829,Z2122,Z2122⟩,(R Z3012 u126 126),(R (R Z4872 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R (R Z5723 u32 32) u38 38) u96 96) u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1148,Z7169,Z1148,Z1148⟩,(R u63 (R u15 Z2417 15) 63),Z3321⟩,⟨⟨Z372,(R (R Z6150 u44 44) u108 108),Z372,Z372⟩,⟨Z1429,Z7340,Z1429,Z1429⟩,(R u113 Z2635 113),Z3596⟩,⟨⟨(R u79 Z557 79),(R (R Z6654 u44 44) u108 108),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1923 u97 97),Z7615,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2860,Z3827⟩,⟨⟨Z922,Z6891,Z922,Z922⟩,Z2155,(R u127 Z3063 127),(R (R Z5021 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5282 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,Z6975,Z971,Z971⟩,(R Z2211 u44 44),(R Z3122 u108 108)⟩,⟨⟨(R u1 Z201 1),(R (R Z5799 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1254 29),(R (R Z7211 u82 82) u88 88),(R u29 Z1254 29),(R u29 Z1254 29)⟩,(R u49 Z2511 49),Z3434⟩,⟨⟨(R u1 Z414 1),(R Z6223 u82 82),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1782,(R (R Z7482 u44 44) u108 108),Z1782,Z1782⟩,Z2691,Z3684⟩,⟨⟨(R Z616 u108 108),(R (R Z6726 u44 44) u108 108),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z2038,(R (R Z7743 u44 44) u108 108),Z2038,Z2038⟩,(R Z2909 u88 88),Z3876⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5462 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z987,(R (R Z7063 u44 44) u108 108),Z987,Z987⟩,Z2327,(R u63 (R (R Z3247 u31 31) u61 61) 63)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5962 u82 82),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z7262 u82 82),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,(R u49 Z2545 49),Z3495⟩,⟨⟨(R u14 Z472 14),(R Z6387 u88 88),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u100 Z1848 100),(R Z7522 u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u113 Z2744 113),Z3719⟩,⟨⟨(R u79 Z742 79),Z6776,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2083,(R (R Z7789 u44 44) u108 108),Z2083,Z2083⟩,Z2965,(R (R Z4804 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5619 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1053 86),Z7136,(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R u14 Z2361 14),(R u63 (R u62 Z3267 62) 63)⟩,⟨⟨(R u79 Z340 79),Z6023,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1390,(R Z7289 u82 82),Z1390,Z1390⟩,(R u49 Z2597 49),Z3551⟩,⟨⟨(R u15 Z525 15),Z6558,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1886,(R Z7551 u88 88),Z1886,Z1886⟩,Z2829,Z3793⟩,⟨⟨(R u15 Z765 15),Z6847,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2133 u97 97),Z7839,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u63 Z3025 63),(R (R Z4926 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z5735 u32 32) u96 96),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1168,(R Z7176 u82 82),Z1168,Z1168⟩,(R u127 (R u79 Z2443 79) 127),Z3326⟩,⟨⟨Z378,Z6163,Z378,Z378⟩,⟨(R u90 Z1436 90),(R (R Z7388 u44 44) u108 108),(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z2665,Z3633⟩,⟨⟨Z577,Z6667,Z577,Z577⟩,⟨Z2002,(R (R Z7647 u44 44) u108 108),Z2002,Z2002⟩,Z2878,Z3831⟩,⟨⟨(R Z941 u17 17),Z6897,(R Z941 u17 17),(R Z941 u17 17)⟩,Z2167,Z3084,(R (R Z5026 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5295,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z975,Z7007,Z975,Z975⟩,Z2230,(R (R Z3175 u93 93) u126 126)⟩,⟨⟨(R u65 Z225 65),(R (R Z5808 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1271 90),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3454⟩,⟨⟨(R u65 Z437 65),(R (R Z6274 u44 44) u108 108),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R (R Z7496 u44 44) u88 88) u108 108),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2700,Z3690⟩,⟨⟨(R (R Z669 u78 78) u93 93),Z6744,(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R (R Z2051 u36 36) u38 38),Z7755,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u49 Z2921 49),Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5486,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,(R Z7083 u88 88),Z1004,Z1004⟩,Z2339,(R u127 Z3252 127)⟩,⟨⟨Z300,Z5982,Z300,Z300⟩,⟨Z1345,(R Z7271 u82 82),Z1345,Z1345⟩,(R u49 Z2549 49),Z3505⟩,⟨⟨(R u90 Z495 90),Z6410,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u100 Z1856 100),(R Z7527 u88 88),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u62 Z2764 62),Z3739⟩,⟨⟨(R u79 Z747 79),(R Z6799 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2108 u33 33),(R (R Z7808 u44 44) u108 108),(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R Z2989 u26 26),(R (R Z4851 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5640,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R (R Z7158 u44 44) u108 108),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,(R (R Z2395 u102 102) u126 126),(R u127 Z3295 127)⟩,⟨⟨(R u79 Z346 79),Z6062,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1402,(R Z7308 u88 88),Z1402,Z1402⟩,(R u49 Z2610 49),Z3574⟩,⟨⟨(R u79 Z539 79),(R (R Z6583 u44 44) u108 108),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R (R Z7558 u44 44) u88 88) u108 108),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u127 Z2841 127),Z3799⟩,⟨⟨(R u79 Z793 79),Z6873,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2141,(R (R Z7846 u44 44) u108 108),Z2141,Z2141⟩,(R u127 Z3045 127),Z4958⟩⟩,⟨⟨⟨Z178,(R (R Z5747 u32 32) u96 96),Z178,Z178⟩,⟨(R Z1179 u88 88),(R Z7184 u82 82),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R Z2476 u44 44),Z3353⟩,⟨⟨Z386,(R Z6182 u82 82),Z386,Z386⟩,⟨(R (R (R (R u29 (R Z1471 u13 13) 29) u30 30) u31 31) u61 61),(R Z7399 u88 88),(R (R (R (R u29 (R Z1471 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1471 u13 13) 29) u30 30) u31 31) u61 61)⟩,(R Z2671 u36 36),Z3641⟩,⟨⟨(R Z588 u44 44),(R (R Z6678 u44 44) u108 108),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z2010,Z7667,Z2010,Z2010⟩,Z2884,Z3854⟩,⟨⟨Z951,(R (R Z6903 u82 82) u88 88),Z951,Z951⟩,Z2171,(R Z3095 u44 44),Z5220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5432 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z979,(R (R Z7027 u44 44) u108 108),Z979,Z979⟩,(R Z2240 u108 108),(R u62 (R (R Z3200 u30 30) u61 61) 62)⟩,⟨⟨(R u65 Z233 65),Z5824,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1317 90),(R Z7235 u82 82),(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u113 Z2530 113),Z3462⟩,⟨⟨(R u65 Z447 65),(R (R Z6330 u44 44) u108 108),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u100 Z1798 100),(R Z7504 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u49 Z2719 49),Z3697⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u30 30),(R Z6757 u82 82),(R (R u14 (R Z695 u13 13) 14) u30 30),(R (R u14 (R Z695 u13 13) 14) u30 30)⟩,⟨(R u100 Z2062 100),(R (R Z7761 u44 44) u108 108),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u113 Z2946 113),(R (R Z4740 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z5599 u32 32) u38 38) u96 96) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z7091 u88 88),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,Z2345,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z309 15),Z5998,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1370,(R Z7276 u82 82),Z1370,Z1370⟩,(R u113 Z2569 113),Z3524⟩,⟨⟨(R u90 Z505 90),Z6442,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R u100 Z1865 100) u108 108),(R (R (R Z7534 u44 44) u88 88) u108 108),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,(R (R Z2800 u102 102) u126 126),Z3760⟩,⟨⟨(R u79 Z752 79),Z6819,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2115,(R (R Z7823 u44 44) u108 108),Z2115,Z2115⟩,Z3005,(R (R Z4856 u32 32) u96 96)⟩⟩,⟨⟨⟨Z152,(R (R (R (R Z5719 u32 32) u38 38) u96 96) u102 102),Z152,Z152⟩,⟨Z1129,(R (R Z7164 u44 44) u108 108),Z1129,Z1129⟩,(R (R (R Z2399 u78 78) u102 102) u126 126),Z3317⟩,⟨⟨Z357,(R Z6102 u82 82),Z357,Z357⟩,⟨(R u90 Z1422 90),(R Z7316 u88 88),(R u90 Z1422 90),(R u90 Z1422 90)⟩,(R u113 Z2624 113),Z3589⟩,⟨⟨(R u79 Z550 79),Z6619,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z7562 u88 88),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u127 Z2850 127),Z3817⟩,⟨⟨(R (R Z887 u17 17) u22 22),Z6880,(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨Z2145,Z7852,Z2145,Z2145⟩,(R u127 Z3056 127),(R (R Z5005 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z5790 u38 38) u102 102),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1189,(R (R Z7202 u82 82) u88 88),Z1189,Z1189⟩,Z2494,Z3378⟩,⟨⟨Z397,(R Z6202 u82 82),Z397,Z397⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z7427,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,Z2682,Z3649⟩,⟨⟨Z599,(R (R Z6686 u44 44) u108 108),Z599,Z599⟩,⟨Z2019,Z7671,Z2019,Z2019⟩,Z2891,Z3861⟩,⟨⟨Z962,(R Z6916 u82 82),Z962,Z962⟩,Z2181,Z3106,(R (R Z5261 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23982 ok23982)
