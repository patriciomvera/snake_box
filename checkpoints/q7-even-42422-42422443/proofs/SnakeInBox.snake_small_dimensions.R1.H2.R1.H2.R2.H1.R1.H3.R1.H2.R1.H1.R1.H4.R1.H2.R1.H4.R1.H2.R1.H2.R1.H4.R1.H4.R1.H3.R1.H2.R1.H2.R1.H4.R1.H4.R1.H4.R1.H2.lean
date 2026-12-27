import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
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
private def s16706 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9297933724652820332584) (lf 90117) (lf 90117)) (node (lf 7583834153) (lf 8707854071681992327180) (lf 7583834153) (lf 7583834153)) (lf 16712016103) (lf 3539327)) (node (node (lf 9887652997285959254020) (lf 963865985285799982) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 614467) (lf 129750157590548) (lf 614467) (lf 614467)) (lf 13872528070710259515480) (lf 981891932693938220)) (node (node (lf 51131384569877) (lf 107764957872148) (lf 51131384569877) (lf 51131384569877)) (node (lf 7852466259) (lf 120954064437308) (lf 7852466259) (lf 7852466259)) (lf 17249050873) (lf 85769423388688)) (node (node (lf 57727112241161) (lf 909801896485748744) (lf 57727112241161) (lf 57727112241161)) (lf 8389369885) (lf 3211591) (lf 7084324427007554584600))) (node (node (node (lf 4630585349) (lf 864783494948585512) (lf 4630585349) (lf 4630585349)) (node (lf 12953510041) (lf 1062942977795899412) (lf 12953510041) (lf 12953510041)) (lf 13429788193594314407980) (lf 13086867472)) (node (node (lf 1812111379) (lf 1135009369001164858) (lf 1812111379) (lf 1812111379)) (node (lf 1908935) (lf 972868786762481702) (lf 1908935) (lf 1908935)) (lf 16980599019) (lf 878304194132918326)) (node (node (lf 1319067) (lf 1062954526560845862) (lf 1319067) (lf 1319067)) (node (lf 7852498965) (lf 8117540277710028996676) (lf 7852498965) (lf 7852498965)) (lf 3178765) (lf 864785690750451728)) (node (node (lf 102815948431499) (lf 7748515291257270468616) (lf 102815948431499) (lf 102815948431499)) (lf 876645) (lf 3375457) (lf 9150548914451132366872))) (node (node (node (lf 11208351879) (lf 783720900679024684) (lf 11208351879) (lf 11208351879)) (node (lf 67624059232307) (lf 127550328635412) (lf 67624059232307) (lf 67624059232307)) (lf 70926084186217) (lf 107212585041944)) (node (node (lf 12282159239) (lf 136347495825504) (lf 12282159239) (lf 12282159239)) (node (lf 14698504331) (lf 8707854088174666743850) (lf 14698504331) (lf 14698504331)) (lf 114852675792889672121417788) (lf 13087014990)) (node (node (lf 2214797329) (lf 1044942878508122180) (lf 2214797329) (lf 2214797329)) (node (lf 5973401625) (lf 1062958371496099910) (lf 5973401625) (lf 5973401625)) (lf 3522847) (lf 100062001020944)) (node (node (lf 59927477723149) (lf 972854491231715340) (lf 59927477723149) (lf 59927477723149)) (lf 7315726437) (lf 3309929) (lf 6862972507520915324956))) (node (node (node (lf 2885787659) (lf 94565516820524) (lf 2885787659) (lf 2885787659)) (node (lf 68723570745373) (lf 1044946171204288532) (lf 68723570745373) (lf 68723570745373)) (lf 8121147479) (lf 878296496611885096)) (node (node (lf 3959660571) (lf 1044940126038065160) (lf 3959660571) (lf 3959660571)) (node (lf 1062970471896088716) (lf 129750157590578) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 2056431) (lf 756688302966505488)) (node (node (lf 125355869667460) (lf 1062968272133914712) (lf 125355869667460) (lf 125355869667460)) (node (lf 121510733439179) (lf 1062968267100749912) (lf 121510733439179) (lf 121510733439179)) (lf 3506487) (lf 119853210615824)) (node (node (lf 4362461229) (lf 1044912086343712780) (lf 4362461229) (lf 4362461229)) (lf 16040927463) (lf 3449251) (lf 85769423945756)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783718701655769128) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11289920813158002606098) (lf 1062926485658894348) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1925227) (lf 13087146019)) (node (node (lf 1171471) (lf 1116988373153480750) (lf 1171471) (lf 1171471)) (node (lf 1728707) (lf 990883183661121574) (lf 1728707) (lf 1728707)) (lf 16712130793) (lf 1135001672419213347)) (node (node (lf 85837127663781805736280076) (lf 122610042732564) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 6241804309) (lf 7453376426261984362564) (lf 6241804309) (lf 6241804309)) (lf 3162371) (lf 783718697226534928)) (node (node (lf 15637749927) (lf 1062924286098046984) (lf 15637749927) (lf 15637749927)) (lf 138553297944732) (lf 3359055) (lf 7895990173451506008088))) (node (node (node (lf 9463472261) (lf 963862685677174824) (lf 9463472261) (lf 9463472261)) (node (lf 1581209) (lf 111055640870932) (lf 1581209) (lf 1581209)) (lf 15906676909) (lf 13087146000)) (node (node (lf 115459056910483) (lf 963875880890449984) (lf 115459056910483) (lf 115459056910483)) (node (lf 1613961) (lf 945849385739501610) (lf 1613961) (lf 1613961)) (lf 16846315707) (lf 107214598307894)) (node (node (lf 1826977) (lf 972882534281707562) (lf 1826977) (lf 1826977)) (node (lf 1761367) (lf 8560280149878373056580) (lf 1761367) (lf 1761367)) (lf 3227925) (lf 94565516541968)) (node (node (lf 1053937981860438154) (lf 882780301540491272) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 106994141370981130044981282) (lf 3490145) (lf 6346436651858344083484))) (node (node (node (lf 1122313) (lf 7896026213243641315372) (lf 1122313) (lf 1122313)) (node (lf 104466155389082) (lf 909834881834975252) (lf 104466155389082) (lf 104466155389082)) (lf 8255348851) (lf 878297595318222876)) (node (node (lf 13745439023113) (lf 860264503768612872) (lf 13745439023113) (lf 13745439023113)) (node (lf 1941707) (lf 107756703416370) (lf 1941707) (lf 1941707)) (lf 1153060609606910172) (lf 117660831187030)) (node (node (lf 6510092321) (lf 1062957271447494724) (lf 6510092321) (lf 6510092321)) (node (lf 8120967257) (lf 8560280153176907939914) (lf 8120967257) (lf 8120967257)) (lf 3162411) (lf 1116994970222805008)) (node (node (lf 129753983303820) (lf 76973598736396) (lf 129753983303820) (lf 129753983303820)) (lf 7315693637) (lf 3260781) (lf 9297978754052024352796))) (node (node (node (lf 9597722763) (lf 9150548925446248644652) (lf 9597722763) (lf 9597722763)) (node (lf 516143) (lf 990907372917112852) (lf 516143) (lf 516143)) (lf 16712130803) (lf 878307491728326696)) (node (node (lf 10537361555) (lf 122604941901836) (lf 10537361555) (lf 10537361555)) (node (lf 12322920488879339945998) (lf 990899676335603772) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 2023615) (lf 963853888912556048)) (node (node (lf 88859811084653856798556166) (lf 1062977068226936936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8191345281055680184474) (lf 1062977063193772136) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3522875) (lf 136347495825424)) (node (node (lf 3154452497) (lf 7453367388276404027404) (lf 3154452497) (lf 3154452497)) (lf 16040911015) (lf 3244411) (lf 1134992876326748188)))) (node (node (node (node (lf 1597573) (lf 819747497601056808) (lf 1597573) (lf 1597573)) (node (lf 11437512784544503480342) (lf 972868784883023892) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 7181262891) (lf 94562496643088)) (node (node (lf 5301723143) (lf 864791190456238134) (lf 5301723143) (lf 5301723143)) (node (lf 56630687948871) (lf 7969876236634862157862) (lf 56630687948871) (lf 56630687948871)) (lf 2056315) (lf 878307492130979886)) (node (node (lf 990879889489084556) (lf 129757338238996) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6241853509) (lf 8560199085085080240196) (lf 6241853509) (lf 6241853509)) (lf 3260675) (lf 92364211552272)) (node (node (lf 1908905) (lf 8707628889501600137224) (lf 1908905) (lf 1908905)) (lf 778319) (lf 3408215) (lf 7896026202248525037592))) (node (node (node (lf 1105927) (lf 92366493712424) (lf 1105927) (lf 1105927)) (node (lf 2039961) (lf 127550328553492) (lf 2039961) (lf 2039961)) (lf 7584211023) (lf 878294296514854936)) (node (node (lf 1237015) (lf 1116998268758130752) (lf 1237015) (lf 1237015)) (node (lf 1777801) (lf 93466273480746) (lf 1777801) (lf 1777801)) (lf 2072701) (lf 963877535123947578)) (node (node (lf 1826971) (lf 127556167467058) (lf 1826971) (lf 1826971)) (node (lf 9076798002144061571270) (lf 1044942873474957380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3424537) (lf 864786790262095888)) (node (node (lf 4094009387) (lf 972852294088065032) (lf 4094009387) (lf 4094009387)) (lf 1876163) (lf 3195235) (lf 7895963154052764991516))) (node (node (node (lf 9739988966106397196292) (lf 837764096207568940) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35738222026797) (lf 1044942872669356052) (lf 35738222026797) (lf 35738222026797)) (lf 137455464243410) (lf 963877533110681628)) (node (node (lf 10330573011789929414664) (lf 105012487667720) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 14832722061) (lf 1062957271447273522) (lf 14832722061) (lf 14832722061)) (lf 974959) (lf 119859854573658)) (node (node (lf 319523) (lf 1004423676470984774) (lf 319523) (lf 319523)) (node (lf 16711885015) (lf 8117540285406610391122) (lf 16711885015) (lf 16711885015)) (lf 3522863) (lf 105560632983568)) (node (node (lf 96218744414351) (lf 8707610877302113878028) (lf 96218744414351) (lf 96218744414351)) (lf 1941733) (lf 3441009) (lf 7896071240443822080028))) (node (node (node (lf 13624369291) (lf 1135001672419770412) (lf 13624369291) (lf 13624369291)) (node (lf 1564847) (lf 1044953867785797652) (lf 1564847) (lf 1564847)) (lf 16577880247) (lf 107213658783784)) (node (node (lf 12550627475) (lf 891817738975625228) (lf 12550627475) (lf 12550627475)) (node (lf 133605361377491) (lf 909835981346619452) (lf 133605361377491) (lf 133605361377491)) (lf 2105473) (lf 1134990677302771728)) (node (node (lf 819750800968704134) (lf 630578718649188360) (lf 819750800968704134) (lf 819750800968704134)) (lf 6510321755) (lf 3547567) (lf 702645112269930520)) (node (node (lf 7583686673) (lf 8560172032700990390284) (lf 7583686673) (lf 7583686673)) (lf 1908841) (lf 3441021) (lf 6862963506918730334248)))) (node (node (node (node (lf 1597579) (lf 837761897184313384) (lf 1597579) (lf 1597579)) (node (lf 1499305) (lf 93462515236884) (lf 1499305) (lf 1499305)) (lf 15772246187) (lf 107214866432016)) (node (node (lf 95667109314694) (lf 9150449853951027707962) (lf 95667109314694) (lf 95667109314694)) (node (lf 14430036103) (lf 945847188998209574) (lf 14430036103) (lf 14430036103)) (lf 8255266907) (lf 107214061436974)) (node (node (lf 221207) (lf 105014500933670) (lf 221207) (lf 221207)) (node (lf 5973254165) (lf 8117513256112264724548) (lf 5973254165) (lf 5973254165)) (lf 3178761) (lf 1134999473395925008)) (node (node (lf 90068884532266470469812234) (lf 990866690986704904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 12986944728738600517664) (lf 3359067) (lf 864774698855563288))) (node (node (node (lf 4765048839) (lf 1134999473396514856) (lf 4765048839) (lf 4765048839)) (node (lf 1116998272919339160) (lf 108856349261844) (lf 1116998272919339160) (lf 1116998272919339160)) (lf 16040943791) (lf 878304192119652376)) (node (node (lf 5838921751) (lf 117655261151318) (lf 5838921751) (lf 5838921751)) (node (lf 58829979639883) (lf 882798993238163498) (lf 58829979639883) (lf 58829979639883)) (lf 68727329235005) (lf 1135014320964337722)) (node (node (lf 8191210140627507527822) (lf 127556167467068) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 9076798001593970114710) (lf 945864781184254022) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522845) (lf 1116988373152940048)) (node (node (lf 59926403964941) (lf 76969169551372) (lf 59926403964941) (lf 59926403964941)) (lf 1990891) (lf 3342691) (lf 9297915703657241051164))) (node (node (node (lf 10268778629) (lf 864785692898099244) (lf 10268778629) (lf 10268778629)) (node (lf 68723570860077) (lf 1044943972181000212) (lf 68723570860077) (lf 68723570860077)) (lf 13724936103172250681444) (lf 1134992876326379548)) (node (node (lf 10805780617) (lf 909832137216704520) (lf 10805780617) (lf 10805780617)) (node (lf 1941725) (lf 115456506216498) (lf 1941725) (lf 1941725)) (lf 2105583) (lf 138551552344160)) (node (node (lf 1384581) (lf 972888583004946506) (lf 1384581) (lf 1384581)) (node (lf 50033349713947) (lf 8560280160873489334360) (lf 50033349713947) (lf 50033349713947)) (lf 3277107) (lf 7516831760)) (node (node (lf 1071961176664260774) (lf 882782497342373900) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7986815079) (lf 3277173) (lf 1134992876326469660))) (node (node (node (lf 24740957921293) (lf 7896071250339426730030) (lf 24740957921293) (lf 24740957921293)) (node (lf 140750441922720) (lf 1062970465587003412) (lf 140750441922720) (lf 140750441922720)) (lf 2039929) (lf 878301994438541356)) (node (node (lf 14698373275) (lf 122604942688268) (lf 14698373275) (lf 14698373275)) (node (lf 1089988771729391762) (lf 1062968266563715132) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8658034801) (lf 837755296490422288)) (node (node (lf 1035927981531652230) (lf 630578722407284744) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 68725718605853) (lf 3260741) (lf 7895963151853741735960)) (node (node (lf 4362444817) (lf 8560262104693537964044) (lf 4362444817) (lf 4362444817)) (lf 66528037642281) (lf 3383707) (lf 8043555127638289121320))))) (node (node (node (node (node (lf 155653) (lf 6715398561528040243240) (lf 155653) (lf 155653)) (node (lf 7583637521) (lf 990868891620835340) (lf 7583637521) (lf 7583637521)) (lf 16712016101) (lf 107212852977692)) (node (node (lf 9887652997286160605188) (lf 9150548926545760272430) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1614019) (lf 91267250143270) (lf 1614019) (lf 1614019)) (lf 13872496543863466164312) (lf 107213927219244)) (node (node (lf 51131384569869) (lf 122608700391444) (lf 51131384569869) (lf 51131384569869)) (node (lf 5973368853) (lf 1062977062656868412) (lf 5973368853) (lf 5973368853)) (lf 17249050817) (lf 1116978477548142608)) (node (node (lf 7046766601) (lf 945830694041583624) (lf 7046766601) (lf 7046766601)) (lf 16980353243) (lf 3293511) (lf 774702704026288152))) (node (node (node (lf 1409392645) (lf 9150449844055423057960) (lf 1409392645) (lf 1409392645)) (node (lf 16711688375) (lf 93466273333268) (lf 16711688375) (lf 16711688375)) (lf 13429788191944845590572) (lf 117660831105040)) (node (node (lf 3422724115) (lf 9298276008120105762874) (lf 3422724115) (lf 3422724115)) (node (lf 1630345) (lf 8707854085975643488294) (lf 1630345) (lf 1630345)) (lf 16980599003) (lf 107214598160438)) (node (node (lf 1319063) (lf 105014501474342) (lf 1319063) (lf 1319063)) (node (lf 7852302357) (lf 8560262135479863541828) (lf 7852302357) (lf 7852302357)) (lf 3293453) (lf 94563234840592)) (node (node (lf 129205167055019) (lf 7969876220142187741192) (lf 129205167055019) (lf 129205167055019)) (lf 876647) (lf 3408225) (lf 83570400690200))) (node (node (node (lf 11208417415) (lf 9297942734051098345516) (lf 11208417415) (lf 11208417415)) (node (lf 67624059232299) (lf 129749620326420) (lf 67624059232299) (lf 67624059232299)) (lf 7584194665) (lf 107212585173016)) (node (node (lf 14429642887) (lf 138546787516512) (lf 14429642887) (lf 14429642887)) (node (lf 1053962173196812426) (lf 990885384295252010) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1153060609606910172) (lf 13087146062)) (node (node (lf 4362346521) (lf 1044957722250641476) (lf 4362346521) (lf 4362346521)) (node (lf 66526963769431) (lf 8117513259410799607882) (lf 66526963769431) (lf 66526963769431)) (lf 3162407) (lf 100063074762768)) (node (node (lf 11611234445) (lf 990868890009632780) (lf 11611234445) (lf 11611234445)) (lf 7852597349) (lf 3178861) (lf 7084333436405832597532))) (node (node (node (lf 5033271307) (lf 1116987273641574444) (lf 5033271307) (lf 5033271307)) (node (lf 532543) (lf 1062960569982205972) (lf 532543) (lf 532543)) (lf 8121147447) (lf 878297596123529256)) (node (node (lf 6107144219) (lf 1062954524547579912) (lf 6107144219) (lf 6107144219)) (node (lf 61028197556295) (lf 891820483057057852) (lf 61028197556295) (lf 61028197556295)) (lf 2056415) (lf 774702701744422928)) (node (node (lf 1368103) (lf 118760074543192) (lf 1368103) (lf 1368103)) (node (lf 121510733439131) (lf 8707908158857985982556) (lf 121510733439131) (lf 121510733439131)) (lf 3522871) (lf 7516979216)) (node (node (lf 3154485265) (lf 1062926485121630220) (lf 3154485265) (lf 3154485265)) (lf 16577798375) (lf 3506553) (lf 1116978477548699676)))) (node (node (node (node (lf 1106053) (lf 9150368779262130241576) (lf 1106053) (lf 1106053)) (node (lf 11289920815357025861650) (lf 91263491948564) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7315742795) (lf 107212584452112)) (node (node (lf 3154255887) (lf 1135002771931398190) (lf 3154255887) (lf 3154255887)) (node (lf 1613893) (lf 1062940778772791334) (lf 1613893) (lf 1613893)) (lf 17249018089) (lf 1135001672419401772)) (node (node (lf 87971467575436) (lf 122610311200788) (lf 87971467575436) (lf 87971467575436)) (node (lf 7852417093) (lf 8707755023276515573828) (lf 7852417093) (lf 7852417093)) (lf 3187075) (lf 819747494782369808)) (node (node (lf 11342766217) (lf 74774575480840) (lf 11342766217) (lf 11342766217)) (lf 794719) (lf 3457359) (lf 783709904489005080))) (node (node (node (lf 1122437) (lf 963862686750916648) (lf 1122437) (lf 1122437)) (node (lf 2040001) (lf 115454224252948) (lf 2040001) (lf 2040001)) (lf 16980484269) (lf 136352529055760)) (node (node (lf 15944596496403) (lf 981890278326222912) (lf 15944596496403) (lf 15944596496403)) (node (lf 14564237449) (lf 93466273398826) (lf 14564237449) (lf 14564237449)) (lf 16846250203) (lf 107214598438966)) (node (node (lf 1269911) (lf 1044940128319766570) (lf 1269911) (lf 1269911)) (node (lf 48934106587207) (lf 8707854102468317904964) (lf 48934106587207) (lf 48934106587207)) (lf 3277077) (lf 1116987273641295888)) (node (node (lf 1053944578930204810) (lf 909801899304763400) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1892581) (lf 3514795) (lf 6715371533333206204444))) (node (node (node (lf 13745036271623) (lf 819749697698054188) (lf 13745036271623) (lf 13745036271623)) (node (lf 137451705688234) (lf 945863679390810132) (lf 137451705688234) (lf 137451705688234)) (lf 7852679219) (lf 878301993364799516)) (node (node (lf 18143619751945) (lf 105012487421960) (lf 18143619751945) (lf 18143619751945)) (node (lf 1663117) (lf 7785119794) (lf 1663117) (lf 1663117)) (lf 139105000063196) (lf 117660831318102)) (node (node (lf 10805813401) (lf 107764958265412) (lf 10805813401) (lf 10805813401)) (node (lf 6510288921) (lf 990902976481296458) (lf 6510288921) (lf 6510288921)) (lf 3244331) (lf 105558351282192)) (node (node (lf 1433647) (lf 747674507984289804) (lf 1433647) (lf 1433647)) (lf 7852564549) (lf 3309933) (lf 837755299040804892))) (node (node (node (lf 11476770955) (lf 94565516967980) (lf 11476770955) (lf 11476770955)) (node (lf 1581247) (lf 1062964968028782612) (lf 1581247) (lf 1581247)) (lf 16712130791) (lf 107213658636328)) (node (node (lf 10537361547) (lf 860278797688422412) (lf 10537361547) (lf 10537361547)) (node (lf 12322920488879339913230) (lf 1044942872669356092) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1958111) (lf 83569326358544)) (node (node (lf 88859811120682653817520134) (lf 127556167565416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 9224371956933029609626) (lf 3350935) (lf 138546787516432)) (node (node (lf 7583686697) (lf 7748515293456293724172) (lf 7583686697) (lf 7583686697)) (lf 16577781927) (lf 3375485) (lf 9298275991627431346204)))) (node (node (node (node (lf 1138823) (lf 819747498674798632) (lf 1138823) (lf 1138823)) (node (lf 12282290327) (lf 1044926379994693652) (lf 12282290327) (lf 12282290327)) (lf 16040960235) (lf 107213926793232)) (node (node (lf 5301985295) (lf 864791191529979958) (lf 5301985295) (lf 5301985295)) (node (lf 12027736546106338197510) (lf 8707745999584586399782) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8389615707) (lf 107214061289518)) (node (node (lf 120956816408716) (lf 12818743316) (lf 120956816408716) (lf 120956816408716)) (node (lf 7852499033) (lf 8707773037675025088580) (lf 7852499033) (lf 7852499033)) (lf 3285391) (lf 92365419511824)) (node (node (lf 1400875) (lf 74774575726600) (lf 1400875) (lf 1400875)) (lf 1827035) (lf 3424599) (lf 819738702581776408))) (node (node (node (lf 1006706695) (lf 1116985074618466344) (lf 1006706695) (lf 1006706695)) (node (lf 12953395353) (lf 129749620244500) (lf 12953395353) (lf 12953395353)) (lf 7584210991) (lf 878296495538143256)) (node (node (lf 3691192343) (lf 1135012667536048192) (lf 3691192343) (lf 3691192343)) (node (lf 1908873) (lf 7453367404769078444074) (lf 1908873) (lf 1908873)) (lf 68727732019261) (lf 981891933633462330)) (node (node (lf 1237135) (lf 12818743346) (lf 1237135) (lf 1237135)) (node (lf 8191327264458147414166) (lf 1062957271984472132) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490073) (lf 963865983540641808)) (node (node (lf 3020251149) (lf 990866692597579784) (lf 3020251149) (lf 3020251149)) (lf 1925351) (lf 3228003) (lf 756690505747988508))) (node (node (node (lf 9740061023700435124228) (lf 864785691690139692) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35738222026781) (lf 1062957271447273492) (lf 35738222026781) (lf 35738222026781)) (lf 8121131123) (lf 981891931620196380)) (node (node (lf 10330573015638421454856) (lf 105012487749640) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1810629) (lf 107759924707378) (lf 1810629) (lf 1810629)) (lf 115457138689183988937637950) (lf 1135026965952036954)) (node (node (lf 352291) (lf 1044943978019749958) (lf 352291) (lf 352291)) (node (lf 14564384921) (lf 972892976018292818) (lf 14564384921) (lf 14564384921)) (lf 3326257) (lf 1116998268757737488)) (node (node (lf 131403384971431) (lf 747674511742386188) (lf 131403384971431) (lf 131403384971431)) (lf 1876165) (lf 3457393) (lf 864776896805077020))) (node (node (node (lf 13624500363) (lf 819750797209681966) (lf 13624500363) (lf 13624500363)) (node (lf 1581121) (lf 1062968266563715092) (lf 1581121) (lf 1581121)) (lf 16577781975) (lf 107213658914856)) (node (node (lf 14698111123) (lf 972882532268441612) (lf 14698111123) (lf 14698111123)) (node (lf 133605092909203) (lf 115456506216508) (lf 133605092909203) (lf 133605092909203)) (lf 8658067577) (lf 756690501989793808)) (node (node (lf 1035927981531660455) (lf 7231754255613330292744) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 68725987057755) (lf 3178821) (lf 6346436649659320827928)) (node (node (lf 4362444841) (lf 8707745985290935238668) (lf 4362444841) (lf 4362444841)) (lf 66528037642343) (lf 3506557) (lf 7084324435803647606824)))) (node (node (node (node (lf 873778601320824964) (lf 9150422822457658785832) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1499289) (lf 882798990016725012) (lf 1499289) (lf 1499289)) (lf 1941613) (lf 105557411520528)) (node (node (lf 1140973581) (lf 9298023806540972556346) (lf 1140973581) (lf 1140973581)) (node (lf 1630405) (lf 8117540261217354580006) (lf 1630405) (lf 1630405)) (lf 8255135803) (lf 107214061568046)) (node (node (lf 188431) (lf 105014501015590) (lf 188431) (lf 188431)) (node (lf 7852466197) (lf 8560235113882099269700) (lf 7852466197) (lf 7852466197)) (lf 3211529) (lf 783720896249823248)) (node (node (lf 102816082665643) (lf 1062924286098374664) (lf 102816082665643) (lf 102816082665643)) (lf 106390194929471084095537184) (lf 3391835) (lf 9150449835259330035736))) (node (node (node (lf 9597689991) (lf 9298275998224501112872) (lf 9597689991) (lf 9597689991)) (node (lf 1531963) (lf 111055640952852) (lf 1531963) (lf 1531963)) (lf 16040911023) (lf 107212584894488)) (node (node (lf 14429659287) (lf 1117010363385905238) (lf 14429659287) (lf 14429659287)) (node (lf 50033081278475) (lf 8117513241818613563434) (lf 50033081278475) (lf 50033081278475)) (lf 68726792364093) (lf 107215269527616)) (node (node (lf 1318945) (lf 909834889686761540) (lf 1318945) (lf 1318945)) (node (lf 1777753) (lf 8560262136579375169606) (lf 1777753) (lf 1777753)) (lf 3359007) (lf 1135002771930857488)) (node (node (lf 4094009357) (lf 76969840640012) (lf 4094009357) (lf 4094009357)) (lf 1925315) (lf 3178857) (lf 6420241642551826022428))) (node (node (node (lf 11342651529) (lf 864785693971841068) (lf 11342651529) (lf 11342651529)) (node (lf 68723570860061) (lf 1062958370958917652) (lf 68723570860061) (lf 68723570860061)) (lf 2023543) (lf 1135014318951071772)) (node (node (lf 14563877001) (lf 972882532000006152) (lf 14563877001) (lf 14563877001)) (node (lf 1810573) (lf 118755041148978) (lf 1810573) (lf 1810573)) (lf 2105567) (lf 136352529055856)) (node (node (lf 1876137) (lf 1044946177043005514) (lf 1876137) (lf 1876137)) (node (lf 67626072629275) (lf 8707854113463434182744) (lf 67626072629275) (lf 67626072629275)) (lf 3326259) (lf 117654187327504)) (node (node (lf 1071961176664260750) (lf 76973598982156) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 7047274567) (lf 3252619) (lf 963856089681149980))) (node (node (node (lf 9887580933094851559428) (lf 864786793483468846) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1597507) (lf 120954064437268) (lf 1597507) (lf 1597507)) (lf 70926621122665) (lf 878304193461829676)) (node (node (lf 1286173) (lf 105014500835348) (lf 1286173) (lf 1286173)) (node (lf 1089990970752647314) (lf 118755041148988) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8658034785) (lf 864776894657298448)) (node (node (lf 1384489) (lf 74770146295816) (lf 1384489) (lf 1384489)) (lf 8389402717) (lf 3293509) (lf 756688306724732952)) (node (node (lf 7583834157) (lf 8707836057283482812428) (lf 7583834157) (lf 7583834157)) (lf 13282196226605860044900) (lf 3408255) (lf 774711501327269928))))) (node (node (node (node (node (lf 286725) (lf 7084333443002902364200) (lf 286725) (lf 286725)) (node (lf 7583834129) (lf 8707908114877520871436) (lf 7583834129) (lf 7583834129)) (lf 16712016041) (lf 107214866432035)) (node (node (lf 11611119757) (lf 95665028595758) (lf 11611119757) (lf 11611119757)) (node (lf 1630403) (lf 882796790993616934) (lf 1630403) (lf 1630403)) (lf 13872528070710259417176) (lf 107213927350316)) (node (node (lf 85837127537679366701088780) (lf 122609103093780) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 6241804357) (lf 127551134302268) (lf 6241804357) (lf 6241804357)) (lf 17249018049) (lf 1134992876326060048)) (node (node (lf 1384615) (lf 972852292208459784) (lf 1384615) (lf 1384615)) (lf 14832853149) (lf 3342663) (lf 774702706307989528))) (node (node (node (lf 4630618117) (lf 9298023796645367906344) (lf 4630618117) (lf 4630618117)) (node (lf 12282306713) (lf 4026941460) (lf 12282306713) (lf 12282306713)) (lf 13429788193594314358828) (lf 119859854393360)) (node (node (lf 14161207443) (lf 105560633098304) (lf 14161207443) (lf 14161207443)) (node (lf 1777861) (lf 1062940779310055462) (lf 1777861) (lf 1777861)) (lf 16980598971) (lf 963877534855512118)) (node (node (lf 1319055) (lf 882810541734133802) (lf 1319055) (lf 1319055)) (node (lf 12544308438262711205956) (lf 8707836088069808390212) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 3326221) (lf 963864884028997648)) (node (node (lf 837765199746654346) (lf 8117450172732132589576) (lf 837765199746654346) (lf 837765199746654346)) (lf 942183) (lf 3440993) (lf 1116976278525444120))) (node (node (node (lf 13356032135) (lf 7084369473998944649260) (lf 13356032135) (lf 13356032135)) (node (lf 94905178124558541550665754) (lf 7785119764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13577380161132323242088) (lf 1135014318682636312)) (node (node (lf 14429905047) (lf 1135043453861691488) (lf 14429905047) (lf 14429905047)) (node (lf 1663173) (lf 8707908131370195288106) (lf 1663173) (lf 1663173)) (lf 140754468946156) (lf 138551552344142)) (node (node (lf 6509830169) (lf 1062957271447273535) (lf 6509830169) (lf 6509830169)) (node (lf 53332287348761) (lf 945866980207509578) (lf 53332287348761) (lf 53332287348761)) (lf 3211559) (lf 864793387331960848)) (node (node (lf 15906218155) (lf 1044912086343385100) (lf 15906218155) (lf 15906218155)) (lf 7047258181) (lf 3195245) (lf 783712104586002460))) (node (node (node (lf 5033385995) (lf 963864884700430380) (lf 5033385995) (lf 5033385995)) (node (lf 516155) (lf 111058459639828) (lf 516155) (lf 516155)) (lf 7986798647) (lf 878301994170105896)) (node (node (lf 6107127827) (lf 105012488208392) (lf 6107127827) (lf 6107127827)) (node (lf 43435743043599) (lf 909834881834975292) (lf 43435743043599) (lf 43435743043599)) (lf 2056383) (lf 783709901133381648)) (node (node (lf 30239724216359) (lf 1062972122370768988) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410684874907) (lf 1044956067614490716) (lf 120410684874907) (lf 120410684874907)) (lf 3359035) (lf 136347495694352)) (node (node (lf 7583686701) (lf 76973599064076) (lf 7583686701) (lf 7583686701)) (lf 15638257863) (lf 3187075) (lf 1134992876326617116)))) (node (node (node (node (lf 1138821) (lf 9297942731852075089960) (lf 1138821) (lf 1138821)) (node (lf 1499191) (lf 882796790993436692) (lf 1499191) (lf 1499191)) (lf 7315742763) (lf 107212852920336)) (node (node (lf 5301739535) (lf 7084387493895012302902) (lf 5301739535) (lf 5301739535)) (node (lf 1459221259480481796) (lf 91267250225190) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16712016089) (lf 1135014320024813612)) (node (node (lf 990879889489084556) (lf 127556167467028) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5570600981) (lf 7969903274725300846660) (lf 5570600981) (lf 5570600981)) (lf 3195139) (lf 837761893560287248)) (node (node (lf 15637749927) (lf 747672312719130632) (lf 15637749927) (lf 15637749927)) (lf 778331) (lf 3424597) (lf 783709905562746904))) (node (node (node (lf 1155205) (lf 9150548923247225389096) (lf 1155205) (lf 1155205)) (node (lf 1384601) (lf 118753161789460) (lf 1384601) (lf 1384601)) (lf 1135037413930598572) (lf 138551552344080)) (node (node (lf 1946361877) (lf 105560633245760) (lf 1946361877) (lf 1946361877)) (node (lf 15637979273) (lf 990885382684377130) (lf 15637979273) (lf 15637979273)) (lf 16846250171) (lf 1135014320695902262)) (node (node (lf 1269903) (lf 107764957872178) (lf 1269903) (lf 1269903)) (node (lf 103367511432038939215151174) (lf 990899677946413124) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326229) (lf 1135001672419213328)) (node (node (lf 1053944579064422538) (lf 8117540244724680163336) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1925349) (lf 3539297) (lf 6862945485923151052828))) (node (node (node (lf 13745036271621) (lf 9150404810258172526636) (lf 13745036271621) (lf 13745036271621)) (node (lf 137451705688218) (lf 972885277557686292) (lf 137451705688218) (lf 137451705688218)) (lf 16577880275) (lf 878304192388087836)) (node (node (lf 48929945329673) (lf 860278797419986952) (lf 48929945329673) (lf 48929945329673)) (node (lf 14832722117) (lf 972885277557686322) (lf 14832722117) (lf 14832722117)) (lf 140754468831452) (lf 1135024766928781398)) (node (node (lf 12953329821) (lf 122608700784708) (lf 12953329821) (lf 12953329821)) (node (lf 8120901657) (lf 1044946172009840714) (lf 8120901657) (lf 8120901657)) (lf 3309867) (lf 963875879145439248)) (node (node (lf 3154468903) (lf 7231871351402665394188) (lf 3154468903) (lf 3154468903)) (lf 15906709733) (lf 3342701) (lf 837755300114546716))) (node (node (node (lf 11476787339) (lf 1116987273641721900) (lf 11476787339) (lf 11476787339)) (node (lf 1564859) (lf 115456506216468) (lf 1564859) (lf 1564859)) (lf 16712130775) (lf 963877533915988008)) (node (node (lf 12550643867) (lf 882810539720867852) (lf 12550643867) (lf 12550643867)) (node (lf 1728595) (lf 1062957271447273532) (lf 1728595) (lf 1728595)) (lf 1958079) (lf 83570400100368)) (node (node (lf 100617059377319) (lf 127558315049064) (lf 100617059377319) (lf 100617059377319)) (lf 9224371956382669815962) (lf 3506497) (lf 1135043453861691408)) (node (node (lf 4362461201) (lf 7969876222341210996748) (lf 4362461201) (lf 4362461201)) (lf 15503777959) (lf 3391869) (lf 6420241649148895789096)))) (node (node (node (node (lf 1204359) (lf 7084387486198430908456) (lf 1204359) (lf 1204359)) (node (lf 1107989974220062870) (lf 1062940778772611092) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15906726059) (lf 107214061027344)) (node (node (lf 11745222795) (lf 864793389479493690) (lf 11745222795) (lf 11745222795)) (node (lf 12027736550504384708614) (lf 882796794214907942) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8389615675) (lf 963877534318641198)) (node (node (lf 120957017759884) (lf 14966226964) (lf 120957017759884) (lf 120957017759884)) (node (lf 6241853461) (lf 909834884653596740) (lf 6241853461) (lf 6241853461)) (lf 3293443) (lf 92366493253648)) (node (node (lf 90068884532267570048622626) (lf 882780298319200264) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 1827031) (lf 3473751) (lf 7896071238244798824472))) (node (node (node (lf 2617319431) (lf 1134999473396383784) (lf 2617319431) (lf 2617319431)) (node (lf 16711688361) (lf 7785037844) (lf 16711688361) (lf 16711688361)) (lf 7449927727) (lf 878297595049787416)) (node (node (lf 5838675991) (lf 9298276011418640646208) (lf 5838675991) (lf 5838675991)) (node (lf 1044953874094915720) (lf 7969876238833885413418) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 68727329366109) (lf 107214866743354)) (node (node (lf 1564823) (lf 107764957872188) (lf 1564823) (lf 1564823)) (node (lf 9076798002144061571222) (lf 909835984165224518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3375389) (lf 95663954444304)) (node (node (lf 7315234859) (lf 1044909888126124040) (lf 7315234859) (lf 7315234859)) (lf 1990887) (lf 3260771) (lf 756690506821730332))) (node (node (node (lf 9740061028098481635332) (lf 7896071249239915102252) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 68723839311931) (lf 107759924707348) (lf 68723839311931) (lf 68723839311931)) (lf 8389599349) (lf 107212853477404)) (node (node (lf 10330573015638421438472) (lf 882810539452432392) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1941701) (lf 108859436351538) (lf 1941701) (lf 1941701)) (lf 2105595) (lf 13087146080)) (node (node (lf 417827) (lf 1062958376529264710) (lf 417827) (lf 417827)) (node (lf 16711884953) (lf 8560280157574954451026) (lf 16711884953) (lf 16711884953)) (lf 3162419) (lf 1135012667535654928)) (node (node (lf 131403384938639) (lf 765688906493804556) (lf 131403384938639) (lf 131403384938639)) (lf 1892455) (lf 3482023) (lf 864776897878818844))) (node (node (node (lf 7453250302387237781643) (lf 837765195719196718) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362575905) (lf 118755041148948) (lf 4362575905) (lf 4362575905)) (lf 16577781943) (lf 1116999921246863400)) (node (node (lf 12550627467) (lf 1004423672578670604) (lf 12550627467) (lf 12550627467)) (node (lf 1089990970954113218) (lf 990910671452045372) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8658067569) (lf 774704900767711248)) (node (node (lf 1035923583082487942) (lf 8117197971152999383048) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 8389369947) (lf 3195205) (lf 6420223625954293252120)) (node (node (lf 3020234769) (lf 882782500563746828) (lf 3020234769) (lf 3020234769)) (lf 66527500754985) (lf 3539325) (lf 774711500119310376)))) (node (node (node (node (lf 872488965) (lf 9297996775047603634216) (lf 872488965) (lf 872488965)) (node (lf 2039991) (lf 972870983906312212) (lf 2039991) (lf 2039991)) (lf 13429788193594314408036) (lf 105557613084688)) (node (node (lf 18143082815497) (lf 1135009369001033786) (lf 18143082815497) (lf 18143082815497)) (node (lf 13356277897) (lf 8560262118987189125158) (lf 13356277897) (lf 13356277897)) (lf 114248065300118170422165562) (lf 1116999921649516590)) (node (node (lf 516119) (lf 882810541465698342) (lf 516119) (lf 516119)) (node (lf 7852499013) (lf 8707809066472044118084) (lf 7852499013) (lf 7852499013)) (lf 3293449) (lf 819749693805658128)) (node (node (lf 96218878664843) (lf 74774575808520) (lf 96218878664843) (lf 96218878664843)) (lf 12987084341976450695200) (lf 3490139) (lf 963853889584152600))) (node (node (node (lf 10134560903) (lf 6862972516317008347180) (lf 10134560903) (lf 10134560903)) (node (lf 33539064487979) (lf 118753161871380) (lf 33539064487979) (lf 33539064487979)) (lf 62129856946281) (lf 963877532842246168)) (node (node (lf 12282159251) (lf 1117010363386036310) (lf 12282159251) (lf 12282159251)) (node (lf 12175328519692063694914) (lf 945849388021465130) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 114852675792889672658419804) (lf 117660831105102)) (node (node (lf 2214830097) (lf 990899676537126980) (lf 2214830097) (lf 2214830097)) (node (lf 6510288983) (lf 8707836089169320017990) (lf 6510288983) (lf 6510288983)) (lf 3440927) (lf 864791188308672528)) (node (node (lf 7315365933) (lf 882782497342128140) (lf 7315365933) (lf 7315365933)) (lf 1990851) (lf 3211625) (lf 7084324429206577840156))) (node (node (node (lf 756688309476966532) (lf 9150449846254446313516) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 68723839311917) (lf 972888576092618772) (lf 68723839311917) (lf 68723839311917)) (lf 8121147507) (lf 774711497837576227)) (node (node (lf 972865490711134344) (lf 990896930509520904) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1941645) (lf 120954064437298) (lf 1941645) (lf 1941645)) (lf 2105535) (lf 138551552344176)) (node (node (lf 1417349) (lf 990910678095855704) (lf 1417349) (lf 1417349)) (node (lf 104575551798932480008470554) (lf 990910673062690904) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3359031) (lf 117655261069328)) (node (node (lf 1071961176664227982) (lf 882782497342455820) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7047274535) (lf 3375481) (lf 981870487116922908))) (node (node (node (lf 9887652990688889487364) (lf 9150449847353957941294) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 565315) (lf 1062977062656868372) (lf 565315) (lf 565315)) (lf 66528306077785) (lf 878307491996762156)) (node (node (lf 33537050976269) (lf 122606955347988) (lf 33537050976269) (lf 33537050976269)) (node (lf 8929206034056095482002) (lf 1044956066809086012) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8657969249) (lf 963856087935844368)) (node (node (lf 2751782921) (lf 74770817384456) (lf 2751782921) (lf 2751782921)) (lf 6510321693) (lf 3342661) (lf 756688307798474776)) (node (node (lf 7583670289) (lf 972854493111320588) (lf 7583670289) (lf 7583670289)) (lf 13282160193960349040680) (lf 3441023) (lf 774711502401011752))))) (node (node (node (node (node (lf 90119) (lf 783718700582027304) (lf 90119) (lf 90119)) (node (lf 11216124835161132335144) (lf 1044912087149379596) (lf 11216124835161132335144) (lf 11216124835161132335144)) (lf 1117020816129425576) (lf 119859854393379)) (node (node (lf 774704907278172292) (lf 1116988373153349678) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1663171) (lf 972868784883204134) (lf 1663171) (lf 1663171)) (lf 13872528070710125199448) (lf 1116999921515298860)) (node (node (lf 85837127663781805736280084) (lf 118760074313748) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7852499027) (lf 129750157590588) (lf 7852499027) (lf 7852499027)) (lf 141304157634752) (lf 774711497837576208)) (node (node (lf 11342766217) (lf 990866690986377224) (lf 11342766217) (lf 11342766217)) (lf 16980353181) (lf 3162443) (lf 9150359763266782461976))) (node (node (node (lf 4630683653) (lf 92366493564968) (lf 4630683653) (lf 4630683653)) (node (lf 1581225) (lf 107756703334420) (lf 1581225) (lf 1581225)) (lf 15906726061) (lf 13087014928)) (node (node (lf 14161240211) (lf 963875879816708160) (lf 14161240211) (lf 14161240211)) (node (lf 1908933) (lf 882798990016790570) (lf 1908933) (lf 1908933)) (lf 16846315739) (lf 981891933365026870)) (node (node (lf 1564833) (lf 891817740988891178) (lf 1564833) (lf 1564833)) (node (lf 12544308438262711205908) (lf 972885279436898372) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 3178773) (lf 94564442800144)) (node (node (lf 1053944579064430763) (lf 8707745983091911983112) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 942187) (lf 3473761) (lf 1116976278525575192))) (node (node (node (lf 7305658333200028598407) (lf 819749695416352812) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 94905178124558541550600218) (lf 891820483057057812) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1990771) (lf 878294296783290396)) (node (node (lf 1253401) (lf 1135043453861691504) (lf 1253401) (lf 1253401)) (node (lf 1810635) (lf 1062942978333311018) (lf 1810635) (lf 1810635)) (lf 140754468946140) (lf 981902379597906006)) (node (node (lf 6509830161) (lf 1062957277017636932) (lf 6509830161) (lf 6509830161)) (node (lf 66526426882073) (lf 972888577971781706) (lf 66526426882073) (lf 66526426882073)) (lf 3309863) (lf 102261024309264)) (node (node (lf 15906218125) (lf 1062926485121302540) (lf 15906218125) (lf 15906218125)) (lf 7852630117) (lf 3244397) (lf 9297942725255005323292))) (node (node (node (lf 5033517067) (lf 963864885774172204) (lf 5033517067) (lf 5033517067)) (node (lf 516151) (lf 972892974139195412) (lf 516151) (lf 516151)) (lf 7986667575) (lf 878304193193394216)) (node (node (lf 6107389979) (lf 105012755857420) (lf 6107389979) (lf 6107389979)) (node (lf 12322920488879339946054) (lf 972885277557686332) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 2023663) (lf 864774695634010128)) (node (node (lf 30239724199943) (lf 122610311397468) (lf 30239724199943) (lf 30239724199943)) (node (lf 9224371956933029675210) (lf 1062970466124005468) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3506491) (lf 138546787385360)) (node (node (lf 4362461225) (lf 7305793435686459179020) (lf 4362461225) (lf 4362461225)) (lf 15638257831) (lf 3219847) (lf 1116978477548830748)))) (node (node (node (node (lf 1204357) (lf 7896026211044618059816) (lf 1204357) (lf 1204357)) (node (lf 11437512784544503578646) (lf 945847186716147732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 8255266891) (lf 107213658325008)) (node (node (lf 5301723147) (lf 8043645207327418089526) (lf 5301723147) (lf 5301723147)) (node (lf 1630279) (lf 7748515307749944885286) (lf 1630279) (lf 1630279)) (lf 1153058410315186392) (lf 878301994572759086)) (node (node (lf 120957017759898) (lf 127558314950676) (lf 120957017759898) (lf 120957017759898)) (node (lf 7852417045) (lf 8117477227315245695044) (lf 7852417045) (lf 7852417045)) (lf 3219847) (lf 864783491727163408)) (node (node (lf 1384585) (lf 765686707470549000) (lf 1384585) (lf 1384585)) (lf 778327) (lf 3359063) (lf 9150368770466037219352))) (node (node (node (lf 1613957) (lf 9298122875837170237480) (lf 1613957) (lf 1613957)) (node (lf 2039977) (lf 120952453480468) (lf 2039977) (lf 2039977)) (lf 1957999) (lf 878287699444989976)) (node (node (lf 10182728842672787832836) (lf 1135012667535917120) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1908953) (lf 1062942977796046890) (lf 1908953) (lf 1908953)) (lf 16846119099) (lf 107214866595898)) (node (node (lf 1564827) (lf 118760074313778) (lf 1564827) (lf 1564827)) (node (lf 103367511432038939215151126) (lf 8707908145663846449220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3375385) (lf 819750793317302288)) (node (node (lf 1417261) (lf 8707836055084459556872) (lf 1417261) (lf 1417261)) (lf 1990885) (lf 3162467) (lf 7084306414808068325404))) (node (node (node (lf 22541666230281) (lf 7084387488397454164012) (lf 22541666230281) (lf 22541666230281)) (node (lf 1126004372998013082) (lf 990899676335603732) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16846315731) (lf 107212853329948)) (node (node (lf 10330573015638421454868) (lf 860280996443275272) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 13624713357) (lf 990899676335603762) (lf 13624713357) (lf 13624713357)) (lf 1056887) (lf 119859854442586)) (node (node (lf 12953329817) (lf 909835989198389318) (lf 12953329817) (lf 12953329817)) (node (lf 66526963769369) (lf 1062960570519355466) (lf 66526963769369) (lf 66526963769369)) (lf 3326251) (lf 105559559241744)) (node (node (lf 91277957943849737030778894) (lf 7969741114352389636108) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1908965) (lf 3285391) (lf 9150422815860589019164))) (node (node (node (lf 11476885643) (lf 1116987273641852972) (lf 11476885643) (lf 11476885643)) (node (lf 1564855) (lf 990910671452045332) (lf 1564855) (lf 1564855)) (lf 16577880279) (lf 981891932425502760)) (node (node (lf 14698127515) (lf 1004410478438940684) (lf 14698127515) (lf 14698127515)) (node (lf 6107619411) (lf 107759924707388) (lf 6107619411) (lf 6107619411)) (lf 9445859000902036996286) (lf 1116976278524854288)) (node (node (lf 100617059360903) (lf 630578715964833800) (lf 100617059360903) (lf 100617059360903)) (lf 1810525) (lf 3522881) (lf 6198808653873847435288)) (node (node (lf 7583834159) (lf 8117450174931155845132) (lf 7583834159) (lf 7583834159)) (lf 9076870068535266164902) (lf 3416479) (lf 6715389554328785485864)))) (node (node (node (node (lf 1597575) (lf 837761896110571560) (lf 1597575) (lf 1597575)) (node (lf 1581239) (lf 91267250044948) (lf 1581239) (lf 1581239)) (lf 16846250155) (lf 107214597963792)) (node (node (lf 11745222791) (lf 864793390553235514) (lf 11745222791) (lf 11745222791)) (node (lf 15503909063) (lf 7969885243834116915238) (lf 15503909063) (lf 15503909063)) (lf 8255332443) (lf 981891932828155950)) (node (node (lf 270359) (lf 860280998456541222) (lf 270359) (lf 270359)) (node (lf 7852466245) (lf 7969939303522319876164) (lf 7852466245) (lf 7852466245)) (lf 3326211) (lf 1116985074618007568)) (node (node (lf 90068884478223274941366282) (lf 972852292208787464) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 12987084341976450695256) (lf 3490135) (lf 864774697781821464))) (node (node (node (lf 4764803079) (lf 1116985074618597416) (lf 4764803079) (lf 4764803079)) (node (lf 16711688345) (lf 107756703416340) (lf 16711688345) (lf 16711688345)) (lf 7449731119) (lf 878301993096364056)) (node (node (lf 5838659591) (lf 117654187327566) (lf 5838659591) (lf 5838659591)) (node (lf 1663051) (lf 8117450191423830261802) (lf 1663051) (lf 1663051)) (lf 68727329366077) (lf 107214866874426)) (node (node (lf 1826959) (lf 118760074313788) (lf 1826959) (lf 1826959)) (node (lf 9076798002144061472918) (lf 8117513257211776352326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3391773) (lf 95665028186128)) (node (node (lf 59927477723179) (lf 1062924286635638792) (lf 59927477723179) (lf 59927477723179)) (lf 1892547) (lf 3309923) (lf 9150341751067296202780))) (node (node (node (lf 10268778631) (lf 8043645201829859950636) (lf 10268778631) (lf 10268778631)) (node (lf 33539064438813) (lf 909835981346619412) (lf 33539064438813) (lf 33539064438813)) (lf 8121131109) (lf 107212853608476)) (node (node (lf 10268893321) (lf 891817738707189768) (lf 10268893321) (lf 10268893321)) (node (lf 1613965) (lf 111058459639858) (lf 1613965) (lf 1613965)) (lf 2105591) (lf 136352529055840)) (node (node (lf 1417385) (lf 108864469893190) (lf 1417385) (lf 1417385)) (node (lf 136354006220952) (lf 990907374527807570) (lf 136354006220952) (lf 136354006220952)) (lf 3227955) (lf 6443089936)) (node (node (lf 855780147877691534) (lf 8707628891700623392780) (lf 855780147877691534) (lf 855780147877691534)) (lf 7449944167) (lf 3178869) (lf 9150449837458353291292))) (node (node (node (lf 1155085) (lf 9297996778346138517550) (lf 1155085) (lf 1155085)) (node (lf 11806492703664705601568) (lf 1044956066809085972) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16577650871) (lf 1135014319756378152)) (node (node (lf 14698111115) (lf 1044940126306500620) (lf 14698111115) (lf 14698111115)) (node (lf 981902380672499858) (lf 1044953867785797692) (lf 981902380672499858) (lf 981902380672499858)) (lf 8658067553) (lf 819740897712504848)) (node (node (lf 1035927981128999046) (lf 8707493781512778776584) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 6241869853) (lf 3227973) (lf 7084306412609045069848)) (node (node (lf 7583670313) (lf 8117540246923703418892) (lf 7583670313) (lf 7583670313)) (lf 66528037642341) (lf 3359103) (lf 7895981175048344272936)))) (node (node (node (node (lf 1409359877) (lf 7896071247040891846696) (lf 1409359877) (lf 1409359877)) (node (lf 12953510057) (lf 990885382684229652) (lf 12953510057) (lf 12953510057)) (lf 13429734148749317144620) (lf 107215269134352)) (node (node (lf 1140957193) (lf 1116994970223247418) (lf 1140957193) (lf 1140957193)) (node (lf 1777863) (lf 8707836071577133973542) (lf 1777863) (lf 1777863)) (lf 16980599027) (lf 1135014320159031342)) (node (node (lf 86441664369572614215221262) (lf 1044940128051331110) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6241689621) (lf 945863681672626244) (lf 6241689621) (lf 6241689621)) (lf 3326217) (lf 837764092583575568)) (node (node (lf 129204361732267) (lf 7453367386077380771848) (lf 129204361732267) (lf 129204361732267)) (lf 12987084341976450662432) (lf 3318163) (lf 963853890657894424))) (node (node (node (lf 11208302727) (lf 7084333445201925619756) (lf 11208302727) (lf 11208302727)) (node (lf 33539064487963) (lf 120952453562388) (lf 33539064487963) (lf 33539064487963)) (lf 7584211053) (lf 981891931351760920)) (node (node (lf 14429642899) (lf 1135026961187078234) (lf 14429642899) (lf 14429642899)) (node (lf 12175328519691862294538) (lf 972870985785737258) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 114852675792889672658288700) (lf 119859854393422)) (node (node (lf 6509830173) (lf 1004423676336767044) (lf 6509830173) (lf 6509830173)) (node (lf 8120901719) (lf 990900777458040902) (lf 8120901719) (lf 8120901719)) (lf 3490079) (lf 963870381587218448)) (node (node (lf 7315234829) (lf 945832893064839180) (lf 7315234829) (lf 7315234829)) (lf 1089999768121016514) (lf 3260777) (lf 774704905331245084))) (node (node (node (lf 1138699) (lf 9298023798844391161900) (lf 1138699) (lf 1138699)) (node (lf 68723839311901) (lf 990902974870536212) (lf 68723839311901) (lf 68723839311901)) (lf 8121147495) (lf 774711499381112872)) (node (node (lf 1269787) (lf 1004423672310235144) (lf 1269787) (lf 1269787)) (node (lf 14832672909) (lf 127551134302258) (lf 14832672909) (lf 14832672909)) (lf 2056439) (lf 702645106632753168)) (node (node (lf 1876141) (lf 1044957723592818776) (lf 1876141) (lf 1876141)) (node (lf 104576584825608357357961242) (lf 1044953868591235160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3424567) (lf 1117010363385823248)) (node (node (lf 3154485289) (lf 972854491232043020) (lf 3154485289) (lf 3154485289)) (lf 6912794663) (lf 3424633) (lf 9298140883638609985564))) (node (node (node (lf 9887652997286160605194) (lf 963865984212058158) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 581699) (lf 127551134302228) (lf 581699) (lf 581699)) (lf 113643749955258445950943320) (lf 107213927071788)) (node (node (lf 51129237020685) (lf 14965768212) (lf 51129237020685) (lf 51129237020685)) (node (lf 5973368901) (lf 1062970465587003452) (lf 5973368901) (lf 5973368901)) (lf 8657838145) (lf 85768349646864)) (node (node (lf 7046766631) (lf 882780298318872584) (lf 7046766631) (lf 7046766631)) (lf 68725987057693) (lf 3162439) (lf 9150341748868272947224)) (node (node (lf 4362412049) (lf 8560280119092047478796) (lf 4362412049) (lf 4362412049)) (lf 13282196222757368004648) (lf 3506559) (lf 9150359772062875484200))))))
set_option maxRecDepth 524288 in
private def p16706 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f4e07c836a81bb049409980dc979f2e641ce4bad88620ba25d2c4e7066d2e6e249835e973313045cac5d90b452e2e146857b0a7d153e2a7854096ff145c2d04a8f807600f409c45158a2a14fa300c3cd080d17fe08f85b88bfb004c02e45fb879a2f222fcc4bf078e1302299c38b0a6517de13e8b7e8bdf11845e945ed84e22eb2028c27d00a110961a3842486070c0418145e589f62e922f0c3c71715176e1368be08bab07cc54745ab871a2f3a2cfc2031731167613e8b948ae310445cd419582a606520cbc153032d0e761c5839c852b09fc14a421184ce08420b5c15102d505a60a88168839f09a40e7420b82aa082a13bc26304ed0a3613e828c852709fc149435d871a0d72174c39105d114f62b8853c8adf15c42b745698ae215a22b1c5710ac515462b88550823f16ac08f456b8b561672004c56b0011154e2b585528a4b15ac292451f8ad6147a2adc56b0ab514562cf85148a47167c29145d38baa174a2c5c5d50b1516362f0858c8b2717842c945d98bde17b22cdc5ef0b3516d62fc85b48a2f17e428b45998bf216622c7c5f90b1d16262fc85888acb17e42b2455d8bf215722e7c5cf0bb112762ed849c8b5f17942d745098bca1422269c60109a517a62fd84d28b7317fc26945b78bfa134a2dac5f709a512762f4849c875316d41d445b38b660ea22d8c5b1075116be2d783a88a8316e41d4453f8b6e0ea208fc53f023d14f62a0811e8a7714f408f45178a76047a004c5170011145628a80088a231444004450d8a1a0022284c509001109161328244848f0994123435f871a0d7a196c38f06590cbe1c7832e85cf0e4417342eb87220baa15fc281057d0af614082bc87370e2c1cd439787160e5a1ccc38b07312f6e0a48bda97b3061c5ec4bbf830e2efa5d4c39517512ede1368bb6973f051c5cf4ba788222e9a5c6c27f1719076613881d886cf0e4c1b342c3850e0b0a10ac26f04290bd614482f4849709b4125424984da092217ec28905f90bde14482f686730e5419c4337872a0cda19ac39506690bee14482fa86630e541984333872a0cca1b6c39306d90da61c9836886d70e4c1b54bc187a22f025d0c14d17412fa60678be78b4a14c62f0853083b705c40bb83e903b52f965b7817707ce0ad25f1c1d7012e01722cbc5ab0b2d157e2f0855e97c3066c1244bc381da042a507ca0f17852f7e0a68278829f053c13c4bdd812e025400d4bdb871613fc1cd4a8f83ea07dc3a84301951e0c0418d831714952a3e547830f06162932547ca6706462c5a507cbdb141e0c8c5474bdb861e0c2c5064bd980562ee45ebc3ab02c12f561878b1897a713ec1c78bcf05de16642cd85f90bde16842c88ba5022e0cba29cc4fb06920df45e3813f0b5a041c2b8853897a32f4438381fb0e292f460fc82050ff92f3e073849b05de0d7a5e6c349067e229a1cfc38b073d273e5088a8701fa273a3cec34d06920cfc3ce4bcb8b4a177e2f085de978f0e2c09f837d073525d65e3896f92ea0404081896e92eb261c07e897497930f9c2034bc792fa25c407f8998805f0f4c017430394aa2c9c1818b1e96af29ec596830d16ad274e5468a1701fa274a5e2c39508e60a5c19b4bc3942e2a641868a9495e72914579830d15dd2f0601681c702c10936136824c977f00ac01f805c8a9f15ac2a74bbd8022005c02e43eb87d62ee25ddc01500b92ee601f817687d70fac1f484ee84130554104487d83e221f25dbc4a504990be614482f88b83170428ec59f0a392ed61f38172849f09b41274bb384da129412749d7883201cc0d541dd84e207724eac9d713aa06d44f149d7837a06c44eb4aaf83762aba5d8c3c507fd2ebe04f87090e1e07bc38a4bad83b22eae21d8439077d06660a9806103312ea605d8334974f054c03381988af7167c2bd452d8ad614b2017c02f02c12dbe1f68b6e974b0d241cd4ba38a0613225d0c50304f12e7e1c584fd073915661e38558973b122424584ee9737019c0cb45558bca15525ccc1eb04021cc2107c267041d0146010828d00a2146e28d8574972f0f3c0b04b9580420a325c9c3cf1723070c5c7c02d02c114de2d184a18bde14da24fc4a1093e0efa2d4c56d022b16ac2d441138226048408a4b8787522e1c2114b8d87be00e414a45e780de0edc1d981ad01e2006a28dc5e70a352e2e25a842297130ea45c3c5c30bca16ba5c2c443083d2e0e205841e970303b40c64b7f851a108c5bec5770b8f176c2e34b7b88860ff22a4c5490bca15ca5bcc0ff010114ce09f811f073614ec2fc85a08a57173c2954425816a11840698485042714cc2d585e2831b01ac043404387ce0634109804302ed108621283a108412dd62058422800b00140018b748a872de42a144cd84e2076a265c4cb09aa13325bac44b041116f60db85bc8b07167c2c1458796ea15222bfc5e50b0d142e285857e96f317942dd4b778bca15222dec005000210340cb4559896e108a287c50f0b79144e28985588b03143c2c04b758bca170a2a2c5e70a89075e13881d696e717942a1454b8aae176c2a54b71817e030c00d40c1818202f400d427984d609e25b7c04502ed2abe0df81b3155d1e861a58349067a1e82088c125025a04425b6c4dd09aa03b4126469196da1aec30f81f10d212db65b6869b03da18a25b6c1ef040a18525b5c1ef040a1ce213bc14904ed) (ReplayFast.packedGroup 6 0x135c26241a188ee30a207ac1a101ea0922464c8c91249233e0f88168919b082c2ad8540919707343e048c9839a00c23e1c1c3109d1656206841e8a9b027c03e40318f861654018854d1192007c00e88e6919300c42a688c90046232a2a6c031119a1534466803105ae235400f8900919b16543e1454d8042009c46541b383c607e443d4199888606fc20f418987b60ff2018c031030a1f0a018c1b304da09c43e1826f02e60ecc0b88013035a00c449282d704da09c43e1826f02e60ecc0b88013035a062449589231886072446688ce808b06642a68523189500c601880450f86248c138826f04da05cc1d98171002606b462181c9119a0b5446a48cd84e209ac0c18baf05aa23b2022c7c31246310c0e3804505ae2352022c04505ae24b2022c26d05ae251c49a8183088608f440c40318312250401882d711ed00c60c487c3008a254c13f8931188623840a98923035e09c413781710062018404f89190a421424051890c83671f0c2ca88d111962344469818311a2234c3e1828b0312247c2ce85770b8e15d4287857d0a4a011446b88cd0366249a466c7c3008a245c49088cd129e25540d7840b170906ce3e1826f04e206cc1fe83d5030a05ca0d9c7c3008a110c4aa82c905ba253c4788067013e06cc03e48d78516062448f859d0aee171c2ba850f0afa147c01b891b00a6031c4ad48d383122432468c7c30516062448f826d04de09c446b817b02e205cc00983b3035a23442ce85730aaa060c498892b014625ac46c893891a309b413887c304de05ec0b983b302e2004c0d6828b0312247c46888cf01460a342b9855511ca234c46cc44b1891235e3e1828b0312247c022895711c2235c1ed828d0afa15d4292850f07fa110c471892105920b6416e88cf11b22374464806703662de24abc7c30516062448f826f04e216742be851f12ae00c40c2817092af1f0c02289690646255a4b4c28b0312247c2ce805500a615d42bb80c70a1e171c4adc95b0f860a2c0c4891f0b3a15d4287826f04d6061411c84791762027c47b495b8f86062416e82cb12d22ed40c2895b1246102c0d7896b0ab224e25dac26f04d62ed24b4c1890f8609bc1358969176b2ec40c28479047106263e1826f04e206245da4bd780c2018c492891712752f062c1853e8a9f10442a78ba6924709bc1388171001609bc1388bd702e52336136826f04e2069c46681a4923f247c4a083cb12d524860e285f8923f0f141e1894a8b2b061c621458b8b16165248ec213019d246e01b80549233018403e491784da09c447dc41900e606b22b0cbef0ac123ae1a3834f0eb516063af86ef068a1d921f6c5810a190116137827107da01140bc48cd8766004c0bc484f84da09c462247c38f86049c097891b124623ec42788eb021603f4191891d005e063c466889b8376027c37a484f9232246c3e1826d04e209ac4908191113617e448b81b1047a20f442781ed0e3d17e613682710bf1226e48f89231236139426e889a924300b4491891b0f86139426e8b971782247c44dc921098a110c25b81bd10e11f0e272826d09ba09c4135815702be1f0c5c88bc1122e248448d8923098a246425b823d103a21dc0f3889a8f8723ec4758157024e04bc138826b1236042c48c80fd189a1ebc3e181eb0fa9313648d815704da09c462681c5122e08f43d681e70f813136491891b09ca13741388921098a12dc3e381e70f71312e0308080833308f42068198989308f41054c478af60a32622c06b03490a561ed803705292ec61ed8bb0988709bc138803f02e130c61a38c309883099424a85b4982f04940968c16987f0bcc19c44c1892a1302602c01b17ba301261ec9f901fa29c25f9c09317e5306e0a3808d18360e7a61dc1451873033c29885a5073d2e5627b8b94986f13dc1b9839c986b098412d885098670dfc0844c31816a118419744d18b4a169c2ef85d3090a13442224c2f909630b60598463042130ae0808103138130a606283388acb05142b24c27828a034a612c4610901212605980b51091308e0598c1e984303a408540a5814e029409c4c1f89f605141a78564981b02e46064c1d81da2eda5bfc38b068a02d45bf839e98370ba460cc58b0b4d305e042810a982b031419b4c1381760cda608c20303fa1ffa5cac39b172a12fa5e7c4f7179d303e5ee81dc86d30a241438368981b119c10745ff8172119c2ff4c0b8a6214ea604c03507ba1452603c04f17f130160ce84cc8b63143c2d84c0380fa14942be4c018afa0a325ffc50f0ae92ff657d8a3d06462b9a547ca8f00b92fee5ca839a97f304fc1a580ad17f22f1a5e9c1a9034a10645e94b998b36168a127c24f033609e409081251731163e2c785a1073d091e070824681d703a4075801a848f096c1234bb381da2eca5fccbe701a92fde29285cc97eb11bc2774bf3886e0ba25f8c4d903b915b62b68bef822a0e7a5f6c0250101041e09e8be104b6041a5f0c37f09ee0e720a7c503029d093e0cd84d509b2093c0968be097332f84270824e848f125412345f9882a069a2b2c39f17ce034a232c4fd17322e7a21ac09305d50916257836c820f1254070826506fe13dc09f838b0b42168c2b284a10bb2091c12281070212130425f85f900c2103422580a3083e170c5bb85550b5e065c1048465086a16d25f5c4a901e2093a5f0c19b0999)) (q (ReplayFast.packedGroup 6 0x2a4e0b1816d185d16a61a784fe8adb2f6c2d4827689ff13fc2b68276951b170402949d390ba263e102872a893b12742d94445888a07c40f78720888b20fc102871a87d7080c1fc872a83e70fac22281f292bf24341cf495b84061bd242fc463090921462d2846311e1020e4c7885e80ff020c000807e8ba300842e847f383f207d441047f18fe21c8410087068fe3080c10287f28ba3014c28dc51b0b39111627084d9098a056c1e783d3088a06f42e84445879e0f4c27084d9088a256c2e887f1040221c4428825f1701111627084d904f2048422287f1049a257a222c3cf160a0f3c1e984448e5b2004101872c92b72a4c42d45d1960a11165758323148107ce0ad81f284b3111424285df0ba107ce27084d9098a0fac546895b036206ec1d683cf04b2281456281f703e6240a4adc3eb12b62a322e9c9d310b5169e2d385d308892a4e3f982030e41256e27084d9098a256c4388851049a048407682790f7e097c42d495b8fe2138426c820104061c8413c895b12bd2a361e78b02951307b442049d383fe1ca24c8c1fb03fa07dc387498f840a1cb24a9c021059b00d448f82cd00a5096626c825903e613845bf895284b3263c41c82591031263e0fd895317be209412c88148fe3138426c87f092d7155410541f389c21364126812101da09e44b581f3116609843ea496b9072097441049558896028c10543eb82b60faa470c8e105190fae4aa83eb07a625ac4b6c1bd037627cc5048323138d25ae1e9896992da06fc4f289dd064626ea4a9c1fd0e32098437943eb89c2136416d84c9075a00b44b581bd0362254c0fb81f502fe060c1f58aa5154612e43b543eb87d625a4481899092a706c40de8953031a2b1c5608a21097204043dc496b805a138426c82db09920b5c1d6896d088606d44b581f502fe060c4c78a8d151212d43b5498f87d625a4481898e92d7110c16d84d912a620e40c68aad096a2ac24aac95512d6274c5bc48e791ce172a4e9c4e109b20f4c2628b7b02fe2a4c221887110a212dc4e98b818f7e2dfe076824c95272a94549832314292dee27084d9098a1fc64008b7f0f522dec12d827912b61fc25bcc96b07a62de40bf8a85151a0c8c5054b798ffa110c4b6496b92d60eb427084d907a60fac2628b790306269c221896910a1269e4db89a7064626225bcc4d910022de43d48b7f97be2f443f94b7984b625a43f8496b87a625b422187fd03060fac4ce8995064625f21f5c4e109d613641f54209814608224aac4e109b20b6c16b84c912aa2de44b584e1005a092c5c0824c96f720043d4825f0fe52de64b684430ffa21c40bf8a89096a2a324b6caed160e0c8c521495589c2136416d84c905ae0eb44aa896912d721444b5895f04060804390496b92a620043f8825b0f51255627084d90992255422187fd10e2060c27084eb09b225ac1f5c3eb04362efa4b5c99d096a26624aacaed15fe0c74583485190e221444aa825517be216a467c0350ae615f42ba8b730a3e143c467496989c2092c12681d300de06a24afcbdf12aa080c37a871f04b61cb24adc1210499255e27084d9098925563df8c3510e1254e5e88bdf10421c3c0fe87f28a9f0a042a74045838201124a7c14516fd0a66237829891ff0dc447f48e389e6238a46ec3c111b91e8609f8c328bdf0d0c2f743eb98860faa3cec79d0f41163e1a1858e92870f245ba45e5871617924a0c46f187d24e609f8be08ae3054c2b8427789fe09da498c3c50b3924ae22187fc85330ef45b8801b05320cda493c477182911961bf846491c70d24471420f88c6083a034c06b00d21332491c39d18320baa474c31d064629da0b9c21d045e05ca0b4c3dd02d118f631e83be91770d0c47447a586960df453747a18f421e943d0834111752446046843105d5240e03581aa91ff0cf42d58b99073123f60a38c3691df07ec102872691d313ec6124209889608222c7c4fb028a163c61848e5898a0e222d8c5770b8e10720c5c18b17710b365b98518833301ac0d441378b620ff2048c09105b604da048c09111d104de48581991222245425a84e309b6130c166891111ee13ac09b844310e21dac0f181f5111620e40c281dc859b242c0cc8911012223a447b84eb09c604dc26d8129038623fc26484cd04f212ec22188b3111607b43b5419981220b7447282d511dd02460cc82c9012106e608180808123066447b89111246024447e83c1059a240c01281b8924706644858915063a0b1448141b9851a10340dc8061004a0e4c2be85770a4a171c040842301f612c41c4491f87ba00d40c08168920b10540d54199923e24141698903004a23dc1e2828d0aee171c16c89110816066248fc90b122a2426484831d1205242648a82a50626242246fc2a911bd243e01280810a4a300247cc415085923de47c894312da243c18d88f69233051448bc4fb073624365e584848a77164c29d48f992da0c8c48748f7854a257a17ec3b905f917de0128419879217da048c39300e701cc20c82c2811f023c048850891e3177c24248eb825204c408748e7804a311a2dfc5cf0b7d2396474832311f1233e1fe88cf00a5238e1c5837b08aa17945e5848091c32ffc1fe48dd83062dea2c0c8eb0b01236601c816891af11f41fd48d580c601f2469c0ef06d915161ed803705250ffe1ed83fe8a1b151428648d189be) (ReplayFast.packedGroup 6 0x121c433408390c21ca4046842f10de0d240a384fb073e16842c482eb0b4a177c27380830e5a219a041c86f09f605ec0e583290106212c5cc8ac4822f21844358729011a10bc4378349028e13ec1cf85a10b120bac2d2855f0d0a2eac27381170f0a0894425848706a6219a08bc86f02f6072c0638a9306ae0ca45cc8c2d018a212a06aca73088629c2041c16d018900ce01987f70e3500ce1f5822f00661fdc04183eb087210ec0f989d30e461e0406a8225022e0bc41a18855040a1c92178c46305e208140a4872515820cc624385a485e3099c27e838b09c210bc3908855028e023460d80b915820adc2d285a10b2616d428b832f01be0d6c176836d10ad020e01987f709fa0fac21c843b03e610bc27389d30e461e0406a8353044a304c5d48117051e0bc423183310292138426c88e30106112626282d9098d0cc63908857028e02341b8892281ab1c1c102867d077d00ce06a803285cf0a24142833081ab08bc1f54033818e112406a856510921fdc0a284fd07160fac0bd8439087607cc2178ac1187216942d0855f05ce2174434884d0d0e098c10284ff08ce303422380330b6a028c120896b0a310b9e063844901aa15943fb83eb02f6072c2178145158216942ef84fd0e5a0b9a224c5650fee0fac0bd81cb085e0ca4173c14509fa0e2c4e98723022e118c611834f04ce02cc5608ac5187216942d08151173200d400f85df0b1216d448882e700a6217c2408449081e184428c83f707e616ba2b2c21907d500ce06a81451092159461c801f00a600cc01b8035108d1fde11383ea8d0f1a1c1df46838d060efa1f5c3eb0ba5121e23380b909c2139c2c984868feb118405a8345028a0e7c2b285a5030623c2050c145069e2a9405085a48f070d2c0a280ad17d22f1a396c34b016a163c612830f18711c4624d80e706bd133e5b88336890f0cbc176845087d708a41f54483890e133c24143eb887607cc1f5822b080d1c1e30983be87d70fac3c1895687d72194388822b0fea0d2c0a2872b09f62a942d285df0e0e1cb41f5886710e21154612472d8e561fd40a287f7100211844714707828a1cac55285a50bbe13ec1a581cb085e1c1c05083eb10961ca44308871124e02341bd828f12451c4611587f510ca0d2c0a281cb09b20d5c39584fb154a16942ef870707d61ca40278bf917be1efa1f5c72d07d62112383c145154a16842c484fb06521ff4388870712222e642b08bd08f0713642738bfb17fe123c3c147f58a1a1e123c1c865087207cc2168ba108361384217872b0f3a1e0c27d8bb50fea1dcc383858f18360bbc15b87f9070630023fac86509f61fd2600c7730b1e0bb417783670ff12ffe26c84e706522ed4247872a976b219421c81f3085a2e8420d81cb085e2ed25fdcbfb04560d5a5fdc865087207cc2168ba10836072c217832906a21cac5dac78309f62ed43fac7f50f0a1ca460387be976b13ec5d0842f0ee62ec438387a9154a02341be85a51246157c5cc8c2d17a12196432886a8e571cac43747f5976a14323c1c7830fea2ed443047bb870e1eea507c165141d2dfe19b8b7f06612fbe0a280b30cb9203e231880e97c32fec2604bdb816a13dc2b24bd1842e1fba48ec91d09012a961a7865f89f60e7a32ecbe90731031606282148b4f2f44418450d954a07dc0fe86e0859b02e419740d397b61ed2050c0b30a62177c069818310bd01960278c22809b051427e8731176a0d3c38885a7009a07f438580b318462b141668c38809b051427e834f073e16842c4838b0e0e197432f87ef1836023448882670166308c56285170f0e00e461c804d014201942864bdb8f7e07d43804bd18ec607d443547118e2207f43fa4bb98e2607f43fd4bb583ee080c1fc8727069e169a5d8c14502821c4a398c72b03ee1cc229bc537073520b61a2882c975f20dc0fa876897331fb43c34b858dda07e43cc45a7828a169a5c0c1b30889096627c825896ff02fc17d4b7b8166083a0f9c3d103e5224e3a181f911252de64588799115a2b1e27d8ac5828a1582560c4fd073d2a2627e83968ac330b41a7856092b706cc222872911df2a2442d4863951a06222d3c4fd0b4e0e7a423c39f0b4a16842af858905d6211c43148d99816033a42cc0f901e20bea28ec51d00a5214e1a784fb01a6084c2404847985a211a422c455090d1c8e42982050e451e1e1ef88d88e3723bc42c4117908a081438e40d58f0e1c6a068c0d5022e0342420c36f05c11fc63f881f712b51fc637981fd0f5116a60ef85a90ffa1ca40f488408ba717543f885d2917b23043d3834511792a8e0fd81fd0ea51cc638b81fd106d06ce0d981fb03fa079439849918ed207e445841df83be07f40f281f70e1117564c885d48fe71fcc3d3834b118122961a786ec812b0254551454387ba247c2a183fc826f0f7409b47f3869a0d243d141e183f222b445288b1028e023427d82eb18320e7a0efc1e10e2a077c39b41e183c607d440441b383661d440f087368bab1fcc2ea8714859b007c1664ab194a223a453f45d38ba61ff2556c03f007a0852436c4fb028a0d3c1cf48658e4e080c3fd4787869e0d1c432471b8f0e21b41a288688b5316a40f582030e351fb62a38583171916a638381f10fd913fe0a484fe8287050c2d44aa58dc6080c3b94aa380d6075a3c0c781040a1b8a395cc110e55))) (q (q (ReplayFast.packedGroup 6 0x1e9c11382030efd17e613380b30a7911160ff82010ec50f2e254824c84d70f241e283cb16d107be1d983ad080d07b61db83b1080d059e0b38508836324b40f688c9124a06c44a384e504da13741388935047a252c26284b710ed07b60f788ed17ae07b40d7893504d6172c29189010103008c07e808084d706c44a381ed035e09c413688fb1276102c49a8559129507be0e181ed84da06c44a385f9109e23b43dd81ef03da24d20f7c1b1128e17e442788ed037e09c4135844504d606c44a385f9109e23b40df885a83db06fc0f781ed0e3e094c12a88048f7706c44a385f9109e23b40df826d13ae09c4135883f107a0b8449a825504a61eec42145f98362251c49288c9036a24d4138826d10dd06c61368271126a1f042fc8925119206c4437c83d047a24b23e0c935038a071c49288c9125a23b41368127025e09c411e8901021603f43e04869838a1fd2048c091127e21a44b3409181220a9c47b40918122237a01cc15100710246048829b12a1024616b88f507e2024401182d512ca20b604f882c90d30c8c485459b980616722c8c591146a0c2c515459186460c3456c44af86fe04fc5ca433186ea16aa07bc59b0b21033e19880ce81e703dc07940f981f212bc12640f381e6006a122c0f9048912ae1c18366894f129c25583be90cf0e441c7838b116d21961c8838d08160af2423c50b052911be1c3884685ef0d8c17d82f708de304a431c40b057d21862398336884b05040278424812f0764266809702ed1136227844d09dd12f623784ef089e0ce2235c49306ea12f2234c46b08d20efa410c4011041217627e86109043100c24f480588422fdc03f421182ca084238ac70910121c540f688208e13201410281ef0e11201640281f10e1d215e00d8bdd007e0772411c8230e2e081441b4855850e0a0c17048518ed207e4437484d90ba2a8c458484987560ecc21648478856132a422c085022520b601b84430782060c43147ad84aa1eb240ac7af104a096c40a474584aa1fa22d3c7450b4d05d60e981748bdf0dc42f74435886e10d2414c0bf1281209e0aa88cc903300ac3fa480195ee05fc54347f981ae04e23fbc83310520d1c3bd42ff86060c0418c82ff14d905d601f81748feb0f440b0425988c60fe412c47f1987a2bda3eac0fd00891f4e3e9877f06861de23e9c34f10591f3e1a088288f970f3c11245158fde1fec3b98c230ffd00e601c85148f4b07343d0417587d205d23d0c18112a51e0640c82530f6913ae27684eb0ebb029417b475994d20c2c527474b815a1e923a2c74504aa097c3e54745913a094c3f2473f8e7e095412f87ce8e7f1fac12988a28e7b091c2b3811512711cce22a834906f62e520b5c03902d51be637c86fb04b61d1237cc25504be1be232ec42b174504160a28399020a1972398c4fb08c20d0c4af472582ae0132391c7250e461cca392c72503e207b4454472590f2081444047238e9a07bc3ae47078e0e1c8c45881ed11111c8e5b5887c8e0f1c1c3b4472188c21cfa383cb6b0ea51c061a288828d0f0d3c1a3887e8b03031c2c0461d932e027c4ef461b82061c120e7c093039d17a61bf8be08b4f1f4c44a825b115d159645e85a70aca1e8a2d3c34f068e22e22b2c3430f3d158601b8035152d14e645987d504b6225a267c2e7099d14de1ee8a968a330f242e8404d8a32013401982290ba91466116804c8a1b0d4c6094487801a06a2198c5650a5d01360268331036600ca198c04d066110be1bf85370f4104162d1811909420412198c2270b5101362178331009a00cc45681f90ec510be01981fd03f60cc4026874e86630cc402682270b4d0cc6113803303ee01345dc42eb8f4e07ec3cd420f805a06320f0caaf13a9045e3c18119011f02b429c404d806601340478117044e264208bc08f022e01340bd868700660cc4449846303c21bb4059814509f6138426c878311c61c043b58387098d07860e5842f03f2051c3cc8b79154a0d3c2d285e903c1023e0268033011e089c551408f89fa00cc0fe81fb022e01340bd8687039610bc19886e70e7a186c3a5861d028a0d3c0598c23154a158461c80350b4a168400f855f090e1624029820f17320bac28c80a3011d0cc6113804c822f0864026c68700661c6c390804d0e4600cc38384fb022e1c540508742822f0d3c27d81cb085e07d430881170662204a08bc34f09f607d4308808d102616845628589022d0136019871b09f6072c21781f703fa14343858145069e0134552844310a11c8e37681f50ef91c1e41381f50eb11a1e343803303e62eac11387070d7607e4314470783f607f430f468783e600cc38d84fb0d0e1c1c5d5872301421cb2343c4fb0d0e2eac39187250fea1cb630781fd0ce51c9631181fd0d951c8e32181f70c611c8610b85d281a71fc4069471b8e622eba383cbab0d5607dc33246878d0e06841428baa8d0f0a245d54611828e0e7a2b2c0e30a2d05b60598463123900ce0b68729006615940b688ee8bd3121c5cc4565844e00cc2d44439824209e2209cbe707350fae0a288e28653104c21642f19796120a147c59b0bd108961f0840682db00cc2d482271701045e5cc82ea810713cc22a8480806707cc1f58033045e1ca4435814710c202343428bab085e139c43784fb06920e7c2d285a10b120bac147811701061e141128c131096) (ReplayFast.packedGroup 6 0x47c2fa85350ace054412380770326072420d84c109ea13dc36a4233827a1b1435c86d90722023407085f90b5a2e7c36e41b5815606d404682290c7506d608480ab036a08a410b8636836b08cc12781b501c208a431c423387160e4436041b5836a16b41148645127219020dac267041a093c09e83bd002e0ec41dd83b7050a0a242b4853d016202e41138177036a08a431c863d048e0ce40c981f789ce07620dac64506a61b32084c0ab027a0ef41d883bb076e042433f868d072202340da821f0cf21a0c49c85ad03ee17e4119863283ef0a1c14480e301c21a04122867a836b04240fb80aa822318fc1228638821302ac1b781fd00f20a1c14486dd04c2042436882450d6e1b5424a8807036a1cf2084c13d01c6042425085a311fa1b52068c4ab0022034405582270a06005c1db821704f205dc092811103b907de34282030cc10346255850304f2048c0a7824f002202ac09e836f050a0a241c181f70722023406886b50c82099407080ad0446236419d834106661b22111c285051202cc05a81058d52068436440d1820a034431c410584ca0e4409e83bd07620eec1db82850512034431f864311fe126c27e8431173e18f42d0833908b616d2068c13d015a0d2c1cc81050b4a14c404f80d083ef0a1414486af0d821afc31d88ff015a0d2c35e8bef03421a8a055c6270c5202ac115862a815713f41b782230c1a04fc310839d022a10c41c88285051202ac30c826503ee16e42318461046f185c0d0862283ef0a1c1448491092a126c31686250a0610e41b640ab89fa0dbc111860d027e18841ce811508620e441278613015607dc307821f05be185a055c289050e0914312823b06de126424b82170c2e13f409f839d0b4a177c2af827b0452182c1a78bef158a217c5bd80ab07ba0fdc41342238c420e441b782870512085c30b8267045618ac27d84630c5210c40f685a10b6a1244469862509260e1c31641ed89f621b41cb860b06860d4c31140118956004411b8617044607b211bc62903da0de411b860a86f3189c05982370a0a13f45ef860b0f0618320f6c379044e07b21bcc62b0c520de41fc82270c1d0de6313828305120de45aa8b2906162d921bcc37d06e2041e30680ef0c490046255810700210d9e1b386d709fa1b6a1b3c4f909f61b520fac6710dae1b5432086c907f21092083c227002e0edc3cd810700320eec5ef84d916da06ac0ec411183ea00ca083c227010a2f7c26c8017076e0444323401189560064008810700ee021c127836902ae0d9c1bc84cd002e0edc281865d04f2138409286478f360772266c67704061b721bcc379027a13340a886098cce080c35b44cd8942168c49c84658ce2080c36a4369844e0da2216c64b03421942083c227020e0da632382030cad041e26688550836089c083867706d2093c333867304b61254232867086d30ec41dd842c820f133442a83b1077610b412781af040609ec36e86090d6e041c36a4367850e0a241b48367024219f626a827883eb07d439644cd90aa10ac2818279024a131c00c83bb09c212940d584cc8cd3140c21c8bb686f319a41bc837f0d9d19a632a83730ca5187e1c0837b0ca911b6501809f1365066e0cd81c886a30d4423682e68957187c25586bb03fa19f40ab866886a70a1414480bb06a60cca255c6bb0406187a251c2870512128c255484f870a03ba426c12b0246043a421c28305122d44590830d14dd20fe04282e081df03bc1b4483d96da2f7a416c14b021d05b622a834d02d9209612a87329047227c46088c70e7a1f9a405c7f71061201e1bf813f179d1fde38981f1100d1f4e1a780b3184d1f363ba81f10dc11f2626e82788f8f048c0998bf104f11dde3bb820304021b9a395c429084e0efa38dc71b0e551f0e3b581ff11651d163e1877c8a7314e43a287cd04be22823a2c2530e891f0e37681ff0f311dde3708777040a1df23e0c12509991d4e41187c1040608043a947c18ed207fc45847bb909a2144551898e8eab2ff43aa8a37062e29123aac31906362bba39bc7d30fed1c5e40581f10e2d197e52a8313149d162e2c58a73062e2a022c5c31906462d822c3c1b5039a10340b48007032d13261918a70882b07cc19441a7882a069a0f3c59f03ce132226ec12503b9079e0f481e70ea1132639b81ff10f511de013828c874322943b142f38056055c02e40bf850a0a5c05f82f2866b112c10542f3866a0bcc1df41a7920a069c03681dc80fb0094030807d0a4214945bb857d032e0e841464347828e197a174c461068e02d4218808d05d2162c19742df84ce118c2dc40c588ee0312137c01d105909b602084cc836f2c041918ae882cf0cfc2424165836e108c2c38ba682a3038412d8108824f049c38c82051049049e10082030ea900c6497893700620544272826d09ba049c097826f04e2241c051816512ba043c08082df125223ec49087c312b2258426488f30502018c0e084bb004606e43e487c702ce148216fc03104da09c43e041658f7606c416f8907126e1eec0d88127025e23cc08580fd02ca00bc0c7889b11b5059649b803104da09c40ab8165124224a43e0c23d119505964b189370062139426e826f04e2258426284b70f721f240b287c68373018c0dc47bb92c60c8c4834395872a2fd23cdc21702ed1c7e38f879b0dde08143d3471f8dde)) (q (ReplayFast.packedGroup 6 0x118c23f85b9087a1b0a0d6c46307d50546141828705122c3c5a1830b1695052627d839681df03b441640e783522eca04dc28505121ac40d086a0811f137c263408b8116023c131809b0caa0524008801904760eec0d6845505060a240738abd15720c3451140e7811e098c04d8655029212ac22a861f092a0a0c144822905ce08f42c88ad28117022c07782df0116098c04d84f3092a08ec1308019077611541bd8149002206b456e8ac3047a12fc12a85f281170dbc1c2824304a2098c04d84f304ca0984142828905be0e2c0a4801102a2116c231826906721a3c07380b1017610140a2839b0b42145c355808b03d905461b781f5071613cc24a815083eb0524008836903ea1a4a0a4c4950292209216fc09b04c6125413286cf071a088636a810509e6098411085b704ef177c041424384a2026c131826104861b2408286cf0d52082c07b833084ab04541cb4251850a0a240d0839904c6026c279849504ca0a1c22a82510d920414367833105de15ac5a28b390b720b8c3604251850a0a240d082438486026c24a826304c204241ab82510e66051c31142438136098c070824304a309541fb42438bde125439981470c49038613083570211026e04d86d90136023c32d80e104c60344132838b09f6094436983710bde1b3412185a10b6a1b1421886dc84a3026c047884f0cb5090e2f2814506a61912070c2870512124424d88d30da5023e04d823b04c6098400c83bb01c2094416f86d909f604fc1cd85a10b5a15bc17f8277002212ac0d68243011e08a4322424385060a241218241154e2aac1858aa884ef098c04d82510db204fc13084fb05be0e6c2d6856f04ed0bfe27d838b01a209942da82ff0d3e004413bc25304ed0bfe21b86c485bf0df436c425184b6098c141828908aa2bca04dc4a3013508de1418287085620fa04dc26306ce026c36a86d106e208dc12880110d3610dc361425184c215b412882530d0a11bc32b4237850a0a242f786cb03421aac231849b07160dc40a8c26504c216d42d0839681370d9c04d86cf0d7e0e2c1328261050a0a2411b8653027e03845e385ad02a2004425586970452024c31f894f0bf20bfa11bc2df02a30814312409b86ce0994131828505120e3424d80e702a2041411085b90b2e08dc35481a10d920bbc6188627013608142554237871a0d9c1108263020a16e42cb84d304c2082c364862706fe0d4c32081410bf1082e17782cc82a30d9c0a881ed89360e3413282630bde0dc411b8463041616d42d081ec841710c4310415181ce126c132814711fe098c1c6820b04c221742d685a1028e0a141448151085a16d422d8339016214f40468378885b10c41bc415184c221742d084630b6a10c421981510d250da621884370d3509a6142828908c2118c17f42638db60da400882050c55037e2d0860d04c6037c28b808d0c9d037e06f80e7176e1932131c26304d2004432440d1850a0a2423080d0884b0a1c14485b51882124c1194405877a0ec41dd83b7050a0a2423084630c7a068431b43f7845212aa082c28505121184231810487330e3c1c686c686ff02343604111850e0a240884379850a0a2435181a10d7908de1428289046d0dce08a886c86db13ec13082850512120445d80d188c603421b4c69d0db607c43154333850a0a24230846308590bfe36381a10d4d0b9e13084af172a051431742df974212aa130c283051201da123c26304d2004434c42338d9e091435a422188621b02105c20503e2082a10fc3870ca9082e008869483eb10cc36141b585060a240da884306120c7c58b41b585060a245268a67060a29ba0b5c23d0416152c5d3414f87921672055c14f015605ac008862903d618520b5c0ab029e0804314414f815607fc10181e900221a6a055c28505060ad40b5840507e20a241b380ab0daa18a436d8611028e16942ef885f0d56068439886ca815702ac0b540558a360152055c28505060ad4202836707e206d434880ab0c4e07c434c40ab815607c442e869d0b4a177c242845b08c20b9c34a40ab8c5607d44868a8910da02ac305814f0c5907d622d846105ce188a0dac28505120044102862b0c4e052456085a50bbe217c30b81a10e62188a0b5c60f0ce607c43318151840a004208fc3df02d50426141828906022c9c083ca75061a2d4a068c6ad03421b32055c36f06fe0dcc083408984ce09a4347407786760bfa008c4ab002201dc06880ab02120da4055836f045602cc0a080c704ce083400b83b7050a0a1c1448bdf06ce089c26b84d509b205dc46987c703ba0ce404481f507160e742d085890a2e047c33980650db5047e101866b0cda19bc33a8bad06b2163a084c0ab0452190c11382030c61034625580110156085c113866504061aaa04dc6a90442190203bc4ab002202ac1b780d1021206d404d824f050a0a2403b86c50d721ab436c808d04ca03840d086cd0dba13f44a74077823e01dc354821f08c901de12d8495027a201c49c873d0836168c0c984a1039201dc0a8411f849e1a8410f8608813706d4084824f015604f41b78017076e0a1c144820d04ce02cc119809b0d5e1ad41c8808d1272168428b80df01c61acc1b684d509c2089c13c817709b9026e0598267027a0dbc070825b023e1b0427b834b0a66026c217411f84b603840598267027a0e4404685f90a2e) (ReplayFast.packedGroup 6 0xdec3ee411d823a0c84484411d922a0c7c16a894c82370dbc47540b5816a30ea08cc349178d045e06f80f68223119c166406f801a004c037805d01b21fe2086c34906961e3a059c0b306920d2c3bf40b38ef60d344194093816602d404941098806100406340e781ce0432083cbc10525041621b81ce81271fb408f405181260142008c0110e5503de0088c0e81e7004425340ef802203ca075c01110ad039e00880ea81cb004441040e3802211a2070c0111809037e0088baa81a300442f640cf8022127a060c0110181006e008801a818f00441df40b1827e02c2050c4fb014102e62cf8708816f00445ee40b189ee17a2056c4fb022d02ae0a9854e813702d427b846110a6309c25c8412812703dc2d5408f8492048433e824a811709341248417033102261d185b08107139c26c848e80ef0c041818077020d01e61bb838106fa22fa01cc1e70e29005e3bb87448023005c2558039040a00443098017095600e4102820102ae183a00bc22b002d004601c81e503fa07ec00886148073005c01c8079046a12aa03cc629007207e404140398c5200e403c8bbc8073022400b826101560d5401c867301161b2c36a864308ce02e40ff8c27002214bc34d855d0421022604486aa8117005c130804901560d543398643009e18a2044c21d002d020e0ab868480f3005c130835502110146233820a80730d4400b401989c2131a00bc289050e020c1228079002e00640a2826309f60e2c063803904c20a0c14280890666194c02885e50b4a177c240830106ae068432580b301bd02260418c1d0071020e03c8017018e00e40458261050a0a243268387036a0d5c426833909ae023a03cc263003213ec00b80790f06005c04580b3016a026a03cc039094a0a24131801909f6005c0638261050a1e0c058810906ae0ce426b84490071006600b803904c2091c11184a30d9e189c0a0837f00f2020c008808b0d6a00e400c83bb0caa087c11b80e68107189c1bf8017028200e425186cf0446091c13083bd07620eec1db80790caa087c11b81f90d0501e61c68082802f00e4251808b04c6098400c83bb05060a141438289002e0e1c11b80890c0a1ad435986190c7202dc0d584fb06e2051c1a98b43166e2c6455d85e50d6210442d285a108c2164c2cc832f02320d7c24b8079064629a2044c039002e0e1c11b801907762ecc0d4801101de182c0fc8632802f00e4251801700a301441b8837d0ca5014632a83770d9d005e01c84a304c6098400b8051048e041432086270caa1b3c1bf808901c604f41c6821b0d52082c05c853a80a3098427d85e5178e051c3064017802e014401c84a301160bbc0498111045212ac0ff866f03f2055c3404017815a0ef41d883bb076e0a141448016816f00e4251808b0d6618e417783530d6101e62ef858d04c6098413d807880a30ef41d883bb076e0a141448051016e005e31e81a10c16005c25582050c85005e31b801705060edc1448273044e00440bb8631141e18d205bc051015b0d4c311822909560814365408981121902028c5a50b26098c1308461065e02e4028864104361aa203cc47f064e0c941ed83c5004e2e2a028c26309f6014404581110072128c13085a50b26098c230832f0c0e047408d832d071e16842c485df096209ec36886bf08622eb414885b5081e01e423f83f9045a19ba03cc45308ae1272028c26309f609842d2859308c20cbc08c85a10b320d741af840f092e02b4067832304c6115c13085a50b26118419780b7065a177c141828902ce0f6c1808039096209ec14482b114d2260c16c82db004201444988a6b137e15cc20c85af00f2180a02ac02100a9033e13182610b26118419682890506098458b8b19055e0ac416c82db1636268458e826f13d502b6130826308c216942ef808d89f61202041c0ad019d00e601c86d9011a098c22a84f3007207b41c8808b050a0a1c14486b5048e041412286cf06ea11ac04185eb084a0b8c0a882d9169d023601c808b050e0a2404683750465024e14382890c4a091430c408d811a098c22a84f30072022c130828705121ad408282450d9e124c25f82770be10236131803903da0e442598247044102261a986c880730a1414480390342086c0704083967e0b645a0403984c2098c068837b029216942ef808b0072020c350403984c2098c068837b029216942ef80390107118c041403985120a1c122826104c603441bd81490b46176404684fb0d4e124c23584bf083600e4008825f04ba192c33c8085033500e6046826309f60344130837b0292168c2ec846b092616842c485a50b1a04542d681ed0722005c13d83b7050a0a2404481790d1e10dc0498bf3086a16e415d82b908b6118422e845f0d4a0d4c19c86370162051429e835901ca0c941938a990792009c01c40d1811a098c1308289050e022c35c82450da60dc40a485a50bbe0db2046c26104c61154144828701161ae412286d306e205242d085890b4a164c2d680d109f607b41c882850c5a1b740a3808d08622eb40fa86ad03421b341778c31043619120fac26104ce082c2da86cd06b60d4c2fc864483db098c0f684550d8907b6045826304c20a1c14486c50d5e1b04279824507160dec0a486bf0b4a16842d181150926164c2ef85990bb211ac0f6837908c20bbc1978119173507b6279826104ce)))) (q (q (q (ReplayFast.packedGroup 6 0x1324130409b8aca200453889f901fa026a06ac2730e6e0a0c14280d5088627ec07e8af884e703bc0bf83f90aca20044e78296834308e4139803880cb012402685d3042e145438d81a1109621ac3c280650e510686026820307f21b8c39381a10e3909ce007824500ba03ac2738aac82530ed4094426d8106091400780eb007105261bd8126802300441158272827b00ac1364017802e04f40a4834b08890a163d982850f6d00f614882888023003c12282730092085c0158819177e0bcc434842b17c600f416c82b305622114008879d049a0a1a160c7cd0fee308c38582bb83e2200a126c801049a0a6425c82b9857207ac101873a85332d7c0bf8aa080230a645e2801085731dac0f4888a852f0fe404dc7710fd21f6c04d87e085271edc419883b0e7a206a077c0ef0406208a148c29103d6080c39c4291911207a43b44213842607ac10187350e5e308c3724213874207a4109428785120a1c40542898e2e20da143c1bd050e0a1414481f1101a200c0d6877485132fe437042878f6a2fe43be42858f56308c3b74283905620e44188bdb0ef909ee06f81dc84ef2cc41908b2884e700ac434826d977e2f8c01c400f801e2eea134cafb147a0c8457a42638aca02b4101873684c32a440bf8b22816b0d1405a416d89e605b2092c31b0249081e0268206841f070c10741bd89f206f211ac1c5046906d628181b4823313ec08c409b8686026a12fc38f0bfd0976010859a84ab13e42684251814e0bda019c04d0065093654d817f16b1091600685fc826b0c4409a411f848a047c32f4247943a0c8c55f424596422c9c1908a4c826b0c5c09a41bb861206ec58f4243935a060c5ac42239332060c57e4221957e26c45af8b270f4a2a820fec8d517ee2e0a0fdc0bb182613a40bc41b38366205412f8253103906ce3dc87ad0f5d069e5ab81b317aa073a0a8c1a702a102c612d80b083e70df41bd87b882f305e443080c6834711cc0d141ed87560ecc243816083cb0d3c48c40438266010c0ee410f821e08520f1c3730bc502fe14c80bf1051078625684a90211077e3c58687110d06fe27c8484837b13ec27988c2826b047c53d409789d204d419b40159092105404b4013802600520ddc31f039d06ce0e7832316ad00560058014834f0e5423980c6834b0c8c4fe41a3852e0fba0a4c14906960d04453418d814a0be20a1c7eb06f61f8a092c32306422c8208fc31906360c54596410f88ea11c406340ef8e061d243b2873d0ed902b62c0811e813303cc077836a812b118c3c84079834e0762036c7430dda2b1c3b1406b83060842034c06d0131013602681af00d616a2026c09500d601a40d78079021e050c0f08b97001a08ac02681ef03ba1f240d5812d044501e60d7806900d60254138802f021e050c056802b02c207cc0ee812d024a08a403c4143845601340ee81d90f9204b411181a6821f01ac2ea409580d601a40d7802d171e077c0f983ad012a07640d5818d107a174a035c069035e08bc026806b03b2089c0d94087898e137c1f780ce80d706bc117804d044e0564043806900d606cc0ee80f7024a3082035c06b021e022c07681a4821f0774096812505b6043a056c069028606ec12281a3037e2c0c0568aec810f089c0c880868377266c0df89708347278405689dc828706f40dd8977140a27444f980ad844207940f14087835e08bc026818f045a090c0ac817b00d206cc0f687bb039607640c68247010e0a940d181bf069a277a043c069048a06cc0e580ad0286021c4f1897113c227741e4854282871d440a18762815b07ec0fe86fb015a1d3a123c1bd0376281450489d112ee271c1e1891f006a007c2a1854703fa1472122c9cb037e2a2a045c06b01160692121c069035e08bc02681b3046f07740ec812d034e2edc11a423384fe0a04578422389aa0932034c18503be06140348233044508d61e888f8846706bc1198235035e00bc4b44235835e00bc4b642338fea002c006822b042e01340bb88490a0619a413c89050f81088e0c285d4810f06fc04f899a80d306bc0168185171e0eac1d681f300d216a42e98217107a05dc481826c80d307cc04380690b5107b60f681fb170907b637381fd0f31068e0f68af882b7140426240918346056c0484015802a03aa0f3c1e70b3908860f181fd0f41087e28187c8842722141a7878c84230f14470420b81b2035c09c41e3806a0f740c18021078a150c1fe81e3151901be036806e82cb10340b2407581de0b0403a4201814a006a078c0f1003507e600e854c83eb0b4c57641ed835e00bc0f68191160507b60d781ed005e063c1168227045e266c52180cd05d507b623e8b0683cf060c1ee88ce839f073c0f38a6d063a292a0f3c305060e29520e7c75914f506d625284c683430d3c27d885f04261f4a0cdc14d178501e603c8a8e80df01e4037419980f21d720bcc0790979059e03c844c814b01e4052415380f22e720a8c07909dd04e603c813882931e5c19e8794827b04f41a587ce827b1de419e877a82630f7c2d74129875e101a048c3cb018d01e6094807905b20242094c149025204c4085813c829301e416d8090827b01e404884e309b60e4c472411f8dd61ba41a186ee823b0bf4161411b86562e3203cc4db09c60dbc03c811d098501e608d839300f2047c1b883750fc9047e1c980790fbe) (ReplayFast.packedGroup 6 0x85c0b180de802b08d410b801481cf02cc1cf40878a06021a06fc7ef0ff62b1c3b940d18dea080c3df407980f2024602c85d280330064194407986ae0b6415282af02ae05640c281a70066256c0d180f703b201e4053809080cb0b7403240c3836a241205fc7bd0f7e081437a40b3828a04d2058cbc90252034204cc2050f01023e09387c31071016616a8058810707440b8405980260acc00dc01b00260164034c229001d016e03780690401006e00d803900b3004c04782b101061c9200dc08f0876004c05f80570166036c16c842900b20b2404c82dd01b2039c273850d00b6037c276842b0186006c0e28beb036d006e00d806f0161030e27084e703aa06ca047c0130562004c05680b305b221142138429085602fc02d82290a0e07ec0db80f9011d02fe009818f001d02b6117824c807f00fc05681f10ac902ce1518012811f023c0868076811f09c42728031027606b2042c2b9101a20e40f8871880270b7400940758dda07ac372403f83be00fc10d878e807f077c34387008027004c15780850456004c042842b007e0f341f8841b0bf61804112812907ca0f8c16c81c503b2044c114821702ba023c05980750f3a02fa03acbc516fe133c09980c300e902fe08f8291057207840de845503c607da059c0b3037602fc419877f0e961eda042c013055e004c0a0803f0856071408c808502de1d520dbc16f04d9050e01c80dd81ba07720a0c03f00260f3411285fb007207140ec411985b2211201fc19100270b740098229007d02de07f8103148102c605b81d6807f10ac009822b044e085c0e2808f007e0b6442280b10286088c38182030fcd02c6215841b016620ec419881b01621eda036c203045900fe0e281f305b22114215808f0456106c01f8119067605044ba822302fa01b20a0c1b702a208440bf81831319046608c87f307f2054208cc243100201b40a08203023205f44ba4141844212e437887050e961d9a01fc8450856106c05981bb028200fa05fc03f12ea027c05f89f683e710ac0e2808f0456106c0b18b6f056a0cec16c884503e60964036c06d12ea060c0a8406d80da080c08cc1190fc1096619d82590447088c4ba818305050966036846d0423115410187e883e70ad419d81bb04b205060f980bf8282040405f821083e70a140f9846c84b31eac3b78ac70f6507ce04f89ef0646270a0a1c14306fa0e044624119868e0df41bd82610fd101b6036826102321d5c2188258823321b408c86de828307cc0a04285850a25bc4cc425d8576204a125c2f500ed08b63e281e90f69086e1a1834f0f11085610181e9110907de39a8763086609620dbc6ff0dbe028437b41b389d611420d6c707067e1c8a003c00704b9052623e84588027071416e80130676055c21582d90226069c0a8824b029206dc0b7c5390366049c10186f8829305bc29c81490b4d05be05f8211132a060c0d640bf863e0c7452240138026055c01c4013843610ac009806585b2044a009c15702ba004c041821d017e0762009c23903ee05bc03282d9002507de0fb8214843708b406e821b017e075c01c421583ae04cc10a427380c609720f1c48303c604d41cf873104c21e7a00cc4d9003109663a0871304b21d92136c27304d903060608214850729dc13bc0fd13fd004e1418273002609dc188831316610a0e136801316b22d9418b8b2884ef2d7c18e8b2284e709cc188831315dd09ce57d831d15cd09b657a8b01062e2ba2125c24b0492113c42c41b7836e28fa028c7470e821d84028875a84c30fe412a424d8462003a0b6c21b001d050641987130ef6204441a814102d9091609f841e8423265404f89dc819f033c26241e1834a027c4c28323136106960d289c0839f268c04f89ec83771c4c379871901621c320d6c70f09fe1c4a0a3c46303c904fe5be828c827b137c1f74089851a02241084135828e04fc36f410d82ce0bd2078c0f10eb60cfc3b240f186920cf43af40bb8176249c4308176817f2dbc15a403f8f721ecc3b781ad0f55004e0d98539007e0fe4009404581fa0112042c1e10495004e009889904b622d2032c0f501e20922022c0230089017609a811e809304044e2403f836614e41fc873e8077224445588a700a22252014c48f02ce0422008c01113de04044de40138e7e1f5a008c10301fa293a007c2b305620044115800e8023004c007c0110052017404282dd05b604f4122800f00ca0ac401d803f0092085c08680bf0386075a05fc0bf00790436008802900ba00ec01f820f0996075c086824c810b0044122800f010a01960148064827b00442e981c30279069e0d381cf064206ea127c443164906863e6877c82a32ac40a8827682f32e940bc4151956223a418f8b648277025c0a840bf858202fa086c0b30fe6080c0f5810d0e6903564fb80fd14dd026e17c8076812712ec081880480cb00cc07585a880230ac415980110456004e015826c80230aa4151801100920194015815f05660ac40d08217177e0bcc009803d0126026c0598b2314e20c8c5af409b84260982049c03d013602cc05f84430fee1f3459e8a9f0126307a05fc8131062308c3be409b82fe084c5508a9106462842009c03b177e091401581c903260124127819f002609ec27384d912ae02fc5ef82790276035404d87370fe20a1204dc0ef0136080c05682618532)) (q (ReplayFast.packedGroup 6 0x13400780db014a01761e38a6114ae297422183db00ba11f404b40a588160a042258155078e2e1c21183d50b86172405d850b0b9e034c22c805d067e29645c68a1280fb0014003802d096e01341e389b91452102c03184230b9617242e285230b9e143c03e8a31088602c41d281f912f60aac46b8a2c8083003c06c814502ea01040ce80a501d502c602e82a5145901f6156897b003a06e41698a2e800b0b6c058400384fa112c0aa84b7078e102c4a1810d170e170c2e483d707b215fc2e78459061611ec1fa83f300fa00040018005057e0cd41338241051e1c4205cc23d02c902c616580070162102c16b80b88163001c058844b145e03a416b8a2681d30c7400340b1809a001c1e3802d096e108c2e485cf016203a420d84cb03861a2c3448b8708b20b5c0a883f310e103a60c88b9281630b2c003802d05ae12dc1e380b10172059411e8a27063a28ba05cca49063a297a058ca1f063a286a056c18f010500b6079802d1476001c1678a37063a03ea016c0f3005a0b5c51b402d805a03cc4be80ad0162070c50c8067081601340a7857316ee065c0e581cd02b6282a058ca4105ae004c51b40ad88160a040798007144a112c0aa83c7015a05ec0c28191141629042218136815b00bc51b831d016100b6079802d000e28942258155009a0f1c0c7804901da040c51d8281015a2e5c5ec8a4114160f745c384b501630b6c51f40ad820628ec140818f01e6001c512844b02aa01341e3815f038602b40348a19054628e405880e907aa0f7c05d8a0a8163110c05c80b11481040e16580f281db063c07984090816103451d8a190386240c10780ed001d03ee1688a3e81e703ec07982b10ea903ee15480f281ef09fc09840f3937625f40798a37000e01341e3809f01ee09cc51d40f7863a0b1c51f40f3800e25f402689bb003a027c07982c5147503ce20588d50a4a17342f082d3147d038640480a110e5025e2df83fa8127028c225816a811303dc5e9407d87820222036c09702f101860bd806c80bb0f0c0a4405b8382024a003c05d00162a040038a7f00c2052a003c04d00162a040308a550566262c003817b02fa285c07081cb00fa27245c98a451446015c206823d00b6065203ec2b31316001c0bd817d142e03840e583cf17920f9c026815900c229540058a810792244c04f828d00fa15f4511852503a601fc52280e502a603ec08180f3071229ea003c2b3131601340308a5500162a041e481071392027c0034107809a05640308a5500162a041e4828d0aee171c0c88b9314462914206810705b629ea0adc19101c105660308a550042017602e898a827b027c099c3c5000d0186153813d00c20b5c4e4406194fe04cc22183c1013e007402681fd00c1001e00385d08297004c52a413d8552262a02ec05d00f3063c03c800e82670b54540405d80ba0aa452a4061858a299202ec04d056629fc1e280611502110c09e81330386291451185950b862ddc5b985bd00ba072c50b8145830e2efc0a0c229007104f61598a7f00c22a0422183c5009a0a3412285770816171c5328421148a12ec1638a7a80c30acc53f83c5009a07140e38a23148a2724030890f02060b6453d413b806e0fb414a413996ca004c4d9411b84ba1c2a009c021002503b6076814b105a0b445e140df81be294a074c40d17121652070c3e7079e05cc5e440d787fe06242a2829505d2246a05dc0490315016e2a4814e80af002c51a805715a60a9456d831505a62b7202bca351596015c4ed80fd15c207041e48a35121e018c18f8ad7058e2b7202bca3500ae2b7c16b8ad306320abc56d405780ae0b5c569405795c2015c4c98a35003e004e22183c1009a004c1d1824480af015c1598ade80af063c007805715c200ac06c80db15b6016c541811b03960a8c05d844307822b5451a80d7009a01241148bd902ee2b2c1f480e101d2074455581c90b2a170c2e58b770af615c423b8ad7059e2b4a074c9330272076c05280e903862b644ed832b01fa1f4437e81ff0f61046e0c7804902e1016e1518ad508860f04499817f031216ec5bb850b16e6017408d878715562b640e5805a826b01344954133804e00944e4407380e60b82093c157001d0476436834f05e104664468711111d03465bf824a817f02fc06882270f5101ae3fe806b0ff50396072815a821b0f1c2ab85130aaa171c1d485d7083a0fcc22c41078976108a069c0d30a6e2cea048c4630121014e02985c107fd03de20b81a881ab03dc61580d481ef28f44ef80ff15e9037e07e89f281a70f6c1ef8a9c810f255c04340cf9652110c59540c384d6030c59883c7165d030e1e083c3166502de1278b228037006c3fa4071814e01c41b2811c816b1e4c088879e8167118c390409588c20252048c0b3122d021e262813d019d00564d7817d153d002e00a800b04560242041c0db001d002e0488229001501e611485d280d713f405a405d82fe161a02cc33b00b901060208082809308640b6403384fe041a00cc26704bd004e010806a80170b5400a8013001e016416c804907a21fd40198019042e002c5f2806583b216a2024c015012100ce3fa8235001a030a00ac22702ae0614019823712b5004e03c806505b20a94158829f055e0b74009801502f6034c1118975030602dc02489e0802b0f4400c804d044e16a438d8015010e) (ReplayFast.packedGroup 6 0x132c4f78113038202fc0ab81830f7100a601285cc802b030c5778b2d16622ccc4d482db058e007c4fa8b1503820052012c52d0a4a0092013c02704fa2da45b389b712620b6c163857d14122d3c296852500c600960578009009601ea011c0fd140e004c4bc4021806a06045b9816903960a0402b8155006a0f7428485af00be019c2238ab90386022404580a705f5005e0098b06802b110c04f81fc801f003c08080ff13c1003e13b8afc801b008c00640078542000c00382af05ae0b6c0104007854e001a006c01f004e25ca003c00709161224246823104560644002800b0006039401c82710ba6023c0ae81c9033e06742678755002e01dc01481d3001a0c8c2c581e1154226c42b0817d0a31003659284b7164d001e0c88005000e08a41e78bc90f960abc0a14007801e06441e78bc90f9607bc00380050016000c012800d02ba0abc0168217080e0f8c5e4812907e207240c9802b033a087c08b80430f92133c05484f110ce0bb413180150e3e025424285e3022a165c07380b50dd6080c3bd4015805e005401880ef007a00ec0f081ce807b080c21f80b3037e07942ee874718821d9a018c36f004100be1498bb100621cc4436811d005e20ac41784b504a900c638988350f66205c12d861c805f1cc440781e48057064c47d82e106de00f4017802b0062202c0a3811a806300c401d81eb0e6a0284397403b8e8602843b14031842a07a410180e080570684015820300e900be01e803f10c2048c13c8503010a00bc0d08075042a01840f482030e7a21d2017c0cd069e084c405400d82c200340d58064805b0534085402b8f261e8c04887a6804b06441e78bc903de08e408780c5017a04a4157809a801f06441e78bc90f96101c0f7800704920abc01281ed0056003c021810e8057001406e402583220f3c003840707c62f240ae80f50bb603040a0800f8016064407c8007049201cc11c819b176e03e41c44007825e04b40958121001e12342448007066e0ee40c68076801f04b409583cf032200140058129080e2f24023827b0b5205742f381c8800f04ac1e7800b01c61234245806d000e0424097816700ed001e097812d02420f3c27083e1018e114403882e106c60662002c18f00d20a8c0c7800f0106009415480770006001c3aa807904a2082c60b800501f20e0c0b7400580f2063c007800301060aa4003802500ee09441058c170462002c002838911a204a4068400580f2063c007800301060aa4003802500ee09441058c1700560bb43aa836f0462057c0d780490016030c16382db071200144688bb700de010426780870ea613c40168275005e03c40598051073a16942ef808d064627b458680b7164a008c0fe402f83fe0262016cbcd00760e5c2d285a10b26166408c81110e9a22a4101881e804b063c00180830552008608f812500b20c7c5ae401d820203f4501401b84d20c6c18a8b00800f06c418c8030800b1d540038005004e0c8c2c581a5048e1f5402b400786360c6402b8ab913ea01145994005959a2c9c58680931569000e0058005045e08c4007821d004a000c53e801b00420f4c0038a7d078626245218a3308f2060c1628a63005a08f400e402d94fa26240c1802f035e0f4c1e1844b015600765108b91138e007404f802d0536296a016c03700a500861ed83dd14b62dbc50a401b800600141178231001e0094529801b000e0c7416d8a78803729f44c48183009a294c09e89c6800b006c16b801b0006002c0128a7d148628cc5298005035e070c01082cb14c50086510823d000e0f0c22580ab07b6296c14f858a800b0014001800b1312294c0108025000e29f41e1802d030a079c50a402d8016000c01280051312294c010800714fa0f0c02681830ffe11f4539829f14b600dc14680550ae601ac423401b800600940058a7d000a26244e3804d0306027c00d82d30266294a00dc9c71486001c53c84cb022612e430d4005800a0b540c78005005e0094001800714fa049c03480db14e611f43a94005831e020c00180050056063c00d80258016000c15782a7000b162c5294003800e0f1c026802d096e016c0028025000604fc210400380ba016c003800308860b1c474405d800e016c01684b700ba001418b8025063a0a2c00183c703220f3c14685790b9e116423c8129080e0f8c1f282af000e0c04537836101a1001602d8003000a001c163831d1385016e001800500b60b144de405b80060b1404b8a5100fa000c01680ad12fe027c221805b058e293a04bc2af00fb01f408f82c7000501f6162800280bb001c225800300ba0b14513405d874e013400383c7005a12dc002844b1372239c2114003800a001c01684b7009a0f1c02e8003074e112c21189b911ce289a001c41b000a0174420805d000e000c524831714ba0abc53080ad00262602001c00500ba001c01684b7009a0f1c140840b0846170c2e58523000626f4513806302aa07e45c3897f07aa0a8c05d8a4701ee2832001c007005a12dc026840b062e17dc00383c7005a12dc026840b0846170c2bf8865000a26e44e08003055e271202ec005000e00b425b804d012e0174003840b078e108c2e5852300fa018c16982a503f2261c189898480fb0b4c15289c30626270202ec007005a01f422584b7054e0a9414d805c812f063c156829d000e01f4225802d096e))) (q (q (ReplayFast.packedGroup 5 0xc6c5ad401b896e110c3f4401596c627fc00a8b488033006c00140178026001c002800b0006030c0068017132a2b245768aeb15d2277418d81550146112c57382c7053e2b941198ae30816018c1ed80250a81005e0018005001a002c00380c30026005c4ec89f112e627bc16389f3096e0c6c4f6844b014605544f4829f0502102c4f3810d006e0f6c4aa82090b660ea429f8033048208fc2e3852b0b060b94171841d015e0a5422080cb0031005e0018005001a004c003800b002e2cbc4d3894512922cac568815501460b1c589828100c600942c2831b164a0a7c585803702761514284851105ca0c3c29085270a2601ec057895504120274064823f0a76044200bc003000e004c00a801716220b1c59440178006004c00a800b000a12dc00b802b058e0c6c586829f04de2c2200bc9a5058e267a00ac1c10816018c2ac8bf70101004e00380050016000c00e802100262bbc5988b3313ea03f400a836f0976132c1708113023e0adc19d87050fd21f943ec843d0882306a009c003063e001c002800b0076000c005800700ae05540518023003a030c01084770afa00e400b80030016001c02b81550146008c00e80c3004211dc2be8039000a0b1c00f80131411007e23b85750a1e15f4292851f0a5a15cc285827d003e03f40138025063202bc0e0830d00c601fc5a3804f053e035c59a403984fa007c5828a07063e03f45b2802500c60b1c5a640218016001c001802105b6001418f803a804300e416582db0016001c00e80c30006008c00f805701462cc45998a95162a0f7420581a7004216ec46e403985960b6c0058007003a030c0118057030a00e45778b3116662cb458a84bb01722ae40e18183026900e616d800b000e001401c803b82722d9a01cc31f000500a60c28b6e803b002c00e8003054a0b4c5b0831516cd0076001802900720b5c169801c80730b5c014800313ca03fc1698b008053000c014801b854a0b4c00d402985ae00a40018023003e015c0518155000e00e4152829b058a0b4c5ae8b3f16962d94501811304fe018c3f0833d027500e6014800705a6110c5b2402985ae002c1b784cb0976000c01180570146055400381130cb20c5425d801f054a0b145af89fd168e0f040e0806300522dd2011c007000a002c001899d136e008c4d482a505a626c418a89b2804726d41e084770afa149418f89b305b60b1c4bc8023135607040318bec806b12dc29385290aaa171c4aa823b047a00c6210841d035e1024205890315660b4455b402f805e040407e8a00805f278c07f8afe805b05544138257170d002605181550ab600241048037041a2dbc571402b95d2) (ReplayFast.packedGroup 3 0x218c15e8001020a02bc1298206801b102c1408155089604344aa4009800a001c16b82db165100160038003002a0014007800905a62baa004c003000e003c07e82d313e1001600a80130006001400482a505a60c6c06a40098026005c25b800301fa0f0c00889d902aa028c22582c713d20a04205802d021a0f741ed8209139a279c1068028800b005400b8005000600640068ae913ba004c564844b0006028c0aa8005132a0f0c1638ae50502102c0318c09150a0614004854106360f6c573829f15c5005e0058003005e07d4001800b005e0b4c06f40158026001c0058003002e006415282c505a6132c08980150036)) (q (ReplayFast.packedGroup 2 0x1400082d705b62ba2000c00505ae004c0048005000e002c001800d159e2cac49e82cb161e033c000400d85b60012000c4b70816112c1408155021a08240068241047e08ec13283c30172028c01880350b8617342e4857f0b5e154c2e783d907ba0f5c187845908f60fd42dc84d30ad6158c2a8835f185a) (ReplayFast.packedGroup 0 0x400183230025000600980030642)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16706 : (runProg 6 (evenMask 217) (s16706,get4 s16706 0) p16706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h42 h82 h88 h90 h92 h100 h102 h104
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u82 Z1316 82) 90) 92)
  have u94 := (R u92 (R u90 (R u82 Z1325 82) 90) 92)
  have u74 := (R u92 (R u90 (R u82 Z1328 82) 90) 92)
  have u122 := (R u92 (R u90 (R u82 Z1329 82) 90) 92)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s16706 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5207,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1200 24),Z7032,(R u24 Z1200 24),(R u24 Z1200 24)⟩,(R u100 Z2681 100),Z3886⟩,⟨⟨(R Z272 u38 38),(R Z5496 u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7172 u74 74) u122 122),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z3094 u28 28),Z4296⟩,⟨⟨Z690,(R Z6130 u74 74),Z690,Z690⟩,⟨(R u42 Z2139 42),(R (R Z7729 u94 94) u122 122),(R u42 Z2139 42),(R u42 Z2139 42)⟩,(R u127 Z3291 127),(R (R Z4765 u72 72) u120 120)⟩,⟨⟨Z980,(R Z6740 u74 74),Z980,Z980⟩,(R u42 Z2367 42),Z3644,Z4941⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5265 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1426 92),(R Z7080 u74 74),(R u92 Z1426 92),(R u92 Z1426 92)⟩,(R Z2777 u38 38),(R (R Z4020 u72 72) u103 103)⟩,⟨⟨(R u1 Z411 1),(R Z5706 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z7391 u122 122),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,(R u127 Z3152 127),Z4424⟩,⟨⟨(R u79 Z742 79),Z6286,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u42 Z2155 42),Z7759,(R u42 Z2155 42),(R u42 Z2155 42)⟩,Z3372,(R Z4788 u72 72)⟩,⟨⟨Z1057,Z6842,Z1057,Z1057⟩,(R u49 Z2510 49),Z3758,Z5045⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5324 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1454,(R (R Z7125 u74 74) u94 94),Z1454,Z1454⟩,Z2870,(R Z4108 u112 112)⟩,⟨⟨(R u79 Z555 79),(R (R Z5869 u112 112) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1906 102),Z7484,(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3201,(R (R Z4636 u103 103) u112 112)⟩,⟨⟨(R u15 Z763 15),Z6558,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u42 Z2246 42),(R Z7796 u122 122),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3467,(R (R Z4834 u72 72) u112 112)⟩,⟨⟨Z1096,(R Z6896 u74 74),Z1096,Z1096⟩,(R u49 Z2542 49),Z3799,Z5090⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5394 u103 103) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1520,(R Z7149 u74 74),Z1520,Z1520⟩,(R u63 Z3024 63),Z4192⟩,⟨⟨(R u15 Z621 15),Z6018,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1975 102),(R (R Z7632 u89 89) u122 122),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u127 Z3254 127),(R Z4734 u72 72)⟩,⟨⟨(R u82 (R Z913 u81 81) 82),Z6682,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2326,(R Z7848 u122 122),Z2326,Z2326⟩,Z3578,(R (R Z4894 u72 72) u112 112)⟩,⟨⟨(R u24 Z1184 24),(R Z6989 u94 94),(R u24 Z1184 24),(R u24 Z1184 24)⟩,(R u113 Z2621 113),Z3861,(R (R Z5187 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5219 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1259 u26 26),(R Z7036 u122 122),(R Z1259 u26 26),(R Z1259 u26 26)⟩,Z2700,(R Z3962 u120 120)⟩,⟨⟨Z300,(R Z5506 u120 120),Z300,Z300⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7349 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u92 Z3106 92),Z4309⟩,⟨⟨Z695,(R Z6152 u74 74),Z695,Z695⟩,⟨(R u42 Z2143 42),Z7733,(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z3317,(R Z4769 u72 72)⟩,⟨⟨(R u82 Z1000 82),(R Z6746 u74 74),(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R (R Z2397 u106 106) u112 112),Z3680,Z4960⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5299 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 (R u90 Z1432 90) 92),(R (R Z7099 u74 74) u89 89),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,(R u102 Z2798 102),(R (R Z4040 u72 72) u120 120)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z5740 u120 120),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z7417 u89 89),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u127 Z3163 127),(R Z4456 u112 112)⟩,⟨⟨(R u79 Z746 79),Z6330,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2189,Z7763,Z2189,Z2189⟩,Z3415,(R (R Z4796 u72 72) u120 120)⟩,⟨⟨(R Z1072 u81 81),(R Z6847 u122 122),(R Z1072 u81 81),(R Z1072 u81 81)⟩,(R u49 Z2524 49),Z3762,Z5057⟩⟩,⟨⟨⟨Z141,Z5346,Z141,Z141⟩,⟨(R (R Z1494 u89 89) u94 94),(R Z7129 u74 74),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,(R u49 Z2917 49),Z4132⟩,⟨⟨Z567,Z5954,Z567,Z567⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z7578 u89 89) u94 94),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R Z3227 u94 94),(R Z4680 u112 112)⟩,⟨⟨(R u15 Z768 15),Z6563,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u42 Z2254 42),Z7812,(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3517,(R Z4847 u72 72)⟩,⟨⟨(R (R Z1126 u88 88) u94 94),(R (R Z6900 u74 74) u122 122),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R u49 Z2547 49),Z3814,Z5126⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5406,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7159 u74 74),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z3045 127),Z4212⟩,⟨⟨(R u79 Z645 79),(R Z6032 u74 74),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z2001 u40 40),(R Z7693 u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3259 127),(R Z4745 u72 72)⟩,⟨⟨Z940,Z6702,Z940,Z940⟩,⟨Z2343,(R Z7852 u122 122),Z2343,Z2343⟩,Z3596,(R (R Z4901 u72 72) u120 120)⟩,⟨⟨(R u24 Z1188 24),Z6993,(R u24 Z1188 24),(R u24 Z1188 24)⟩,(R u113 Z2633 113),Z3869,(R Z5191 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5243 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1366 u28 28),(R Z7063 u74 74),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u49 Z2719 49),(R Z3987 u72 72)⟩,⟨⟨(R u15 Z318 15),(R Z5604 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1782,Z7357,Z1782,Z1782⟩,Z3124,Z4328⟩,⟨⟨(R Z721 u94 94),(R Z6164 u74 74),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u42 Z2147 42),Z7745,(R u42 Z2147 42),(R u42 Z2147 42)⟩,Z3323,(R (R Z4776 u72 72) u103 103)⟩,⟨⟨(R u92 (R u82 Z1011 82) 92),Z6791,(R u92 (R u82 Z1011 82) 92),(R u92 (R u82 Z1011 82) 92)⟩,(R u63 (R u15 Z2421 15) 63),Z3718,Z4985⟩⟩,⟨⟨⟨Z88,(R (R Z5307 u112 112) u120 120),Z88,Z88⟩,⟨(R u92 (R u90 Z1436 90) 92),(R (R Z7104 u74 74) u89 89),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,(R u63 Z2814 63),Z4056⟩,⟨⟨Z512,(R Z5750 u120 120),Z512,Z512⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z7443 u94 94) u122 122),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,Z3177,Z4492⟩,⟨⟨(R u79 Z750 79),(R Z6438 u89 89),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2236,(R Z7767 u122 122),Z2236,Z2236⟩,Z3434,(R Z4802 u72 72)⟩,⟨⟨(R u24 Z1078 24),(R Z6877 u122 122),(R u24 Z1078 24),(R u24 Z1078 24)⟩,(R u113 Z2528 113),Z3767,Z5067⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5360 u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1502,(R Z7134 u74 74),Z1502,Z1502⟩,(R (R Z2961 u89 89) u122 122),Z4168⟩,⟨⟨(R Z589 u28 28),(R Z5978 u89 89),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u102 Z1959 102),(R Z7595 u89 89),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u63 Z3241 63),(R Z4700 u120 120)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6588,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z2276 100),Z7833,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3543,(R (R Z4856 u72 72) u120 120)⟩,⟨⟨Z1167,Z6930,Z1167,Z1167⟩,(R u113 (R u82 Z2574 82) 113),Z3828,Z5142⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5416 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7164 u74 74),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z3057 127),(R Z4240 u112 112)⟩,⟨⟨(R u79 Z656 79),Z6066,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2121,(R Z7697 u94 94),Z2121,Z2121⟩,Z3264,(R Z4750 u72 72)⟩,⟨⟨(R Z964 u81 81),(R Z6720 u94 94),(R Z964 u81 81),(R Z964 u81 81)⟩,(R u42 Z2349 42),Z3620,(R Z4918 u120 120)⟩,⟨⟨(R u24 Z1192 24),Z6998,(R u24 Z1192 24),(R u24 Z1192 24)⟩,Z2647,Z3876,Z5196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5255 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R (R Z7071 u74 74) u94 94),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,(R u113 Z2745 113),(R Z4004 u72 72)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5661,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u100 Z1800 100),(R Z7387 u122 122),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u63 Z3138 63),(R Z4356 u112 112)⟩,⟨⟨(R u15 Z731 15),(R Z6242 u89 89),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u42 Z2151 42),Z7755,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3351,(R Z4783 u72 72)⟩,⟨⟨Z1048,(R Z6835 u94 94),Z1048,Z1048⟩,(R Z2476 u40 40),Z3733,(R Z5009 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5311 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1445 92),(R (R Z7119 u74 74) u94 94),(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u127 Z2847 127),Z4076⟩,⟨⟨(R u15 Z531 15),(R (R Z5857 u112 112) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1885,(R Z7452 u122 122),Z1885,Z1885⟩,Z3196,Z4512⟩,⟨⟨(R u79 Z757 79),(R Z6522 u94 94),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2241,(R Z7786 u122 122),Z2241,Z2241⟩,Z3458,(R Z4811 u72 72)⟩,⟨⟨Z1086,(R (R Z6888 u74 74) u89 89),Z1086,Z1086⟩,(R u113 Z2534 113),Z3774,Z5072⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z5369 u112 112),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1509,(R Z7142 u74 74),Z1509,Z1509⟩,(R Z2987 u26 26),Z4187⟩,⟨⟨(R u92 Z608 92),Z5998,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z7622 u89 89) u122 122),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,(R u127 Z3250 127),(R Z4720 u112 112)⟩,⟨⟨(R u90 (R u82 Z904 82) 90),Z6610,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2313,Z7843,Z2313,Z2313⟩,Z3559,(R (R (R Z4880 u72 72) u103 103) u120 120)⟩,⟨⟨(R Z1177 u88 88),(R Z6961 u89 89),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u49 Z2596 49),Z3847,(R Z5171 u103 103)⟩⟩,⟨⟨⟨Z261,Z5458,Z261,Z261⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z7168 u74 74),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,Z3071,Z4264⟩,⟨⟨(R u79 Z660 79),(R Z6100 u122 122),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z2133 u106 106),(R Z7725 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3269 63),(R Z4756 u72 72)⟩,⟨⟨(R Z969 u81 81),(R Z6730 u122 122),(R Z969 u81 81),(R Z969 u81 81)⟩,Z2358,Z3637,Z4931⟩,⟨⟨(R u24 Z1196 24),Z7028,(R u24 Z1196 24),(R u24 Z1196 24)⟩,Z2665,Z3881,Z5203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5209,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1201 24),(R Z7033 u122 122),(R u24 Z1201 24),(R u24 Z1201 24)⟩,(R u100 Z2687 100),Z3902⟩,⟨⟨(R Z273 u38 38),Z5497,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7331 u89 89) u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z3095 u28 28),(R Z4300 u112 112)⟩,⟨⟨Z691,(R Z6132 u74 74),Z691,Z691⟩,⟨(R u42 Z2140 42),(R Z7730 u94 94),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u127 Z3294 127),(R Z4766 u72 72)⟩,⟨⟨(R u24 Z989 24),(R Z6742 u74 74),(R u24 Z989 24),(R u24 Z989 24)⟩,(R u102 Z2382 102),Z3649,(R Z4944 u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5266,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1427 92),(R (R Z7081 u74 74) u122 122),(R u92 Z1427 92),(R u92 Z1427 92)⟩,(R Z2778 u38 38),(R Z4028 u72 72)⟩,⟨⟨(R u1 Z414 1),Z5707,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z7393,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u127 Z3153 127),(R Z4440 u103 103)⟩,⟨⟨(R u79 Z743 79),(R Z6290 u122 122),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u42 Z2156 42),Z7760,(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z3378,(R (R Z4791 u72 72) u103 103)⟩,⟨⟨Z1064,Z6843,Z1064,Z1064⟩,(R u49 Z2514 49),Z3759,(R (R Z5051 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5326,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1456,(R (R Z7126 u74 74) u94 94),Z1456,Z1456⟩,(R u24 Z2872 24),(R Z4112 u120 120)⟩,⟨⟨(R u79 Z556 79),(R (R Z5870 u112 112) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1923 u103 103),(R Z7485 u122 122),(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R Z3224 u122 122),(R (R Z4640 u103 103) u120 120)⟩,⟨⟨(R u15 Z764 15),Z6560,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2248,Z7804,Z2248,Z2248⟩,Z3498,(R (R Z4835 u72 72) u120 120)⟩,⟨⟨(R u82 Z1108 82),(R Z6897 u74 74),(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u49 Z2543 49),Z3810,Z5091⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5395 u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7150 u74 74),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z3025 63),Z4196⟩,⟨⟨(R u15 Z622 15),Z6022,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1989,(R Z7688 u94 94),Z1989,Z1989⟩,(R u127 Z3255 127),(R Z4735 u72 72)⟩,⟨⟨Z917,(R Z6686 u122 122),Z917,Z917⟩,⟨Z2328,Z7849,Z2328,Z2328⟩,Z3579,(R (R (R Z4898 u72 72) u112 112) u120 120)⟩,⟨⟨(R u24 Z1185 24),(R Z6990 u94 94),(R u24 Z1185 24),(R u24 Z1185 24)⟩,(R u113 Z2622 113),Z3863,(R Z5188 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5220,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1260 u26 26),(R (R Z7057 u74 74) u94 94),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2706 49),(R Z3976 u72 72)⟩,⟨⟨(R u15 Z308 15),(R Z5507 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1712,(R Z7351 u94 94),Z1712,Z1712⟩,(R u92 Z3115 92),Z4311⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z6156 u74 74),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u42 Z2144 42),Z7739,(R u42 Z2144 42),(R u42 Z2144 42)⟩,Z3318,(R Z4771 u72 72)⟩,⟨⟨(R u92 Z1004 92),(R (R Z6747 u74 74) u122 122),(R u92 Z1004 92),(R u92 Z1004 92)⟩,(R u63 (R u15 Z2411 15) 63),Z3684,(R Z4962 u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5300 u120 120),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R Z7101 u74 74) u89 89),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,(R u102 Z2799 102),(R Z4044 u72 72)⟩,⟨⟨Z460,(R Z5743 u112 112),Z460,Z460⟩,⟨(R u100 Z1859 100),(R (R Z7422 u89 89) u122 122),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u127 Z3164 127),(R Z4460 u120 120)⟩,⟨⟨(R u79 Z747 79),Z6338,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2191,Z7764,Z2191,Z2191⟩,Z3417,(R Z4797 u72 72)⟩,⟨⟨(R Z1074 u81 81),(R Z6862 u122 122),(R Z1074 u81 81),(R Z1074 u81 81)⟩,(R u113 Z2525 113),Z3763,Z5060⟩⟩,⟨⟨⟨Z146,(R Z5349 u120 120),Z146,Z146⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z7131 u74 74),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,(R u49 Z2921 49),Z4140⟩,⟨⟨Z576,(R Z5958 u74 74),Z576,Z576⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R (R Z7587 u89 89) u94 94) u122 122),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R (R Z3228 u94 94) u122 122),(R Z4684 u120 120)⟩,⟨⟨(R u79 Z785 79),(R Z6566 u122 122),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u42 Z2255 42),(R Z7814 u122 122),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3521,(R (R Z4851 u72 72) u103 103)⟩,⟨⟨Z1129,(R Z6921 u94 94),Z1129,Z1129⟩,(R u49 Z2549 49),Z3816,(R Z5134 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5412 u112 112) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7161 u74 74),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z3049 127),(R Z4224 u103 103)⟩,⟨⟨(R u79 Z646 79),Z6038,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z2002 u40 40),(R Z7694 u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3260 127),(R (R Z4747 u72 72) u112 112)⟩,⟨⟨Z941,(R Z6706 u122 122),Z941,Z941⟩,Z2345,Z3613,(R (R Z4902 u72 72) u120 120)⟩,⟨⟨(R u24 Z1189 24),Z6995,(R u24 Z1189 24),(R u24 Z1189 24)⟩,(R u113 Z2635 113),Z3873,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5244 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1375 92),(R Z7065 u74 74),(R u92 Z1375 92),(R u92 Z1375 92)⟩,(R u113 Z2727 113),(R Z3988 u72 72)⟩,⟨⟨(R u15 Z320 15),(R Z5605 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1788 u36 36),Z7360,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u63 Z3127 63),(R Z4340 u103 103)⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R Z6166 u74 74) u122 122),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u42 Z2148 42),Z7746,(R u42 Z2148 42),(R u42 Z2148 42)⟩,Z3324,(R (R Z4780 u72 72) u112 112)⟩,⟨⟨Z1023,(R (R Z6817 u89 89) u122 122),Z1023,Z1023⟩,(R u127 (R u79 Z2443 79) 127),Z3719,(R Z4988 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5308 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1437 92),(R (R Z7105 u74 74) u89 89),(R u92 Z1437 92),(R u92 Z1437 92)⟩,(R u63 Z2815 63),Z4060⟩,⟨⟨(R u15 Z518 15),(R Z5751 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z7445,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,Z3186,Z4496⟩,⟨⟨(R u79 Z751 79),(R (R Z6446 u89 89) u122 122),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2237,(R Z7768 u122 122),Z2237,Z2237⟩,Z3437,(R Z4807 u72 72)⟩,⟨⟨(R u24 Z1079 24),(R Z6880 u122 122),(R u24 Z1079 24),(R u24 Z1079 24)⟩,(R u113 Z2530 113),Z3769,(R Z5069 u112 112)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5365 u103 103),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1503,(R Z7135 u74 74),Z1503,Z1503⟩,(R u42 Z2968 42),Z4172⟩,⟨⟨(R Z590 u28 28),(R Z5986 u94 94),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z7596 u89 89) u122 122),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u63 Z3247 63),Z4708⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6590,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z2277 100),(R Z7836 u122 122),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3551,(R Z4857 u72 72)⟩,⟨⟨Z1168,(R Z6931 u122 122),Z1168,Z1168⟩,(R u113 (R u82 Z2577 82) 113),Z3829,(R Z5144 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5440 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1606,(R Z7165 u74 74),Z1606,Z1606⟩,(R u127 Z3061 127),(R Z4244 u120 120)⟩,⟨⟨(R u79 Z657 79),Z6082,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2125,(R (R Z7722 u94 94) u122 122),Z2125,Z2125⟩,(R u63 Z3265 63),(R Z4751 u72 72)⟩,⟨⟨(R Z965 u81 81),Z6721,(R Z965 u81 81),(R Z965 u81 81)⟩,Z2351,Z3632,Z4921⟩,⟨⟨(R u24 Z1193 24),Z6999,(R u24 Z1193 24),(R u24 Z1193 24)⟩,Z2652,Z3878,Z5197⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5256,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z7072 u74 74),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,Z2753,(R Z4005 u72 72)⟩,⟨⟨(R u24 Z356 24),Z5662,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z7388,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u63 Z3140 63),(R Z4360 u120 120)⟩,⟨⟨(R u15 Z735 15),(R Z6250 u94 94),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u42 Z2152 42),Z7756,(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z3352,(R Z4784 u72 72)⟩,⟨⟨Z1051,(R Z6837 u94 94),Z1051,Z1051⟩,Z2477,Z3735,Z5010⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5312,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1447,(R (R Z7120 u74 74) u94 94),Z1447,Z1447⟩,(R u127 Z2850 127),(R Z4092 u103 103)⟩,⟨⟨(R u79 Z545 79),(R Z5858 u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1886,Z7475,Z1886,Z1886⟩,Z3197,(R Z4544 u120 120)⟩,⟨⟨Z758,Z6538,Z758,Z758⟩,⟨Z2242,Z7788,Z2242,Z2242⟩,Z3460,(R Z4812 u72 72)⟩,⟨⟨(R u24 Z1090 24),(R (R Z6890 u74 74) u94 94),(R u24 Z1090 24),(R u24 Z1090 24)⟩,(R u113 Z2535 113),Z3793,Z5073⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z5370 u120 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1510,(R Z7143 u74 74),Z1510,Z1510⟩,Z3018,Z4188⟩,⟨⟨(R u92 Z611 92),Z6010,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z7626 u89 89) u122 122),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u127 Z3251 127),(R Z4724 u120 120)⟩,⟨⟨(R u90 (R u82 Z905 82) 90),Z6618,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2315,Z7844,Z2315,Z2315⟩,Z3561,(R (R Z4890 u72 72) u112 112)⟩,⟨⟨(R Z1179 u88 88),(R (R Z6970 u89 89) u122 122),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u49 Z2597 49),Z3854,(R Z5180 u120 120)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5461 u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1659,(R (R Z7169 u74 74) u122 122),Z1659,Z1659⟩,Z3082,Z4268⟩,⟨⟨Z671,(R Z6106 u74 74),Z671,Z671⟩,⟨(R Z2134 u106 106),(R (R Z7726 u94 94) u122 122),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3270 63),(R Z4757 u72 72)⟩,⟨⟨Z970,(R (R Z6735 u74 74) u89 89),Z970,Z970⟩,(R u42 Z2360 42),Z3639,(R Z4933 u112 112)⟩,⟨⟨(R u24 Z1197 24),Z7029,(R u24 Z1197 24),(R u24 Z1197 24)⟩,(R Z2668 u36 36),Z3882,(R Z5204 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5211,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1202 24),Z7034,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u100 Z2693 100),Z3926⟩,⟨⟨(R u102 Z293 102),(R (R Z5503 u112 112) u120 120),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7343 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z3096 u28 28),(R Z4304 u120 120)⟩,⟨⟨Z693,(R Z6140 u74 74),Z693,Z693⟩,⟨(R u42 Z2141 42),(R (R Z7731 u94 94) u122 122),(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u127 Z3297 127),(R Z4767 u72 72)⟩,⟨⟨(R u92 (R u82 Z998 82) 92),(R Z6743 u74 74),(R u92 (R u82 Z998 82) 92),(R u92 (R u82 Z998 82) 92)⟩,(R u102 Z2383 102),Z3651,(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5267,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 Z1428 92),(R (R (R Z7096 u74 74) u89 89) u94 94),(R u92 Z1428 92),(R u92 Z1428 92)⟩,(R Z2779 u38 38),(R Z4032 u72 72)⟩,⟨⟨(R u65 Z447 65),(R (R Z5729 u103 103) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z7397 u122 122),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R u127 Z3154 127),Z4448⟩,⟨⟨(R u79 Z744 79),Z6310,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u42 Z2157 42),Z7761,(R u42 Z2157 42),(R u42 Z2157 42)⟩,Z3380,(R Z4793 u72 72)⟩,⟨⟨(R Z1070 u81 81),Z6844,(R Z1070 u81 81),(R Z1070 u81 81)⟩,(R u49 Z2515 49),Z3760,(R Z5052 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5341,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1470,(R (R (R Z7127 u74 74) u94 94) u122 122),Z1470,Z1470⟩,(R Z2880 u40 40),Z4120⟩,⟨⟨(R u79 Z557 79),(R Z5871 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z7486,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R (R Z3225 u94 94) u122 122),(R Z4648 u103 103)⟩,⟨⟨(R u15 Z765 15),Z6561,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2249,(R Z7807 u122 122),Z2249,Z2249⟩,Z3500,(R Z4838 u72 72)⟩,⟨⟨(R u82 Z1109 82),(R Z6898 u74 74),(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u49 Z2544 49),Z3811,(R Z5099 u120 120)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z5404 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7151 u74 74) u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z3036 63),Z4204⟩,⟨⟨(R u15 Z631 15),(R Z6026 u122 122),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1990,(R Z7689 u94 94),Z1990,Z1990⟩,(R u127 Z3256 127),(R Z4736 u72 72)⟩,⟨⟨Z922,Z6696,Z922,Z922⟩,⟨Z2339,(R Z7850 u122 122),Z2339,Z2339⟩,Z3589,(R (R Z4899 u72 72) u112 112)⟩,⟨⟨(R u24 Z1186 24),(R (R Z6991 u94 94) u122 122),(R u24 Z1186 24),(R u24 Z1186 24)⟩,(R u113 Z2623 113),Z3866,(R Z5189 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5221,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1341,(R Z7058 u74 74),Z1341,Z1341⟩,(R u49 Z2707 49),(R Z3980 u72 72)⟩,⟨⟨(R u15 Z309 15),Z5587,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7352 u94 94) u122 122),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u92 Z3117 92),Z4312⟩,⟨⟨(R Z719 u74 74),(R Z6158 u74 74),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u42 Z2145 42),Z7743,(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3319,(R Z4772 u72 72)⟩,⟨⟨(R u92 Z1005 92),(R Z6778 u122 122),(R u92 Z1005 92),(R u92 Z1005 92)⟩,(R u63 (R u15 Z2417 15) 63),Z3710,(R Z4963 u120 120)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5301,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u92 (R u90 Z1434 90) 92),(R (R Z7102 u74 74) u89 89),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,(R Z2801 u120 120),(R Z4048 u72 72)⟩,⟨⟨(R u42 Z472 42),(R (R Z5747 u112 112) u120 120),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u100 Z1860 100),(R Z7440 u94 94),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u127 Z3165 127),Z4468⟩,⟨⟨(R u79 Z748 79),(R Z6410 u89 89),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2210,(R Z7765 u122 122),Z2210,Z2210⟩,Z3420,(R Z4798 u72 72)⟩,⟨⟨(R Z1075 u81 81),Z6874,(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u113 Z2526 113),Z3764,Z5061⟩⟩,⟨⟨⟨Z152,Z5350,Z152,Z152⟩,⟨(R (R Z1496 u89 89) u94 94),(R Z7132 u74 74),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R u113 Z2952 113),Z4144⟩,⟨⟨Z580,Z5966,Z580,Z580⟩,⟨(R u102 Z1955 102),(R Z7592 u89 89),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R (R Z3229 u94 94) u122 122),Z4692⟩,⟨⟨(R u79 Z787 79),(R Z6568 u122 122),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u42 Z2258 42),(R Z7816 u122 122),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3524,(R Z4853 u72 72)⟩,⟨⟨(R u24 Z1130 24),Z6922,(R u24 Z1130 24),(R u24 Z1130 24)⟩,(R u113 Z2568 113),Z3817,(R Z5135 u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5413 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7162 u74 74) u122 122),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3050 127),Z4232⟩,⟨⟨(R u79 Z647 79),Z6062,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2083,(R Z7695 u94 94),Z2083,Z2083⟩,(R u127 Z3261 127),(R (R Z4748 u72 72) u120 120)⟩,⟨⟨Z948,(R Z6708 u122 122),Z948,Z948⟩,Z2347,Z3618,(R Z4903 u72 72)⟩,⟨⟨(R u24 Z1190 24),Z6996,(R u24 Z1190 24),(R u24 Z1190 24)⟩,(R u113 Z2636 113),Z3874,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5247,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1393 u89 89),(R Z7066 u74 74),(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u113 Z2733 113),(R Z3992 u72 72)⟩,⟨⟨(R u79 Z340 79),(R Z5659 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1789 u36 36),(R Z7361 u122 122),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u63 Z3128 63),Z4348⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z6168 u74 74) u122 122),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u42 Z2149 42),(R Z7747 u122 122),(R u42 Z2149 42),(R u42 Z2149 42)⟩,Z3325,(R (R Z4781 u72 72) u120 120)⟩,⟨⟨Z1045,(R Z6829 u94 94),Z1045,Z1045⟩,(R u127 (R u79 Z2446 79) 127),Z3721,Z5006⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5309 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1438 92),(R (R (R Z7106 u74 74) u89 89) u122 122),(R u92 Z1438 92),(R u92 Z1438 92)⟩,(R u63 Z2824 63),Z4064⟩,⟨⟨(R u15 Z519 15),Z5752,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u100 Z1868 100),Z7448,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z3194,(R Z4500 u112 112)⟩,⟨⟨(R u79 Z752 79),(R Z6494 u94 94),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2238,(R Z7775 u122 122),Z2238,Z2238⟩,Z3451,(R (R Z4809 u72 72) u112 112)⟩,⟨⟨(R u24 Z1080 24),(R Z6882 u122 122),(R u24 Z1080 24),(R u24 Z1080 24)⟩,(R u113 Z2531 113),Z3771,(R Z5070 u120 120)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5367,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1504,(R (R Z7136 u74 74) u122 122),Z1504,Z1504⟩,(R u42 Z2977 42),(R Z4176 u112 112)⟩,⟨⟨(R Z591 u28 28),Z5990,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z7604 u89 89) u122 122),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u127 Z3248 127),(R (R Z4712 u112 112) u120 120)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6594,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z2288 100),Z7837,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3553,(R Z4858 u72 72)⟩,⟨⟨Z1174,(R Z6935 u94 94),Z1174,Z1174⟩,Z2594,Z3830,(R Z5145 u120 120)⟩⟩,⟨⟨⟨Z244,(R Z5451 u120 120),Z244,Z244⟩,⟨(R u24 Z1620 24),(R (R Z7166 u74 74) u122 122),(R u24 Z1620 24),(R u24 Z1620 24)⟩,(R u127 Z3062 127),Z4248⟩,⟨⟨(R u79 Z658 79),Z6088,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z2130 u106 106),(R Z7723 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3266 63),(R Z4752 u72 72)⟩,⟨⟨(R Z966 u81 81),Z6727,(R Z966 u81 81),(R Z966 u81 81)⟩,(R u42 Z2354 42),Z3633,Z4922⟩,⟨⟨(R u24 Z1194 24),(R Z7000 u122 122),(R u24 Z1194 24),(R u24 Z1194 24)⟩,Z2656,Z3879,(R Z5200 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5257,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z7077 u74 74),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,(R Z2774 u38 38),(R Z4007 u72 72)⟩,⟨⟨Z364,(R Z5704 u112 112),Z364,Z364⟩,⟨(R u100 Z1848 100),Z7389,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z3149,Z4364⟩,⟨⟨(R u15 Z736 15),Z6254,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u42 Z2153 42),Z7757,(R u42 Z2153 42),(R u42 Z2153 42)⟩,Z3357,(R Z4786 u72 72)⟩,⟨⟨Z1052,(R (R Z6838 u94 94) u122 122),Z1052,Z1052⟩,(R Z2478 u40 40),Z3739,(R Z5043 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5315,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1452,(R (R Z7123 u74 74) u94 94),Z1452,Z1452⟩,Z2860,Z4100⟩,⟨⟨(R u79 Z550 79),(R Z5860 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1892 u38 38),(R Z7478 u122 122),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3198,(R Z4628 u103 103)⟩,⟨⟨(R u15 Z760 15),Z6555,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z2243 42),Z7789,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3463,(R Z4827 u72 72)⟩,⟨⟨(R u24 Z1091 24),(R Z6891 u74 74),(R u24 Z1091 24),(R u24 Z1091 24)⟩,(R u113 Z2537 113),Z3794,Z5077⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5371,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1515,(R Z7147 u74 74),Z1515,Z1515⟩,(R u63 Z3019 63),Z4189⟩,⟨⟨(R Z613 u74 74),Z6014,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z7629 u89 89) u122 122),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u127 Z3252 127),(R Z4728 u120 120)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z6674,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2317,(R Z7845 u122 122),Z2317,Z2317⟩,Z3572,(R (R Z4891 u72 72) u120 120)⟩,⟨⟨(R Z1180 u88 88),(R Z6982 u94 94),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2598 49),Z3858,(R Z5183 u112 112)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5462,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7170 u74 74),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3085,Z4272⟩,⟨⟨Z688,(R Z6112 u74 74),Z688,Z688⟩,⟨Z2135,(R Z7727 u94 94),Z2135,Z2135⟩,(R u63 Z3272 63),(R Z4762 u72 72)⟩,⟨⟨(R u24 Z976 24),(R (R Z6737 u74 74) u94 94),(R u24 Z976 24),(R u24 Z976 24)⟩,(R u42 Z2361 42),Z3641,(R Z4934 u120 120)⟩,⟨⟨(R u24 Z1198 24),(R Z7030 u122 122),(R u24 Z1198 24),(R u24 Z1198 24)⟩,(R Z2670 u36 36),Z3883,(R Z5205 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5218 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1204 24),(R Z7035 u122 122),(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R Z2695 u120 120),Z3954⟩,⟨⟨(R Z294 u72 72),(R Z5504 u112 112),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7348 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z3097 u28 28),Z4308⟩,⟨⟨Z694,(R Z6150 u74 74),Z694,Z694⟩,⟨(R u42 Z2142 42),(R (R Z7732 u94 94) u122 122),(R u42 Z2142 42),(R u42 Z2142 42)⟩,(R (R Z3316 u112 112) u120 120),(R Z4768 u72 72)⟩,⟨⟨(R u82 Z999 82),(R Z6744 u74 74),(R u82 Z999 82),(R u82 Z999 82)⟩,(R u102 Z2394 102),Z3661,Z4950⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5289 u103 103) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z7097 u74 74) u89 89),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,(R u102 Z2789 102),(R (R Z4036 u72 72) u112 112)⟩,⟨⟨(R u65 Z450 65),(R Z5739 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z7413 u89 89),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,(R u127 Z3162 127),Z4452⟩,⟨⟨(R u79 Z745 79),Z6314,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u42 Z2159 42),(R Z7762 u122 122),(R u42 Z2159 42),(R u42 Z2159 42)⟩,Z3412,(R (R Z4795 u72 72) u112 112)⟩,⟨⟨(R Z1071 u81 81),Z6846,(R Z1071 u81 81),(R Z1071 u81 81)⟩,(R u49 Z2518 49),Z3761,(R Z5054 u120 120)⟩⟩,⟨⟨⟨Z139,(R Z5344 u103 103),Z139,Z139⟩,⟨Z1471,(R Z7128 u74 74),Z1471,Z1471⟩,Z2912,Z4124⟩,⟨⟨Z565,(R Z5872 u120 120),Z565,Z565⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z7488 u122 122),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R (R Z3226 u94 94) u122 122),Z4676⟩,⟨⟨(R u15 Z767 15),Z6562,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2252,(R Z7811 u122 122),Z2252,Z2252⟩,Z3505,(R (R Z4845 u72 72) u112 112)⟩,⟨⟨(R u82 Z1121 82),(R Z6899 u74 74),(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R u49 Z2546 49),Z3813,Z5101⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5405 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7158 u74 74),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z3037 63),Z4208⟩,⟨⟨(R u15 Z634 15),(R Z6030 u74 74),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1998 u40 40),(R Z7692 u94 94),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u127 Z3257 127),(R Z4740 u72 72)⟩,⟨⟨Z934,(R Z6700 u122 122),Z934,Z934⟩,⟨Z2342,(R Z7851 u122 122),Z2342,Z2342⟩,Z3595,(R (R Z4900 u72 72) u112 112)⟩,⟨⟨(R u24 Z1187 24),Z6992,(R u24 Z1187 24),(R u24 Z1187 24)⟩,(R u113 Z2624 113),Z3868,(R Z5190 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5241,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1364 u28 28),(R Z7062 u74 74),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u49 Z2717 49),(R Z3984 u72 72)⟩,⟨⟨(R u15 Z315 15),Z5603,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1765,Z7356,Z1765,Z1765⟩,(R Z3118 u122 122),Z4320⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z6160 u74 74),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u42 Z2146 42),Z7744,(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3320,(R Z4773 u72 72)⟩,⟨⟨(R u92 (R u82 Z1010 82) 92),(R Z6782 u94 94),(R u92 (R u82 Z1010 82) 92),(R u92 (R u82 Z1010 82) 92)⟩,(R u63 (R u15 Z2420 15) 63),Z3716,Z4964⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5302,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R (R Z7103 u74 74) u89 89),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,Z2806,Z4052⟩,⟨⟨(R Z480 u26 26),(R Z5749 u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z7442 u94 94),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,(R u127 Z3166 127),(R Z4484 u103 103)⟩,⟨⟨(R u79 Z749 79),(R Z6430 u89 89),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2212,Z7766,Z2212,Z2212⟩,Z3432,(R Z4800 u72 72)⟩,⟨⟨Z1076,Z6876,Z1076,Z1076⟩,(R u113 Z2527 113),Z3765,Z5062⟩⟩,⟨⟨⟨Z158,Z5352,Z158,Z158⟩,⟨(R Z1497 u94 94),(R Z7133 u74 74),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u113 Z2955 113),(R Z4160 u103 103)⟩,⟨⟨(R Z588 u28 28),Z5970,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u102 Z1957 102),(R Z7593 u89 89),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u63 Z3233 63),(R Z4696 u112 112)⟩,⟨⟨(R u79 Z790 79),Z6570,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2261,(R Z7817 u122 122),Z2261,Z2261⟩,Z3525,(R (R Z4855 u72 72) u112 112)⟩,⟨⟨Z1155,Z6927,Z1155,Z1155⟩,(R u113 (R u82 Z2571 82) 113),Z3823,Z5136⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5415 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7163 u74 74),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3056 127),Z4236⟩,⟨⟨(R u79 Z648 79),Z6064,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u42 Z2084 42),(R (R Z7696 u94 94) u122 122),(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u127 Z3263 127),(R Z4749 u72 72)⟩,⟨⟨Z960,(R Z6713 u74 74),Z960,Z960⟩,Z2348,Z3619,Z4904⟩,⟨⟨(R u24 Z1191 24),Z6997,(R u24 Z1191 24),(R u24 Z1191 24)⟩,Z2645,Z3875,Z5195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5254 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R (R Z7067 u74 74) u122 122),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,(R u113 Z2744 113),(R Z4000 u72 72)⟩,⟨⟨(R u79 Z343 79),(R Z5660 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u100 Z1799 100),Z7365,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u63 Z3136 63),Z4352⟩,⟨⟨(R u15 Z727 15),Z6234,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u42 Z2150 42),Z7754,(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z3327,(R Z4782 u72 72)⟩,⟨⟨Z1046,(R Z6834 u94 94),Z1046,Z1046⟩,(R Z2475 u40 40),Z3722,(R Z5008 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5310 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1439 92),(R (R Z7118 u74 74) u94 94),(R u92 Z1439 92),(R u92 Z1439 92)⟩,(R u63 Z2826 63),Z4072⟩,⟨⟨(R u15 Z530 15),(R (R Z5824 u103 103) u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1871,Z7449,Z1871,Z1871⟩,Z3195,(R Z4504 u120 120)⟩,⟨⟨(R u79 Z755 79),(R Z6514 u94 94),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2240,Z7783,Z2240,Z2240⟩,Z3452,(R (R Z4810 u72 72) u120 120)⟩,⟨⟨Z1085,(R Z6883 u122 122),Z1085,Z1085⟩,(R u113 Z2532 113),Z3773,Z5071⟩⟩,⟨⟨⟨(R u100 Z176 100),Z5368,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1508,(R Z7137 u74 74),Z1508,Z1508⟩,(R u42 Z2979 42),(R Z4180 u120 120)⟩,⟨⟨(R u92 Z599 92),Z5994,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z7611 u89 89) u122 122),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u127 Z3249 127),(R Z4716 u112 112)⟩,⟨⟨(R u90 (R u82 Z901 82) 90),(R Z6598 u122 122),(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z7839 u122 122),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3557,(R (R (R Z4879 u72 72) u103 103) u112 112)⟩,⟨⟨(R Z1176 u88 88),Z6944,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u49 Z2595 49),Z3842,Z5146⟩⟩,⟨⟨⟨Z247,Z5453,Z247,Z247⟩,⟨(R Z1629 u28 28),(R Z7167 u74 74),(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R u127 Z3063 127),Z4252⟩,⟨⟨(R u79 Z659 79),Z6090,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2131 u106 106),(R Z7724 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3267 63),(R Z4755 u72 72)⟩,⟨⟨(R Z967 u81 81),Z6729,(R Z967 u81 81),(R Z967 u81 81)⟩,(R u42 Z2355 42),Z3635,Z4926⟩,⟨⟨(R u24 Z1195 24),Z7027,(R u24 Z1195 24),(R u24 Z1195 24)⟩,Z2658,Z3880,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5262,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 Z1425 92),(R Z7078 u74 74),(R u92 Z1425 92),(R u92 Z1425 92)⟩,(R Z2776 u38 38),(R Z4008 u72 72)⟩,⟨⟨(R u24 Z365 24),(R Z5705 u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z7390,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R u127 Z3151 127),Z4368⟩,⟨⟨(R u15 Z741 15),Z6282,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u42 Z2154 42),(R Z7758 u122 122),(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3359,(R Z4787 u72 72)⟩,⟨⟨Z1053,Z6840,Z1053,Z1053⟩,(R Z2479 u40 40),Z3756,(R Z5044 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5316,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1453,(R (R Z7124 u74 74) u94 94),Z1453,Z1453⟩,(R u24 Z2863 24),Z4104⟩,⟨⟨(R u79 Z551 79),(R Z5865 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1896 u38 38),(R Z7482 u122 122),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3200,(R Z4632 u103 103)⟩,⟨⟨(R u15 Z762 15),Z6556,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u42 Z2245 42),(R Z7793 u122 122),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3465,(R Z4832 u72 72)⟩,⟨⟨(R u24 Z1092 24),(R Z6895 u74 74),(R u24 Z1092 24),(R u24 Z1092 24)⟩,(R u113 (R Z2540 u81 81) 113),Z3797,(R Z5085 u120 120)⟩⟩,⟨⟨⟨Z194,Z5372,Z194,Z194⟩,⟨Z1516,(R Z7148 u74 74),Z1516,Z1516⟩,(R u63 Z3023 63),Z4191⟩,⟨⟨Z618,Z6016,Z618,Z618⟩,⟨(R u102 Z1968 102),(R (R Z7631 u89 89) u122 122),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u127 Z3253 127),(R Z4733 u72 72)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z6680,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2318,(R Z7847 u122 122),Z2318,Z2318⟩,Z3575,(R Z4892 u72 72)⟩,⟨⟨(R u24 Z1183 24),(R Z6987 u94 94),(R u24 Z1183 24),(R u24 Z1183 24)⟩,(R u49 Z2610 49),Z3860,Z5186⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z5495 u112 112),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7171 u74 74) u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3092,(R Z4284 u103 103)⟩,⟨⟨Z689,(R (R Z6128 u74 74) u94 94),Z689,Z689⟩,⟨(R u42 Z2138 42),(R Z7728 u94 94),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u63 Z3274 63),(R (R Z4764 u72 72) u112 112)⟩,⟨⟨(R u24 Z977 24),(R Z6738 u74 74),(R u24 Z977 24),(R u24 Z977 24)⟩,Z2364,Z3642,Z4935⟩,⟨⟨(R u24 Z1199 24),Z7031,(R u24 Z1199 24),(R u24 Z1199 24)⟩,(R Z2671 u36 36),Z3885,Z5206⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16706 ok16706)
