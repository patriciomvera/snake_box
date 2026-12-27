import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s24518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981891933230809140) (lf 57349) (lf 57349)) (node (lf 10773348927598900822020) (lf 983126) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8634058124478159274122) (lf 81367887380500) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13872528070710259515448)) (node (node (lf 11342520455) (lf 100065222246416) (lf 11342520455) (lf 11342520455)) (node (lf 24741897609229) (lf 107758515421232) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443482261) (lf 891802890870947876) (lf 16443482261) (lf 16443482261)) (lf 3326217)) (node (node (lf 114908697059469) (lf 102265050841116) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325524299813) (lf 9002677715489687502856) (lf 64325524299813) (lf 64325524299813)) (node (lf 7852564517) (lf 1044932977064558640) (lf 7852564517) (lf 7852564517)) (lf 3227973)) (node (node (lf 12550627467) (lf 11543707692) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 7231889365801174908940) (lf 516155) (lf 516155)) (node (lf 7584210991) (lf 1044942872669356092) (lf 7584210991) (lf 7584210991)) (lf 3375485))) (node (node (node (lf 1204363) (lf 13087211596) (lf 1204363) (lf 1204363)) (node (lf 10847144912192639614982) (lf 1044909887320743944) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405666967755) (lf 8117396136133673811988) (lf 131405666967755) (lf 131405666967755)) (lf 9298289549712696230074)) (node (node (lf 11476885643) (lf 1376280) (lf 11476885643) (lf 11476885643)) (node (lf 131403384938639) (lf 1098979471933562936) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675162) (lf 8117504231320823922724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424537)) (node (node (lf 14161191059) (lf 94569274900524) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296204436) (lf 7674647250169005228040) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15638257863) (lf 1098986069003108400) (lf 15638257863) (lf 15638257863)) (lf 3490127)) (node (node (lf 121506572230805) (lf 1080959576134516782) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 7231925394598193938444) (lf 1728707) (lf 1728707)) (node (lf 13577380161132323209264) (lf 8560199085085080240196) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 1080953530431176720))) (node (node (node (lf 4630814725) (lf 783705503086870544) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335497) (lf 1098955282677751820) (lf 101716168335497) (lf 101716168335497)) (node (lf 12396716465226540220432) (lf 9003056024455457079316) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1007711)) (node (node (lf 95118293082253) (lf 12482723864) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816619602099) (lf 936857580520210502) (lf 102816619602099) (lf 102816619602099)) (node (lf 1826911) (lf 990883183661121574) (lf 1826911) (lf 1826911)) (lf 3227941)) (node (node (lf 10537312403) (lf 12483625018) (lf 10537312403) (lf 10537312403)) (node (lf 1515577) (lf 9003001974662858768392) (lf 1515577) (lf 1515577)) (node (lf 15638257833) (lf 9002839868166017318962) (lf 15638257833) (lf 15638257833)) (lf 3391835)) (node (node (lf 778267) (lf 102266795671606) (lf 778267) (lf 778267)) (node (lf 14027382981) (lf 1098955282677465100) (lf 14027382981) (lf 14027382981)) (node (lf 16846332147) (lf 9003002014245277368400) (lf 16846332147) (lf 16846332147)) (lf 10469269532))) (node (node (node (lf 9597689991) (lf 1134999474738790416) (lf 9597689991) (lf 9597689991)) (node (lf 102816082665643) (lf 909817291058266148) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605361344659) (lf 936838887815643172) (lf 133605361344659) (lf 133605361344659)) (lf 8658034801)) (node (node (lf 13892706443) (lf 981877088213221404) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579237) (lf 1098993765584724050) (lf 31339638579237) (lf 31339638579237)) (node (lf 1876131) (lf 801734196187250730) (lf 1876131) (lf 1876131)) (lf 3162419)) (node (node (lf 84626873552489231146975240) (lf 9297942734051098345516) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 7453223273088327909388) (lf 138001260109995) (lf 138001260109995)) (node (lf 15772246187) (lf 8560280139982768406578) (lf 15772246187) (lf 15772246187)) (lf 3285391)) (node (node (lf 2214797329) (lf 138550948364346) (lf 2214797329) (lf 2214797329)) (node (lf 1908873) (lf 738671705970737172) (lf 1908873) (lf 1908873)) (lf 139104664576181) (lf 819749701120606252)))) (node (node (node (node (lf 548869) (lf 1135014320561684532) (lf 548869) (lf 548869)) (node (lf 125905692598437) (lf 138553095848026) (lf 125905692598437) (lf 125905692598437)) (node (lf 51132458688581) (lf 936830091722620948) (lf 51132458688581) (lf 51132458688581)) (lf 8389615675)) (node (node (lf 756683911430455428) (lf 8855274904083629555728) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538393350157) (lf 114355585286192) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794139) (lf 1044925280483246116) (lf 1794139) (lf 1794139)) (lf 3408145)) (node (node (lf 720655664502898824) (lf 85769960652828) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101716973740181) (lf 8117306057544056471560) (lf 101716973740181) (lf 101716973740181)) (node (lf 15638241445) (lf 108856349261872) (lf 15638241445) (lf 15638241445)) (lf 3162439)) (node (node (lf 1286173) (lf 98967723868206) (lf 1286173) (lf 1286173)) (node (lf 1507488) (lf 9002776796880513089548) (lf 1507488) (lf 1507488)) (node (lf 16175194343) (lf 990902974870536252) (lf 16175194343) (lf 16175194343)) (lf 3506557))) (node (node (node (lf 1597587) (lf 1597526) (lf 1597587) (lf 1597587)) (node (lf 100616656707719) (lf 765688908842614796) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125297862) (lf 936830091722719252) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 14020102025499227619388)) (node (node (lf 1155085) (lf 11543085080) (lf 1155085) (lf 1155085)) (node (lf 130853629116558) (lf 114355585286204) (lf 130853629116558) (lf 130853629116558)) (node (lf 68725718605901) (lf 8560280132286187012132) (lf 68725718605901) (lf 68725718605901)) (lf 3391773)) (node (node (lf 14161240211) (lf 1080958479844114476) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 936823494652952584) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577781959) (lf 936859778536783920) (lf 16577781959) (lf 16577781959)) (lf 3293521)) (node (node (lf 121506840682637) (lf 102266661453876) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940561512599404548) (lf 828739301277106188) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 17248952553) (lf 9002947964452679057476) (lf 17248952553) (lf 17248952553)) (lf 13086851096))) (node (node (node (lf 10000375941) (lf 9663873040) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160357) (lf 891794096455729172) (lf 128105521160357) (lf 128105521160357)) (node (lf 132505178595473) (lf 7674593222366639472676) (lf 132505178595473) (lf 132505178595473)) (lf 2105595)) (node (node (lf 774698310208405636) (lf 13825064984) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133603213615283) (lf 1098987168514957382) (lf 133603213615283) (lf 133603213615283)) (node (lf 1827035) (lf 7674737338654227218470) (lf 1827035) (lf 1827035)) (lf 3162407)) (node (node (lf 12147990677) (lf 138549740404812) (lf 12147990677) (lf 12147990677)) (node (lf 66524279119897) (lf 7231790286609372577804) (lf 66524279119897) (lf 66524279119897)) (node (lf 1080992019110461608) (lf 990889780730888242) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3277149)) (node (node (lf 1319067) (lf 12214517814) (lf 1319067) (lf 1319067)) (node (lf 1712327) (lf 8560172032700990390284) (lf 1712327) (lf 1712327)) (lf 16846315731) (lf 1080953531236483100))) (node (node (node (lf 11208351879) (lf 6641611572038928285712) (lf 11208351879) (lf 11208351879)) (node (lf 129205167038635) (lf 1044925280483532836) (lf 129205167038635) (lf 129205167038635)) (node (lf 2007251) (lf 6789203550022498926628) (lf 2007251) (lf 2007251)) (lf 3162371)) (node (node (lf 7600842263877932630150) (lf 783712102170083356) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 5460866824533992112136) (lf 33538661834773) (lf 33538661834773)) (node (lf 1990891) (lf 909820588183748650) (lf 1990891) (lf 1990891)) (lf 3408183)) (node (node (lf 1946378259) (lf 8043591158634331406380) (lf 1946378259) (lf 1946378259)) (node (lf 137451504222362) (lf 8560027917512914272268) (lf 137451504222362) (lf 137451504222362)) (node (lf 16980517093) (lf 891813885987225656) (lf 16980517093) (lf 16980517093)) (lf 3506545)) (node (node (lf 303139) (lf 704588) (lf 303139) (lf 303139)) (node (lf 58829174317131) (lf 7231862348601457147924) (lf 58829174317131) (lf 58829174317131)) (lf 16980549813) (lf 927848737165393964)))) (node (node (node (node (lf 1106053) (lf 107214598504502) (lf 1106053) (lf 1106053)) (node (lf 6641602578041397330052) (lf 630578720997998600) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535388872717) (lf 801722101559345172) (lf 44535388872717) (lf 44535388872717)) (lf 16980599019)) (node (node (lf 5033385995) (lf 1080943082923016208) (lf 5033385995) (lf 5033385995)) (node (lf 11611234445) (lf 134148203995184) (lf 11611234445) (lf 11611234445)) (node (lf 104576584825608357357961242) (lf 8117450188125295378468) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522833)) (node (node (lf 1204243) (lf 119857237147676) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 9002758780282980319240) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443547813) (lf 127550328635440) (lf 16443547813) (lf 16443547813)) (lf 3293511)) (node (node (lf 51131384569877) (lf 9297996778346138517550) (lf 51131384569877) (lf 51131384569877)) (node (lf 17181376672) (lf 891789696731316236) (lf 17181376672) (lf 17181376672)) (node (lf 16040943791) (lf 1098992666072973372) (lf 16040943791) (lf 16040943791)) (lf 3408255))) (node (node (node (lf 1409359877) (lf 16107724912) (lf 1409359877) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 76972189777932) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092016033906830) (lf 7674728321559367811092) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980599029)) (node (node (lf 42334217805837) (lf 95665565057048) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695672337) (lf 134148203995196) (lf 62125695672337) (lf 62125695672337)) (node (lf 1567320846287716428) (lf 91263492030502) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3522845)) (node (node (lf 15944596496403) (lf 11678318638) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107859607) (lf 7453367386077380771848) (lf 101717107859607) (lf 101717107859607)) (node (lf 1908841) (lf 945870276460675120) (lf 1908841) (lf 1908841)) (lf 3227987)) (node (node (lf 990879889489084564) (lf 113261777895476) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 9002839847275296391180) (lf 1630279) (lf 1630279)) (node (lf 1990771) (lf 9003056050843736145988) (lf 1990771) (lf 1990771)) (lf 92369916755996))) (node (node (node (lf 13221798021) (lf 85771570872336) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468516) (lf 990873288258060308) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12470512453668972421186) (lf 765702100633337892) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2056439)) (node (node (lf 3154255887) (lf 983064) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 1044946171204460618) (lf 133603213598867) (lf 133603213598867)) (node (lf 876647) (lf 9003001991155533185062) (lf 876647) (lf 876647)) (lf 3162411)) (node (node (lf 3691192343) (lf 16107503728) (lf 3691192343) (lf 3691192343)) (node (lf 12416622761) (lf 6125057699778824273932) (lf 12416622761) (lf 12416622761)) (node (lf 1958123) (lf 7674728338052042227762) (lf 1958123) (lf 1958123)) (lf 3162467)) (node (node (lf 1269911) (lf 138550679928886) (lf 1269911) (lf 1269911)) (node (lf 15637995657) (lf 8560199054298754662412) (lf 15637995657) (lf 15637995657)) (lf 2007157) (lf 107214867333178))) (node (node (node (lf 7305658333200028598407) (lf 783705508053106704) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 93464864096298) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1810629) (lf 7674647265562168016932) (lf 1810629) (lf 1810629)) (lf 3285391)) (node (node (lf 26939175837705) (lf 7600869292068403839004) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412501) (lf 630578718649188360) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990819) (lf 1098971775351881770) (lf 1990819) (lf 1990819)) (lf 3359035)) (node (node (lf 6107389979) (lf 102266124582956) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860085) (lf 7231871351402665394188) (lf 68723570860085) (lf 68723570860085)) (node (lf 138554573144292) (lf 7674728341350577111096) (lf 138554573144292) (lf 138554573144292)) (lf 3252619)) (node (node (lf 1351843) (lf 16912449612) (lf 1351843) (lf 1351843)) (node (lf 99740291233316286277107722) (lf 9002749779680795328532) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 8121147447) (lf 94568939716652)))) (node (node (node (node (lf 1597573) (lf 1080966176089964602) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 891787499385962504) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695823) (lf 8560090972305744085012) (lf 1695823) (lf 1695823)) (lf 16846315707)) (node (node (lf 11476770955) (lf 138548129792016) (lf 11476770955) (lf 11476770955)) (node (lf 26941189349415) (lf 882806688410271800) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510733373595) (lf 9002902910864219226148) (lf 121510733373595) (lf 121510733373595)) (lf 3293461)) (node (node (lf 5570453523) (lf 1080949680529866780) (lf 5570453523) (lf 5570453523)) (node (lf 134702322458773) (lf 936823494652854280) (lf 134702322458773) (lf 134702322458773)) (node (lf 7047274535) (lf 936856480001851440) (lf 7047274535) (lf 7047274535)) (lf 3440973)) (node (node (lf 85837127663781805736280076) (lf 119858445107246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 990868890009862156) (lf 680003) (lf 680003)) (node (lf 8855513644349823500462) (lf 7674737355146901635140) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 878287698908119056))) (node (node (node (lf 2483134469) (lf 131952335061104) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 936825694683004940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843434513) (lf 7674755343157132083220) (lf 62127843434513) (lf 62127843434513)) (lf 16980549853)) (node (node (lf 95117487743115) (lf 100060658843672) (lf 95117487743115) (lf 95117487743115)) (node (lf 32439284441139) (lf 945863680263340100) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832853149) (lf 801731997163995174) (lf 14832853149) (lf 14832853149)) (lf 3490079)) (node (node (lf 10182836929063844724740) (lf 837768498012176436) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107986675685277862) (lf 8560181037701221892104) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1621361843598311524) (lf 1098999263142838320) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3359063)) (node (node (lf 270363) (lf 12080578612) (lf 270363) (lf 270363)) (node (lf 12027736550504384708614) (lf 936825693676208140) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852679219) (lf 9002947967751213940810) (lf 7852679219) (lf 7852679219)) (lf 819744752848519196))) (node (node (node (lf 2617319431) (lf 92368641032208) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 90164181827620) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222074355730) (lf 90163980402724) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 1153058960071049438)) (node (node (lf 9731956871) (lf 783718704608559132) (lf 9731956871) (lf 9731956871)) (node (lf 8929061900174174208146) (lf 1044949469739343952) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1892581) (lf 909820588183650346) (lf 1892581) (lf 1892581)) (lf 3178801)) (node (node (lf 12282159239) (lf 783720898263105580) (lf 12282159239) (lf 12282159239)) (node (lf 67623924949019) (lf 6789140486433576091660) (lf 67623924949019) (lf 67623924949019)) (node (lf 16040943819) (lf 9002920932959310135346) (lf 16040943819) (lf 16040943819)) (lf 3178857)) (node (node (lf 999887088542466190) (lf 12482953274) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1613961) (lf 9002947933666353479692) (lf 1613961) (lf 1613961)) (lf 13724918087124272316468) (lf 1597608))) (node (node (node (lf 1188959098322862084) (lf 7600869285471334072336) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 945849386612178986) (lf 26941055131685) (lf 26941055131685)) (node (lf 1613973) (lf 828752495416639524) (lf 1613973) (lf 1613973)) (lf 3211529)) (node (node (lf 82208726765350394861289480) (lf 9297969746852769595420) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 31339638464533) (lf 6051198663690790535176) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852597349) (lf 97860561813552) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 12550643867) (lf 927836089292013612) (lf 12550643867) (lf 12550643867)) (node (lf 33538661785629) (lf 9002758782482003574796) (lf 33538661785629) (lf 33538661785629)) (node (lf 138554170441900) (lf 891820483057057852) (lf 138554170441900) (lf 138554170441900)) (lf 3506553)) (node (node (lf 1351717) (lf 13825409102) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212802) (lf 765693304540315668) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 135805928259766) (lf 837768497676632116))))) (node (node (node (node (node (lf 90117) (lf 12080930868) (lf 90117) (lf 90117)) (node (lf 88255274414894044026257412) (lf 16912449622) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535388921925) (lf 882786895388868628) (lf 44535388921925) (lf 44535388921925)) (lf 13872528070710259417144)) (node (node (lf 9731907717) (lf 8855256889685120040976) (lf 9731907717) (lf 9731907717)) (node (lf 33538124898317) (lf 108858027065392) (lf 33538124898317) (lf 33538124898317)) (node (lf 1098999269451923604) (lf 909817289648865316) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3195149)) (node (node (lf 88520417976457) (lf 837755300651417628) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325524299797) (lf 6567779555349635563528) (lf 64325524299797) (lf 64325524299797)) (node (lf 6778560549) (lf 1098976173398310960) (lf 6778560549) (lf 6778560549)) (lf 3260741)) (node (node (lf 14698111115) (lf 138550008840236) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 7674611223571009454092) (lf 516151) (lf 516151)) (node (lf 7449960527) (lf 1098986069003108412) (lf 7449960527) (lf 7449960527)) (lf 3391869))) (node (node (node (lf 1335435) (lf 13826023502) (lf 1335435) (lf 1335435)) (node (lf 100617059377319) (lf 1098953083654496264) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300559) (lf 9002839851673342902292) (lf 114912858300559) (lf 114912858300559)) (lf 2072701)) (node (node (lf 13624369291) (lf 131952670539800) (lf 13624369291) (lf 13624369291)) (node (lf 96218677297294) (lf 107758515421244) (lf 96218677297294) (lf 96218677297294)) (node (lf 9224371956933029609626) (lf 8560226089090658467876) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490073)) (node (node (lf 12013723795) (lf 927836092513239084) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 8117369107938839773192) (lf 1499191) (lf 1499191)) (node (lf 15638257831) (lf 936857579513495600) (lf 15638257831) (lf 15638257831)) (lf 3178833)) (node (node (lf 121506572230797) (lf 100067638165556) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 8117369110137863028748) (lf 1613893) (lf 1613893)) (node (lf 13577380161132323012656) (lf 7748569367438147846212) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 13087604760))) (node (node (node (lf 9463472261) (lf 810727101253746704) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160359) (lf 738671709124853780) (lf 128105521160359) (lf 128105521160359)) (node (lf 1513271052884099088) (lf 747687701318516772) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 974943)) (node (node (lf 95118293049477) (lf 622616) (lf 95118293049477) (lf 95118293049477)) (node (lf 100617462112403) (lf 945864779774967878) (lf 100617462112403) (lf 100617462112403)) (node (lf 778331) (lf 7453367402570055188518) (lf 778331) (lf 778331)) (lf 3260709)) (node (node (lf 12147925139) (lf 1135009371954053178) (lf 12147925139) (lf 12147925139)) (node (lf 31339772813337) (lf 6051198665889813790732) (lf 31339772813337) (lf 31339772813337)) (node (lf 16175145189) (lf 882803388063383602) (lf 16175145189) (lf 16175145189)) (lf 3440987)) (node (node (lf 778263) (lf 12214435894) (lf 778263) (lf 778263)) (node (lf 1630405) (lf 7453367388276404027404) (lf 1630405) (lf 1630405)) (lf 16443662515) (lf 10940022812))) (node (node (node (lf 10134560903) (lf 6641602564839673528336) (lf 10134560903) (lf 10134560903)) (node (lf 96218878664843) (lf 936838888822538276) (lf 96218878664843) (lf 96218878664843)) (node (lf 1089990970752647314) (lf 990882084149395492) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 17249050865)) (node (node (lf 11745222791) (lf 11275567132) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579221) (lf 1044956066809110620) (lf 31339638579221) (lf 31339638579221)) (node (lf 1925351) (lf 828755793951522858) (lf 1925351) (lf 1925351)) (lf 3227955)) (node (node (lf 10330428900450345598996) (lf 6862999537914772619308) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 102816283967642) (lf 7674584201973245181964) (lf 102816283967642) (lf 102816283967642)) (node (lf 16980517099) (lf 9003001997752602951730) (lf 16980517099) (lf 16980517099)) (lf 3375473)) (node (node (lf 10805813393) (lf 1135009369001230394) (lf 10805813393) (lf 10805813393)) (node (lf 1044949476048404616) (lf 6567779561946705330196) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 16443662517) (lf 878301994438541356)))) (node (node (node (node (lf 90119) (lf 107214598144054) (lf 90119) (lf 90119)) (node (lf 125906229469349) (lf 16107110512) (lf 125906229469349) (lf 125906229469349)) (node (lf 42336231399437) (lf 990873288056373268) (lf 42336231399437) (lf 42336231399437)) (lf 8255135803)) (node (node (lf 1138699) (lf 9664299024) (lf 1138699) (lf 1138699)) (node (lf 33538124849165) (lf 115455096930352) (lf 33538124849165) (lf 33538124849165)) (node (lf 51133398278219) (lf 1098968476816998436) (lf 51133398278219) (lf 51133398278219)) (lf 3440913)) (node (node (lf 936836693155233932) (lf 1134992876326453276) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 134702591025331) (lf 9002749773083725561864) (lf 134702591025331) (lf 134702591025331)) (node (lf 2007269) (lf 111055640952880) (lf 2007269) (lf 2007269)) (lf 3211591)) (node (node (lf 15944730714125) (lf 100067235512366) (lf 15944730714125) (lf 15944730714125)) (node (lf 2097336) (lf 801717702841729036) (lf 2097336) (lf 2097336)) (node (lf 16175194319) (lf 1098989367538040892) (lf 16175194319) (lf 16175194319)) (lf 3539325))) (node (node (node (lf 7158066364012550996100) (lf 14631329882) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 76972189679628) (lf 127005875314855) (lf 127005875314855)) (node (lf 8191291231262545068174) (lf 1044916484390223892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 114852675792889672658288700)) (node (node (lf 24740957921293) (lf 810743593928343576) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189365777) (lf 115455096930364) (lf 26941189365777) (lf 26941189365777)) (node (lf 51133398229021) (lf 9003001990056021557284) (lf 51133398229021) (lf 51133398229021)) (lf 3440925)) (node (node (lf 14161436819) (lf 810743601713020974) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 990866690986704904) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577781927) (lf 990902974870536240) (lf 16577781927) (lf 16577781927)) (lf 3342673)) (node (node (lf 121506572181645) (lf 8855274923874838855732) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459221259480481796) (lf 7231952416195958210572) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175145169) (lf 8117513256112264724548) (lf 16175145169) (lf 16175145169)) (lf 1597464))) (node (node (node (lf 11074117765) (lf 79172890460176) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 909808494965243924) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174948497) (lf 8117315080136474017828) (lf 16174948497) (lf 16174948497)) (lf 2105591)) (node (node (lf 774704907479523466) (lf 704536) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 133602810945683) (lf 936859779543466058) (lf 133602810945683) (lf 133602810945683)) (node (lf 1827023) (lf 8117459196424061763622) (lf 1827023) (lf 1827023)) (lf 3211559)) (node (node (lf 12147925125) (lf 13825802318) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 7674512144379207122956) (lf 12416639157) (lf 12416639157)) (node (lf 1925227) (lf 1044932977064640562) (lf 1925227) (lf 1925227)) (lf 3293533)) (node (node (lf 1319063) (lf 119858981978166) (lf 1319063) (lf 1319063)) (node (lf 14027382921) (lf 9002893890470824935436) (lf 14027382921) (lf 14027382921)) (lf 16846315699) (lf 1135014318951071772))) (node (node (node (lf 13355835527) (lf 6715398548333900709904) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649227) (lf 1098968476817285156) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728661) (lf 801730897652367396) (lf 1728661) (lf 1728661)) (lf 3187075)) (node (node (lf 1187857) (lf 95667980976156) (lf 1187857) (lf 1187857)) (node (lf 64325524299827) (lf 6051162634893771505672) (lf 64325524299827) (lf 64325524299827)) (node (lf 1925315) (lf 936842186350624810) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 3959660571) (lf 98967589650476) (lf 3959660571) (lf 3959660571)) (node (lf 1126002723126591642) (lf 9002749775282748817420) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16175112365) (lf 936849882932019256) (lf 16175112365) (lf 16175112365)) (lf 3539313)) (node (node (lf 319523) (lf 14630469708) (lf 319523) (lf 319523)) (node (lf 99740291233317385855918146) (lf 7305649324896429572116) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 1135041812513980596) (lf 11543085091)))) (node (node (node (node (lf 1138821) (lf 1135014320695902262) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855906) (lf 738665112055087112) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 51132727140365) (lf 7231925398996240449556) (lf 51132727140365) (lf 51132727140365)) (lf 16980599003)) (node (node (lf 5033517067) (lf 119856431841296) (lf 5033517067) (lf 5033517067)) (node (lf 11611185293) (lf 909824987639660594) (lf 11611185293) (lf 11611185293)) (node (lf 104576584825608357357895706) (lf 8560172045895129923620) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3178773)) (node (node (lf 1812111379) (lf 131951865233436) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 765686707470549000) (lf 101716973625493) (lf 101716973625493)) (node (lf 15369543845) (lf 134148203708464) (lf 15369543845) (lf 15369543845)) (lf 3342663)) (node (node (lf 51131384569869) (lf 11677564974) (lf 51131384569869) (lf 51131384569869)) (node (lf 565315) (lf 909804095509233676) (lf 565315) (lf 565315)) (node (lf 16040911055) (lf 1044956066809086012) (lf 16040911055) (lf 16040911055)) (lf 3441023))) (node (node (node (lf 2483101701) (lf 1597560) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 882782499154460684) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1712209) (lf 8117450179329202356244) (lf 1712209) (lf 1712209)) (lf 16980599005)) (node (node (lf 80999653353768227677749252) (lf 98961147199512) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1369155862660497452) (lf 891820484734795844) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1567303803656044572) (lf 882796790993518630) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3359007)) (node (node (lf 29139004497941) (lf 1080959579355742254) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 7674728314962298044424) (lf 135802102669479) (lf 135802102669479)) (node (lf 66528037642343) (lf 990906273405468720) (lf 66528037642343) (lf 66528037642343)) (lf 3277139)) (node (node (lf 990879889489084556) (lf 12080300084) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736550504854511682) (lf 882782497342455820) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986913395) (lf 8117504250012521594950) (lf 7986913395) (lf 7986913395)) (lf 107213659275292))) (node (node (node (lf 7231862348606289805445) (lf 774711504548495376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044928033423917192) (lf 1044916484390510612) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12470404365078690807826) (lf 7674611236765148987428) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2056431)) (node (node (lf 5301739535) (lf 16912449560) (lf 5301739535) (lf 5301739535)) (node (lf 6863008549520194945170) (lf 1098989367538212938) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 942183) (lf 801734195516145706) (lf 942183) (lf 942183)) (lf 3244331)) (node (node (lf 5838675991) (lf 1376376) (lf 5838675991) (lf 5838675991)) (node (lf 101717040857256) (lf 6272631652368769122316) (lf 101717040857256) (lf 101717040857256)) (node (lf 2056427) (lf 8117450195821876772914) (lf 2056427) (lf 2056427)) (lf 3228003)) (node (node (lf 1269903) (lf 1080963974181027894) (lf 1269903) (lf 1269903)) (node (lf 1712325) (lf 9002920912068589207564) (lf 1712325) (lf 1712325)) (lf 68727597867061) (lf 13087604812))) (node (node (node (lf 1122313) (lf 6715425569931664982032) (lf 1122313) (lf 1122313)) (node (lf 8633913990596238000266) (lf 882798991828877354) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 2007261) (lf 8117369123332002562084) (lf 2007261) (lf 2007261)) (lf 3293443)) (node (node (lf 44531361882121) (lf 8043591149838238384156) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538930286629) (lf 7453115184498247565320) (lf 33538930286629) (lf 33538930286629)) (node (lf 1597603) (lf 7674728333653995716650) (lf 1597603) (lf 1597603)) (lf 3391803)) (node (node (lf 85232590957988797898440714) (lf 11543347244) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33539064438813) (lf 7453232280287582666764) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135039063198040236) (lf 7674755362948341383224) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3375481)) (node (node (lf 1368227) (lf 13825130574) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 6567788569145960087572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7986667575) (lf 11678277678)))) (node (node (node (node (lf 1138823) (lf 1135014320964337722) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 936823495659749384) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 9002812830075578630164) (lf 44535523139655) (lf 44535523139655)) (lf 16846250203)) (node (node (lf 13624254603) (lf 1080943083460100112) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 891813887665029176) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 138003407855819) (lf 7674755351953225105444) (lf 138003407855819) (lf 138003407855819)) (lf 3326229)) (node (node (lf 10134659219) (lf 1134992876326813724) (lf 10134659219) (lf 10134659219)) (node (lf 828761849185206420) (lf 990866690986606600) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6912794663) (lf 945863679390810160) (lf 6912794663) (lf 6912794663)) (lf 3359055)) (node (node (lf 85837127663780156267462668) (lf 131953073193006) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 1044912086343614476) (lf 1614019) (lf 1614019)) (node (lf 1974385) (lf 8117459212916736180292) (lf 1974385) (lf 1974385)) (lf 837759150552727568))) (node (node (node (lf 4630618117) (lf 1135039060579942512) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335525) (lf 945832893937762316) (lf 101716168335525) (lf 101716168335525)) (node (lf 62127843418129) (lf 7748569341049868779540) (lf 62127843418129) (lf 62127843418129)) (lf 1153060609606975708)) (node (node (lf 95118293049483) (lf 12214255640) (lf 95118293049483) (lf 95118293049483)) (node (lf 63225610018867) (lf 990899676537126980) (lf 63225610018867) (lf 63225610018867)) (node (lf 139103053766813) (lf 8117369124431514189862) (lf 139103053766813) (lf 139103053766813)) (lf 3522847)) (node (node (lf 10182836931262867980292) (lf 12080971828) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107986675685277846) (lf 8117477194329896861704) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1621361844068098150) (lf 1099005860212703280) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3424599)) (node (node (lf 778273) (lf 138550545711156) (lf 778273) (lf 778273)) (node (lf 15503843527) (lf 945832893065166860) (lf 15503843527) (lf 15503843527)) (node (lf 8255332403) (lf 8560280153176907939914) (lf 8255332403) (lf 8255332403)) (lf 878301993364799516))) (node (node (node (lf 4764803079) (lf 11275468816) (lf 4764803079) (lf 4764803079)) (node (lf 32438747504683) (lf 90166329311268) (lf 32438747504683) (lf 32438747504683)) (node (lf 16309248211) (lf 882795691481890852) (lf 16309248211) (lf 16309248211)) (lf 2105473)) (node (node (lf 11745239183) (lf 837761900137103388) (lf 11745239183) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 1098992666073096272) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925349) (lf 936842186350526506) (lf 1925349) (lf 1925349)) (lf 3211569)) (node (node (lf 100065692762246) (lf 7600842279266732589100) (lf 100065692762246) (lf 100065692762246)) (node (lf 94905178124558541550665754) (lf 738667308729532428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040943787) (lf 7748569357542543196210) (lf 16040943787) (lf 16040943787)) (lf 3211625)) (node (node (lf 1318945) (lf 119859250413626) (lf 1318945) (lf 1318945)) (node (lf 15637979273) (lf 8560280119092047478796) (lf 15637979273) (lf 15637979273)) (lf 13724936101522781798452) (lf 13087604856))) (node (node (node (lf 1188963496369373188) (lf 8043591143241168617488) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 33538393350187) (lf 990885382885965866) (lf 33538393350187) (lf 33538393350187)) (node (lf 2007189) (lf 7674674287159932289060) (lf 2007189) (lf 2007189)) (lf 3227913)) (node (node (lf 82209907356971112272592904) (lf 819740899189112860) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64325255864357) (lf 6567707497755597504520) (lf 64325255864357) (lf 64325255864357)) (node (lf 7047258181) (lf 882803388063301680) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 14698127515) (lf 11543429164) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810925) (lf 765688905688498188) (lf 68723570810925) (lf 68723570810925)) (node (lf 138554573095084) (lf 909834881834975292) (lf 138554573095084) (lf 138554573095084)) (lf 3187075)) (node (node (lf 10773132750418740527108) (lf 138552290541646) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 981897982089117834) (lf 7231889370199221420052) (lf 981897982089117834) (lf 981897982089117834)) (lf 66528440393833) (lf 878304193998700596))))) (node (node (node (node (node (lf 155653) (lf 13087703092) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 131956025983066) (lf 99517413531813) (lf 99517413531813)) (node (lf 51132727140427) (lf 891794094777827348) (lf 51132727140427) (lf 51132727140427)) (lf 2056315)) (node (node (lf 11342520453) (lf 819734305072136208) (lf 11342520453) (lf 11342520453)) (node (lf 33538393350181) (lf 111057050353712) (lf 33538393350181) (lf 33538393350181)) (node (lf 12618104422856248672278) (lf 936838887815741476) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326221)) (node (node (lf 114908697043081) (lf 85767678951452) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987297813) (lf 738665109706276872) (lf 64324987297813) (lf 64324987297813)) (node (lf 1908965) (lf 936849882931986480) (lf 1908965) (lf 1908965)) (lf 3293509)) (node (node (lf 14698373275) (lf 6715425586424339398702) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 8117333081340843999244) (lf 516143) (lf 516143)) (node (lf 7449731119) (lf 1098987168514752572) (lf 7449731119) (lf 7449731119)) (lf 3416479))) (node (node (node (lf 1597579) (lf 1135020368882270286) (lf 1597579) (lf 1597579)) (node (lf 96218610196615) (lf 666609717040283660) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532717255) (lf 882786895388966932) (lf 131405532717255) (lf 131405532717255)) (lf 68727329235005)) (node (node (lf 13624500363) (lf 94563100622872) (lf 13624500363) (lf 13624500363)) (node (lf 130853629149350) (lf 108858027065404) (lf 130853629149350) (lf 130853629149350)) (node (lf 9224371956382669815962) (lf 9002947946860493013028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244315)) (node (node (lf 14161207443) (lf 981879288041783340) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 9002812823478508863496) (lf 31339772796967) (lf 31339772796967)) (node (lf 16040911047) (lf 990900775847247920) (lf 16040911047) (lf 16040911047)) (lf 3211601)) (node (node (lf 88521223348365) (lf 8855256909476329340980) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459221259950268482) (lf 8560090967907697573900) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16175194345) (lf 8117504248913009967172) (lf 16175194345) (lf 16175194345)) (lf 107214597963800))) (node (node (node (lf 10000343173) (lf 819734300642705424) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 81370236190740) (lf 128104447402121) (lf 128104447402121)) (node (lf 16174948559) (lf 747687702123823140) (lf 16174948559) (lf 16174948559)) (lf 909407)) (node (node (lf 6346382602072256233604) (lf 8053686296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 133602945179827) (lf 990900776048754758) (lf 133602945179827) (lf 133602945179827)) (node (lf 778327) (lf 7674728331454972461094) (lf 778327) (lf 778327)) (lf 3309861)) (node (node (lf 99516339626117) (lf 1376332) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136309) (lf 666609713886167052) (lf 66524279136309) (lf 66524279136309)) (node (lf 15638241449) (lf 909824986230259762) (lf 15638241449) (lf 15638241449)) (lf 3490139)) (node (node (lf 778255) (lf 100063611813942) (lf 778255) (lf 778255)) (node (lf 15637995717) (lf 7674728317161321299980) (lf 15637995717) (lf 15637995717)) (lf 16577880275) (lf 10469531676))) (node (node (node (lf 11208302727) (lf 6862963493724590800912) (lf 11208302727) (lf 11208302727)) (node (lf 129204361732267) (lf 945846088077295652) (lf 129204361732267) (lf 129204361732267)) (node (lf 1810643) (lf 1044925280483147812) (lf 1810643) (lf 1810643)) (lf 2105597)) (node (node (lf 13892706439) (lf 1134999475544096796) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864371) (lf 1098999263142862940) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990887) (lf 882798990016872490) (lf 1990887) (lf 1990887)) (lf 3326259)) (node (node (lf 10330428900450345598984) (lf 810742496027377708) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 137451504287914) (lf 7748371178268217606156) (lf 137451504287914) (lf 137451504287914)) (node (lf 16175161517) (lf 9003056040948131495986) (lf 16175161517) (lf 16175161517)) (lf 3441009)) (node (node (lf 1319069) (lf 13825065036) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 6789140490831622602772) (lf 1663051) (lf 1663051)) (lf 16980549861) (lf 837764099630121004)))) (node (node (node (node (lf 155655) (lf 13087719478) (lf 155655) (lf 155655)) (node (lf 99517413499013) (lf 138554572243056) (lf 99517413499013) (lf 99517413499013)) (node (lf 51132458688525) (lf 1044916484390125588) (lf 51132458688525) (lf 51132458688525)) (lf 114248065300118170422165562)) (node (node (lf 2885787659) (lf 113259361976336) (lf 2885787659) (lf 2885787659)) (node (lf 95119232770189) (lf 120952655151152) (lf 95119232770189) (lf 95119232770189)) (node (lf 51133398278171) (lf 7453367401470543560740) (lf 51133398278171) (lf 51133398278171)) (lf 3457297)) (node (node (lf 936836693155233928) (lf 113260167282716) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 99517816152213) (lf 747672308155727880) (lf 99517816152213) (lf 99517816152213)) (node (lf 1876165) (lf 114354578489392) (lf 1876165) (lf 1876165)) (lf 3227975)) (node (node (lf 33537050976269) (lf 819750797746552878) (lf 33537050976269) (lf 33537050976269)) (node (lf 17181376672) (lf 76969840869388) (lf 17181376672) (lf 17181376672)) (node (lf 16175194287) (lf 945870276460675132) (lf 16175194287) (lf 16175194287)) (lf 3359103))) (node (node (node (lf 1089541) (lf 1080983768276009050) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 801717705861644300) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125297806) (lf 1098959680723976212) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 14020102025499227422780)) (node (node (lf 42333143965709) (lf 819750793317302296) (lf 42333143965709) (lf 42333143965709)) (node (lf 62125695688749) (lf 120952655151164) (lf 62125695688749) (lf 62125695688749)) (node (lf 68725718605853) (lf 9003056033251550101540) (lf 68725718605853) (lf 68725718605853)) (lf 3473693)) (node (node (lf 7748434236364146507923) (lf 95668786528302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 1044909887320457224) (lf 101717107957911) (lf 101717107957911)) (node (lf 15503777959) (lf 1044946171204288560) (lf 15503777959) (lf 15503777959)) (lf 3162451)) (node (node (lf 720662262378037388) (lf 12080218164) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940561512599404548) (lf 7453313345080875483148) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 17248952529) (lf 9002956971651933814852) (lf 17248952529) (lf 17248952529)) (lf 131952334995480))) (node (node (node (lf 13221601413) (lf 756690508969115664) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160329) (lf 936830092729516052) (lf 128105521160329) (lf 128105521160329)) (node (lf 131955422773392) (lf 765702099828031524) (lf 131955422773392) (lf 131955422773392)) (lf 2105583)) (node (node (lf 774704907278172292) (lf 14630469656) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 102816619585683) (lf 945866978798223434) (lf 102816619585683) (lf 102816619585683)) (node (lf 843877) (lf 7674755353052736733222) (lf 843877) (lf 843877)) (lf 3309863)) (node (node (lf 810733704834072708) (lf 1376342) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107974313) (lf 8117234002149041668108) (lf 101717107974313) (lf 101717107974313)) (node (lf 8255266891) (lf 1098976173398392882) (lf 8255266891) (lf 8255266891)) (lf 3318163)) (node (node (lf 1319055) (lf 131953610063926) (lf 1319055) (lf 1319055)) (node (lf 1908935) (lf 7674755338759085572108) (lf 1908935) (lf 1908935)) (lf 16309182643) (lf 107214464679988))) (node (node (node (lf 11208417415) (lf 95667175669776) (lf 11208417415) (lf 11208417415)) (node (lf 6862972516324592599178) (lf 882796792805621798) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16443482323) (lf 7231925407792333471780) (lf 16443482323) (lf 16443482323)) (lf 3219847)) (node (node (lf 26939175854093) (lf 783712105122873372) (lf 26939175854093) (lf 26939175854093)) (node (lf 29140480991253) (lf 6272523563778688778248) (lf 29140480991253) (lf 29140480991253)) (node (lf 1925283) (lf 990885382684377130) (lf 1925283) (lf 1925283)) (lf 3506487)) (node (node (lf 6107144219) (lf 8855247897879028072492) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504365) (lf 6272640659568023879692) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980517037) (lf 1098979471933276216) (lf 16980517037) (lf 16980517037)) (lf 3277173)) (node (node (lf 352291) (lf 16107044940) (lf 352291) (lf 352291)) (node (lf 99739700883462732043010058) (lf 7674584206371291693076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023543) (lf 11544059948)))) (node (node (node (node (lf 1204357) (lf 107214866579514) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 74773166424072) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 51132458639373) (lf 7305712375291212873748) (lf 51132458639373) (lf 51132458639373)) (lf 16980598971)) (node (node (lf 9597722763) (lf 131951059927056) (lf 9597722763) (lf 9597722763)) (node (lf 95119165653132) (lf 936846585403932722) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510733439179) (lf 9002893903664964468772) (lf 121510733439179) (lf 121510733439179)) (lf 3195157)) (node (node (lf 3422724115) (lf 10469965852) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025317) (lf 8117333079141820743688) (lf 134702591025317) (lf 134702591025317)) (node (lf 1892455) (lf 891820483057057840) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 85835946946058649289785356) (lf 113261375242286) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 581699) (lf 936825693676109836) (lf 581699) (lf 581699)) (node (lf 16040911023) (lf 1098999263142838332) (lf 16040911023) (lf 16040911023)) (lf 3506559))) (node (node (node (lf 4630585349) (lf 16912769148) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 891789698409218060) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62127843434573) (lf 9002893894868871446548) (lf 62127843434573) (lf 62127843434573)) (lf 17249050869)) (node (node (lf 81000834017446539126980612) (lf 12080021528) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369155862660497424) (lf 909834883244310596) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1567320846287716380) (lf 936839987327270950) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3408159)) (node (node (lf 29138736029701) (lf 95668786888750) (lf 29138736029701) (lf 29138736029701)) (node (lf 135801968418983) (lf 8117450172732132589576) (lf 135801968418983) (lf 135801968418983)) (node (lf 66528037642341) (lf 1044949469739221040) (lf 66528037642341) (lf 66528037642341)) (lf 3293523)) (node (node (lf 990878240020267148) (lf 119858847760436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027664488512300269574) (lf 891789696731414540) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255348851) (lf 8117504252211544850506) (lf 8255348851) (lf 8255348851)) (lf 774708756574732316))) (node (node (node (lf 1105927) (lf 783718703803252752) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468488) (lf 1098959680724262932) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12470512451469747699730) (lf 8117333094534983532580) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2023663)) (node (node (lf 5301985295) (lf 131949449314328) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273753084066) (lf 945870277333106768) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 942187) (lf 93462515286058) (lf 942187) (lf 942187)) (lf 3326251)) (node (node (lf 5838921751) (lf 16912810108) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 738667307924226060) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925323) (lf 9002893911361545863218) (lf 1925323) (lf 1925323)) (lf 3309923)) (node (node (lf 1237135) (lf 12482871354) (lf 1237135) (lf 1237135)) (node (lf 14027366537) (lf 8117504218126684389388) (lf 14027366537) (lf 14027366537)) (lf 13724936103172250681444) (lf 13087604822))) (node (node (node (lf 13745036271623) (lf 6862999522521609830416) (lf 13745036271623) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 909820589593149482) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810581) (lf 8560090981101837107236) (lf 1810581) (lf 1810581)) (lf 3350935)) (node (node (lf 44533509398541) (lf 98966515908636) (lf 44533509398541) (lf 44533509398541)) (node (lf 33538930286613) (lf 8117197971152999383048) (lf 33538930286613) (lf 33538930286613)) (node (lf 8929278100447367282850) (lf 8117450191423830261802) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440955)) (node (node (lf 10537361555) (lf 1135001672419475500) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860077) (lf 7674593209172499939340) (lf 68723570860077) (lf 68723570860077)) (node (lf 131957100675244) (lf 8117504242315940200504) (lf 131957100675244) (lf 131957100675244)) (lf 3424633)) (node (node (lf 1400995) (lf 119860592590926) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 747678906030800916) (lf 129207314800843) (lf 129207314800843)) (lf 16577880247) (lf 13087653934)))) (node (node (node (node (lf 1204359) (lf 113262784528460) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109418018) (lf 945830694914506760) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 100949364644900102929465358) (lf 828743699323617300) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846250171)) (node (node (lf 11476787339) (lf 10469212184) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 936849883938816056) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675210) (lf 8117477209723059650596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375385)) (node (node (lf 10403094675) (lf 783720904437121068) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319140) (lf 801715504489578504) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16040927463) (lf 990899676335603760) (lf 16040927463) (lf 16040927463)) (lf 3408207)) (node (node (lf 85837127663781805736230924) (lf 11677925422) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 1098955282677366796) (lf 1630403) (lf 1630403)) (node (lf 62129454063665) (lf 7674755369545411149892) (lf 62129454063665) (lf 62129454063665)) (lf 10939924496))) (node (node (node (lf 2483200005) (lf 138551552344184) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 990868890211549196) (lf 92919941079177) (lf 92919941079177)) (node (lf 1513271052884099148) (lf 8117504222524730900500) (lf 1513271052884099148) (lf 1513271052884099148)) (lf 1056863)) (node (node (lf 86321394720901) (lf 1080963973643681816) (lf 86321394720901) (lf 86321394720901)) (node (lf 92487031301390908245950482) (lf 1044942872669577284) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16980353181) (lf 882796790993616934) (lf 16980353181) (lf 16980353181)) (lf 3178789)) (node (node (lf 10182836931263069331460) (lf 1080962877890625588) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1107986675685179542) (lf 8117504215927661133832) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1621361844068098148) (lf 828760191998033970) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3473751)) (node (node (lf 221207) (lf 9298239976024551850036) (lf 221207) (lf 221207)) (node (lf 13893165191) (lf 990868890009960460) (lf 13893165191) (lf 13893165191)) (node (lf 7718199347) (lf 8117513262709334491216) (lf 7718199347) (lf 7718199347)) (lf 837759151358033948))) (node (node (node (lf 4764852231) (lf 1080956279210246160) (lf 4764852231) (lf 4764852231)) (node (lf 90068884478223274941366282) (lf 882795693293994020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569875) (lf 891802890870849572) (lf 14698569875) (lf 14698569875)) (lf 8658067577)) (node (node (lf 13892722831) (lf 92369446338588) (lf 13892722831) (lf 13892722831)) (node (lf 1482805) (lf 990907373118521426) (lf 1482805) (lf 1482805)) (node (lf 1990885) (lf 945849385739485226) (lf 1990885) (lf 1990885)) (lf 3244337)) (node (node (lf 13745439023113) (lf 95669054717996) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 7231862344203410636812) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16846250187) (lf 8117504239017405317170) (lf 16846250187) (lf 16846250187)) (lf 3228009)) (node (node (lf 2214830105) (lf 131953878499386) (lf 2214830105) (lf 2214830105)) (node (lf 1908945) (lf 9003001976861882023948) (lf 1908945) (lf 1908945)) (lf 13724936103172250566708) (lf 138551552704636))) (node (node (node (lf 92918464454791) (lf 98965710602256) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941055131661) (lf 1098971775352168490) (lf 26941055131661) (lf 26941055131661)) (node (lf 16443482309) (lf 9002839860469435924516) (lf 16443482309) (lf 16443482309)) (lf 3260681)) (node (node (lf 82209907429036952849072140) (lf 100066027552796) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64325255864341) (lf 666607515668217864) (lf 64325255864341) (lf 64325255864341)) (node (lf 7047258149) (lf 936846584397054000) (lf 7047258149) (lf 7047258149)) (lf 3178821)) (node (node (lf 12550627475) (lf 119858310889516) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 6789167508031340363788) (lf 68723570810909) (lf 68723570810909)) (node (lf 1957999) (lf 936856480001851452) (lf 1957999) (lf 1957999)) (lf 3219847)) (node (node (lf 10773348927599370608674) (lf 14630469718) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1053955576127045770) (lf 7674611227969055965204) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 70926621122665) (lf 107214463926324))))) (node (node (node (node (node (lf 286725) (lf 1080962877555081268) (lf 286725) (lf 286725)) (node (lf 95119098552453) (lf 14630715482) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535388921869) (lf 909808493555744788) (lf 44535388921869) (lf 44535388921869)) (lf 8389615707)) (node (node (lf 11342585993) (lf 102264245534736) (lf 11342585993) (lf 11342585993)) (node (lf 26941055082509) (lf 114354578513968) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856248573974) (lf 990882084149493796) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3375377)) (node (node (lf 114909770817677) (lf 10469605404) (lf 114909770817677) (lf 114909770817677)) (node (lf 101716973740197) (lf 7674584199774221926408) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443580645) (lf 107756703416368) (lf 16443580645) (lf 16443580645)) (lf 3342661)) (node (node (lf 8043618171440365453450) (lf 810743595539005486) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17248493729) (lf 8560054939110678544396) (lf 17248493729) (lf 17248493729)) (node (lf 16175194347) (lf 936859778536783932) (lf 16175194347) (lf 16175194347)) (lf 3441021))) (node (node (node (lf 1335443) (lf 1335382) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 738667311078342668) (lf 127005338443943) (lf 127005338443943)) (node (lf 113813078204559) (lf 909808493555843092) (lf 113813078204559) (lf 113813078204559)) (lf 14020102025499227619420)) (node (node (lf 7453250302387237781643) (lf 927836086473162776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130853629149326) (lf 111057050353724) (lf 130853629149326) (lf 130853629149326)) (node (lf 1810525) (lf 8117513238520078680100) (lf 1810525) (lf 1810525)) (lf 3375389)) (node (node (lf 12013756563) (lf 11544100908) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 882780298319200264) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16040911015) (lf 1098987168514752560) (lf 16040911015) (lf 16040911015)) (lf 3244369)) (node (node (lf 121506840682645) (lf 837768491838160948) (lf 121506840682645) (lf 121506840682645)) (node (lf 1459208065340948484) (lf 9002812825677532119052) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16175194321) (lf 8560226106682844512324) (lf 16175194321) (lf 16175194321)) (lf 10939367448))) (node (node (node (lf 11074084997) (lf 79169937670160) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 882786897200971796) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027448465) (lf 7305658340891777351716) (lf 14027448465) (lf 14027448465)) (lf 115457138689183988937637950)) (node (node (lf 702640716170477700) (lf 138546787221528) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816485367955) (lf 1044943972181205062) (lf 102816485367955) (lf 102816485367955)) (node (lf 778319) (lf 8117450189224807006246) (lf 778319) (lf 778319)) (lf 3326245)) (node (node (lf 10537312389) (lf 131952670539852) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136281) (lf 666609714691473420) (lf 66524279136281) (lf 66524279136281)) (node (lf 16175145129) (lf 936846584397135922) (lf 16175145129) (lf 16175145129)) (lf 3244381)) (node (node (lf 86441664369572614215221262) (lf 113261912113206) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13356277897) (lf 8117450174931155845132) (lf 13356277897) (lf 13356277897)) (lf 16577880243) (lf 13087506460))) (node (node (node (lf 13355786375) (lf 94567664025616) (lf 13355786375) (lf 13355786375)) (node (lf 102815948431499) (lf 990882084351082532) (lf 102815948431499) (lf 102815948431499)) (node (lf 1728709) (lf 1098968476816900132) (lf 1728709) (lf 1728709)) (lf 2105585)) (node (node (lf 13892968591) (lf 94568469331996) (lf 13892968591) (lf 13892968591)) (node (lf 33538661834789) (lf 1099005860212703327) (lf 33538661834789) (lf 33538661834789)) (node (lf 1892547) (lf 891806189405831210) (lf 1892547) (lf 1892547)) (lf 3359031)) (node (node (lf 1269787) (lf 7600869300864496861228) (lf 1269787) (lf 1269787)) (node (lf 137451504287898) (lf 8117306059743079727116) (lf 137451504287898) (lf 137451504287898)) (node (lf 16980467885) (lf 882806686598266936) (lf 16980467885) (lf 16980467885)) (lf 3482023)) (node (node (lf 1319057) (lf 119852807929932) (lf 1319057) (lf 1319057)) (node (lf 50033081294923) (lf 738671706776043540) (lf 50033081294923) (lf 50033081294923)) (lf 139104664461493) (lf 927836092177694764)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971125167358006) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 16912449656) (lf 125906229502117) (lf 125906229502117)) (node (lf 51132727140421) (lf 1098959680723877908) (lf 51132727140421) (lf 51132727140421)) (lf 16980599027)) (node (node (lf 5033271307) (lf 9664380944) (lf 5033271307) (lf 5033271307)) (node (lf 11611234469) (lf 127550328922160) (lf 11611234469) (lf 11611234469)) (node (lf 67626072694859) (lf 7674728330355460833316) (lf 67626072694859) (lf 67626072694859)) (lf 3490065)) (node (node (lf 936836693155217544) (lf 10469687324) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 134702322573477) (lf 747672308961034248) (lf 134702322573477) (lf 134702322573477)) (node (lf 1876133) (lf 120952453562416) (lf 1876133) (lf 1876133)) (lf 3260743)) (node (node (lf 51129237020685) (lf 102266258800686) (lf 51129237020685) (lf 51129237020685)) (node (lf 2097312) (lf 882782497342357516) (lf 2097312) (lf 2097312)) (node (lf 16040943823) (lf 990906273405468732) (lf 16040943823) (lf 16040943823)) (lf 3383707))) (node (node (node (lf 872488965) (lf 1135026965952036954) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 828739303625916428) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092566125265038) (lf 7453367392674450538516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 14020102025498824769596)) (node (node (lf 42334217707533) (lf 11677319192) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695688721) (lf 127550328922172) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725718491165) (lf 765703200144965670) (lf 68725718491165) (lf 68725718491165)) (lf 3490077)) (node (node (lf 1220629) (lf 927837192024866862) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 1098953083654209544) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076870068535266164902) (lf 1098989367538040880) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195219)) (node (node (lf 8117288054694580748428) (lf 1080962874132234292) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613957) (lf 7674674273965792755724) (lf 1613957) (lf 1613957)) (node (lf 1153054011731804368) (lf 8560280149878373056580) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 138551552344088))) (node (node (node (lf 11074183301) (lf 6346382602065745772560) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 945837291984273428) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1728595) (lf 6789167521225479897124) (lf 1728595) (lf 1728595)) (lf 2105567)) (node (node (lf 774704907479523460) (lf 16107044888) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133603213631667) (lf 990902975072010314) (lf 133603213631667) (lf 133603213631667)) (node (lf 942181) (lf 8117504232420335550502) (lf 942181) (lf 942181)) (lf 3326247)) (node (node (lf 1237015) (lf 14631108698) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 8559955859918876213260) (lf 12416639145) (lf 12416639145)) (node (lf 7181262891) (lf 7453367409167124955186) (lf 7181262891) (lf 7181262891)) (lf 3514795)) (node (node (lf 1826977) (lf 12214796342) (lf 1826977) (lf 1826977)) (node (lf 1630345) (lf 8117477196528920117260) (lf 1630345) (lf 1630345)) (lf 9224480056519836713138) (lf 107214598897718))) (node (node (node (lf 13356032135) (lf 8855220860888101011472) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695816810658) (lf 1098969576328912934) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14832787605) (lf 7305712384087305895972) (lf 14832787605) (lf 14832787605)) (lf 3227907)) (node (node (lf 26939175854089) (lf 810733699934355484) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412517) (lf 6567671468958578475016) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990851) (lf 1044928579018129450) (lf 1990851) (lf 1990851)) (lf 3522871)) (node (node (lf 6107127819) (lf 100067101294636) (lf 6107127819) (lf 6107127819)) (node (lf 33539064504349) (lf 747674507984289804) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980418733) (lf 7453367412465659838520) (lf 16980418733) (lf 16980418733)) (lf 3309941)) (node (node (lf 417827) (lf 983116) (lf 417827) (lf 417827)) (node (lf 99740291179273090748661770) (lf 8560027921910960783380) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8121147479) (lf 11543273516)))) (node (node (node (node (lf 1335429) (lf 13087752250) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 882780300131205128) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249052440094493458444) (lf 7674647256766074994708) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16846315739)) (node (node (lf 10403029131) (lf 9664659472) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 1098976173398679602) (lf 1433647) (lf 1433647)) (node (lf 138003542139083) (lf 7674737337554715590692) (lf 138003542139083) (lf 138003542139083)) (lf 3277077)) (node (node (lf 5570207763) (lf 138548935098396) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025301) (lf 74770817613832) (lf 134702591025301) (lf 134702591025301)) (node (lf 7047274567) (lf 909834881834975280) (lf 7047274567) (lf 7047274567)) (lf 3195211)) (node (node (lf 85837127663781805736280084) (lf 11677646894) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614467) (lf 945832893065068556) (lf 614467) (lf 614467)) (node (lf 16040714415) (lf 1099005860212703292) (lf 16040714415) (lf 16040714415)) (lf 3539327))) (node (node (node (lf 1409392645) (lf 16913031292) (lf 1409392645) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 909804096918732812) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523155985) (lf 9002902902068126203924) (lf 44535523155985) (lf 44535523155985)) (lf 17249050845)) (node (node (lf 86321394720907) (lf 1080962874132037656) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 936856481008582724) (lf 1466419) (lf 1466419)) (node (lf 16980353243) (lf 990883183661023270) (lf 16980353243) (lf 16980353243)) (lf 3440927)) (node (node (lf 10182836931263069331474) (lf 1135002774884286510) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 828762948696850582) (lf 9002893888271801679880) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1621357445551800420) (lf 1098992666072973360) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3342675)) (node (node (lf 990879889489035404) (lf 131953475846196) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027736546106338197510) (lf 909804095509331980) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852679251) (lf 8560226109981379395658) (lf 7852679251) (lf 7852679251)) (lf 810737553593761820))) (node (node (node (lf 1006706695) (lf 810740301567524880) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962452104) (lf 90166329212964) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12470512453668770955282) (lf 801730896981262372) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 1958111)) (node (node (lf 9731956875) (lf 774711505353801756) (lf 9731956875) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 990906273606893648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 106994141370981130044981282) (lf 882798990016774186) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440943)) (node (node (lf 12282159251) (lf 6641611587432091074604) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232299) (lf 6567779557548658819084) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925291) (lf 9002902918560800620594) (lf 1925291) (lf 1925291)) (lf 3342691)) (node (node (lf 1826959) (lf 102262635069498) (lf 1826959) (lf 1826959)) (node (lf 1908933) (lf 8560226075896518934540) (lf 1908933) (lf 1908933)) (lf 13724936103172250681396) (lf 1376419))) (node (node (node (lf 13745036271621) (lf 810727102864588816) (lf 13745036271621) (lf 13745036271621)) (node (lf 1417261) (lf 936842187357421610) (lf 1417261) (lf 1417261)) (node (lf 2007237) (lf 9002812838871671652388) (lf 2007237) (lf 2007237)) (lf 3178761)) (node (node (lf 44533509398537) (lf 8855247889082935050268) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325524332597) (lf 9002641686692668473352) (lf 64325524332597) (lf 64325524332597)) (node (lf 1876069) (lf 8117504234619358806058) (lf 1876069) (lf 1876069)) (lf 3506491)) (node (node (lf 10537361547) (lf 113261241024556) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 8117315066942334484492) (lf 68723570860061) (lf 68723570860061)) (node (lf 138554573144236) (lf 9002947957855609290808) (lf 138554573144236) (lf 138554573144236)) (lf 3449251)) (node (node (lf 1466531) (lf 131955220676686) (lf 1466531) (lf 1466531)) (node (lf 129206509461643) (lf 8117315071340380995604) (lf 129206509461643) (lf 129206509461643)) (lf 16577781943) (lf 878301994975412276)))) (node (node (node (node (lf 1597575) (lf 1597516) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 990866691188293640) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100949364644900102929432590) (lf 7674674278363839266836) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846119099)) (node (node (lf 13624270987) (lf 95668786282520) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 990893079467360312) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191345281055680184474) (lf 7748569349845961801764) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3408153)) (node (node (lf 12013707411) (lf 837764099965665324) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 7231925392399170682888) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16577798375) (lf 1044942872669356080) (lf 16577798375) (lf 16577798375)) (lf 3457359)) (node (node (lf 86322065875085) (lf 138550143057966) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 801717703512834060) (lf 1663171) (lf 1663171)) (node (lf 13577380161132323209296) (lf 8117477227315245695044) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 13087408144))) (node (node (node (lf 4630683653) (lf 92368640606224) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 1044912086343999500) (lf 128104447402149) (lf 128104447402149)) (node (lf 1513254010252525584) (lf 9002947938064399990804) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 1007735)) (node (node (lf 95117487743109) (lf 102259682131992) (lf 95117487743109) (lf 95117487743109)) (node (lf 92487031319405306755432466) (lf 1098986069003329604) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138553297944732) (lf 891803990382575654) (lf 138553297944732) (lf 138553297944732)) (lf 3195173)) (node (node (lf 99516339626131) (lf 102265856294970) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107986125593821334) (lf 8117513223126915891208) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16175145191) (lf 7674674294856513683506) (lf 16175145191) (lf 16175145191)) (lf 3490135)) (node (node (lf 221199) (lf 837769591349788726) (lf 221199) (lf 221199)) (node (lf 1035941177349128326) (lf 1044912086343712780) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577896691) (lf 8560280156475442823248) (lf 16577896691) (lf 16577896691)) (lf 107212853395484))) (node (node (node (lf 4765048839) (lf 92368641392656) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 891802892548751396) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16309182611) (lf 909817289648767012) (lf 16309182611) (lf 16309182611)) (lf 8658067569)) (node (node (lf 11745222795) (lf 927833892684677148) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286643) (lf 1044950569250971730) (lf 33538930286643) (lf 33538930286643)) (node (lf 1876163) (lf 990885382684278826) (lf 1876163) (lf 1876163)) (lf 3326257)) (node (node (lf 31337759285257) (lf 783720901215895596) (lf 31337759285257) (lf 31337759285257)) (node (lf 102816351084699) (lf 7305649320498383061004) (lf 102816351084699) (lf 102816351084699)) (node (lf 16846250155) (lf 9002947954557074407474) (lf 16846250155) (lf 16846250155)) (lf 3309929)) (node (node (lf 2214830097) (lf 12483231802) (lf 2214830097) (lf 2214830097)) (node (lf 1712265) (lf 9003056020057410568204) (lf 1712265) (lf 1712265)) (lf 16980549875) (lf 810742501865848876))) (node (node (node (lf 9731907719) (lf 8855247882485865283600) (lf 9731907719) (lf 9731907719)) (node (lf 33538124898341) (lf 6375833648) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832672917) (lf 882795691481989156) (lf 14832672917) (lf 14832672917)) (lf 3293449)) (node (node (lf 79724190736521) (lf 837755297698627612) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538661720085) (lf 8117233999950018412552) (lf 33538661720085) (lf 33538661720085)) (node (lf 7852564549) (lf 990889780730806320) (lf 7852564549) (lf 7852564549)) (lf 3195205)) (node (node (lf 14698111123) (lf 131952938975276) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 765688906493804556) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584211023) (lf 990899676335603772) (lf 7584211023) (lf 7584211023)) (lf 3244411)) (node (node (lf 10773348923200854310916) (lf 16107044950) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053962173196812426) (lf 801722100888240148) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 66528306077753) (lf 927848737702264884))))))
set_option maxRecDepth 524288 in
private def p24518 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4426b46b98eae135a35bc75509ad071e35c81c68d671aec0e346a58d6e071a339c6b3038d05ce3528172801f19cc007466f8cde003a334c669001d0d6e1c0835a86bb0e041ae449189861242242c4c50909121e2628486883f131c20f43ed872e0fb21f8c39707e10fae1cb83ea88af0e6422b4ea389923a9274cc23d1d3137de2648df69d0308f47404e7783e639da744c1f51d1138ee2968e3a843307c410c421183e2084272bc54f1cad39260f38e489c6f0e7c71b4e418b9a3902716c39f1c59382e1c98e0a9c4b0e047124df583e237d2719c39f1c6538ae2648e2a9bc312ec6f0421783e2085a109c1f1042510c6265843084db07d4136427183ea09c2137c1f504dd1276264849c88030e7c20043fb873e0fea1fcc39f07f1375e0fb8dd68857132c2154429899610a2217c4cb085d08de0f98236846707cc119423983e608e2139c1f504e50b4e0fb82d285af07dc16b44638742118a118c1f304610b6e0fb82da85ab07dc16a42d983ee0b6213ac1f504e90efe1ce83be87fb0e7c1fe43ff873e0ffa252c4c90949128626484a0893f132424f44a38992128a6e5c39f1b953a1e1ce8ea29d07143c7434e6b83ea39aa279c4f31d0539560f88e549d8707947234e2183ee3882760c0451cf6053275fc3d3021d3af62c685ae8d431ddc3504ebb846208dc29382a69d730a8c07180db01111ad635a81c69d6f00fc1d54eb59c9e0eaa759c6ed0e7f1d3c39f46eb8eee1baa758c17903593abe2ec8ead87563aae382876e9d5304547454ea78d321dba752c1831bed0a8632c82a103b13a8e037852d077d3a860fb86150c1e0b6a74fc0e301be00aa1d5c39307553a766058d0f031a2e6274dc0db1bf13a660f880471cee136406746b18df61ac274bc61506c93a562c4858709e91dd63bb87749d1f3a3c749ce930322064c5744e9395fe063457a4e918a461522747cafd15e2063c5954e8d80ca01140444e4d8a263932745c393007e04e472783aa9d130e7c2b084f49d0f012c14980ce9d0b2fdc5bb818d19813a0e273801f046d3a06023806501111b5637c86d49cff006400f80889cfb39d473b4e7b803a022273cc18106d139de03282369ceb14ac2938658857b07bc15e4e738c2a0d9a711c6631c450e36332838c9ce3145c02d853900f639be3af867f8e9a19fa736c61506d139ae2b080a504e539a632e85d30c55399e0f283889ccb13ec29c4e63854a39862ca859109e90e9e1c983a684bf07b4046825e9cbf13ec1d54e5d882610442038d9e9cb7013c0a64e598b82170c1b24e5783da024c12f47058e9a1c1272ac51300a2085a729c5110bd51a663a686988423012c108421980960862728c393082a063c7058e1d1c9f1c1c34dc6f90d35393602880ce9bbb14b46ee4e4b8a0a148c71a429b8b020e1415780d10535392606d810a9c8f19941c74e4583ce0e3a6e2c0c101763714034802a84bb024c12e46e18ef61b82721c1f10626013c10b4e418256118a193c383064d38fe33c86fe9c7b142406743a9806a0ea2035c39d00d6039c1df4e3b8656377271cc04b019d38de0bd817707f51aa63c286a89c6b184430784f4842b079c06d810c819f07c410a40cb8196004c067423583e608d2719c09b07f937760f98ddc9c63141c2a44e2f873a079c086806b01ba0efa087c1e7021d10b626580e7085938b604d83fe9c57185c22d84a09c5314142aa85749c4f01246f3802a9c4b182c0b8835a9c47161c32c4e218b9a04ac16b4e1f81b606de0f38108836b06d40e481b69c3b0bc408a813a9c3713f41004e1983fe385e03c8e158d7e19e63be86789c271bf41d54e118c2a1962707c27903fd38360f4830104fe080a338c6710eda176a705c4ff007e0eb2704c5a90b4a1962703c1170275381628083050405380e09d8e018d861a5e3b086969bff05943018dfd8d461d3c3bc4dfb839a072c1548655067937e62c682a89bef184c2504df58a12084a6f9c099018937be1cf8dee9be3379c0a64def8ac202941fe4ded8c3a0d926f3c11d02360762364cde70d9110b62cb842c9ba7132c2cb84309b8b067c0d280bb03b2046c0f980c70056067c0d28dc4862307dc1888dd28d9f132c21646758cea1b3a6f5c6cd0e231d34388471587a62d72384c77b0e2919ae3358708800f001c0008519043d378e003800505d6378a6f4c7091bcf1dec3ac46d18ef61b426f2c70b0e2d1cce3388732801300240008517076d1d6e29c866d8cda1d6a6f1c3550b720afa385c66d0e151b2e3be86ca8dc71dec36446d38dc61dc4369468d83e208622bdc7670d1915de2bd84db0aed055e0ac815700553786309817b0941377e28285ae9bbb01bc11b4ddb83ca0e3a6ecc6f10f1e1e026ebc309023e0b5a6eac263054d374e08f85c305ad37460e581d10365372e0bb817b07fd175627c85ff0ba90b7e6e582df1a7e0bac6bb42df85ee0b7c6af4dcb9a8e35ac1728d9083ff07a40ff4d3d83e61394167823898d331a46e58d3c9b9f2e7c5ad82ef1781372e6e58c8b05c23532634cc6905ee0b7c1798c769b9b19240bc83669b970b9417d8c6a9a7b31a469e4d41823e00ac27782d898d33504175830118d1350663e82e71a8134f663c8d3d05de35b26e4c64f1b8f01a46e2c06d03b1370e6e18dc5005e00cc5a14dc59b862be401c8ae89b8700c401b803d15d5) (q (ReplayFast.packedGroup 6 0x71a007c00f0d893eee296806f04713ee62aa8e2c9f6f006c0634fb59e4a080a7d9c51707653ec624a8e2c9f5f04ac2e682da9f5b15542b84fab82723a9c2ec4eb38a1e0a4c10c43b98a2e016c1dc4e01807a04e47008200890f1d8436143298be605541948eb3090d3ea60238511042d3e9e03282309ec316047b04e05889238127d2c3810c121d427d1cee903fd3c2e0fa81f30549172e2e58f0a9f4318243164f9f983e35dc1828c7a9bab00ac74f8dd49f3b00f40fd4f9b815a077c0cc458581aa16127ccc5ef02a6121a70ac07b1c2a08027cbc059006a01ec71f83a69f2b061430f84a09f27035c06c802a9f2305ac304835a9f1f17dc19f43298be605541944f8d8c9a376a778c37f04b63bc27c5c1530bde121237ac6eb0de93e1e0f38f771efa02a478c8f2b018209841c7865b12aa3e1c4504f89895e1ac27c3c8e31282077435884af12893e160f383889f07140c1d546b186ee1ac27c0cf190aed0b0e0ab802b05860cea713c09903ea389a7bfc09901993df60f3835107113dee1ee82569ef30d1c0a885f1065104a62f78600824b04a409281d89eef387c1ef8e489eeb225c21b89f89ee705e40ec4ddf82f20da230ec6490c3218746ef84f49ee3165c073842e9edf31645c6828119a93d360aa8f4c9edb0c347814f6b81323da62ab82709d9f182c76746ab8d56225a78ac1791ce51aae505843b13dd08b63a88f14832b05542f981c70dda0c9a077c0e3045a0aa2076c16b0702077c077819501da03c435286a102c103be35586a70d4219cc07781609ecf142c2f54f6580b208827a7c5971e9d3d8e1e48430832f04cc0ee81969ec30abc2d148ed855e23b27afc6a30dd93d7676b819c9e873d0c0cb4f5b922a12bc4f74e25857238927accd13178203c4597464782aa191a377c11f05a5191e26283810be60ae419386ef0c8d3d5e23184829eab0aa4112822d06a53d4e74f82a89ea30e841cf849e9e9f039c1544f4d8be60c9a7a5c42d1cd6388a7a4c01d02993bae77581609e8f128c0e986ce9e8b0d3c1c88f3b8c96193479d4f438d5e1bda358c16b0c121ac40cc4f418d421a9279fc4fb0759053e1c086f10ce60d6c0a782b706753cf637c86f69e73088c15282a30caa3ce279dc22305523ce60ea833c9c47039c7114f37816a1a143834f358cda1bfa799c0a504e13cc670680889e5f074c0864f2d877a10aa795cf191e533c742bb4f1f84ce3c7a793c0470a1e1a32792cee907553c8e2a38ef58b163bba76cc04f042d098676c8261071e07240e68ef49e4307341c74f1f859a00aa78ec6671c890d760b5835c82ef05d40bb802a9e3705f40ec435d86ee0d7278cc1e71c8d3c5e0bd81b28e3b1d0438e4f158ec6168a789c1791cd93c465cc8b8f08122e4a787c3e70b0b161420e4f0d8c320d9c785c5c70cb13c260f28f078cce0e3a782cec30aed3c0e027868c9e0314e477fc66d0d7d3bf677e8415081a345a77ecd1d081634aa77dc55f04e93be630e83689def03442c080fc9db30984324864d06d2074c76c4ef59db23bce32983689de305ac1aec60906b93bbe33385ae9ddb0594775c6a10d153ba636387069dcf182c1f384929dcb187c2524ee38a8e16ba770c08704293b7e2b584f49dbb02fc05c802a9db701240634ed984c20a9a76bc6ab0d42058a76ac6a90d691ac631686b10f153b4e043810e9da303740864ecf82e2124a766c06504690f4606e842f0b5e0f440864ecb8a4608d2764c50f04253b1e0bd84a29d8b181c2494ebb830a187c2514eaf81b60a9a752c047042d39f668e84111731397e0218e5181360332725c58d054d388e2cb82a69c3b1ccc38144918c0e124270dc40b191d1b5636a86b89c270efc1f14e0f83ca0e42706c06100c6076235bc00f0d6d1dae28285488d23071c3aa40fd81fa168c348876a9c0b162c2174dc5818a350600d80888f2f13fc75747958a0a3a423c9c58b0b5d1e4606f82a28f1f1634152478d8256173416c4785809237123c1c4ff1c251dfe0f98eba8efb07cc73e477b83ee35023bbc0351cbd18463088e228ee307cc72543a987260ea23b3c03f1ca109762a7825c8e9f00f4702474d8a0238323a2c1e91c351bee01f8e1c87e713f470741fb83d207ea1f7c39707e50ece1ca83b287730e541dc432987060ca2110c1eb044108760f5821c843f07ac10f42bf872e0fba100c1e9040107f60f481fc840707a410141ef83de0afa1d2c39307490eb61c983ac88ab0e6422a43b5872a0ed21dbc395076d11461cc845088b30e6422c44538732114a249c4c309251076263841c8d671bec35946ef8df61bba348c6fb0d21071e3a781c68d5f1d3c35747218e9e1c8237cc74f0e891a3e3a7868e8d471d3c35146df8df21b7a363c6f90d8d1a1637c86848d031be434046e58df21b92007c74d001d1d2e3a6874a8e531d3439447358e9a1cd238fc7670e3d1cee3bb873a8edb1e143c147418f0a1d02379c7850de51d463c787508ce71e3c33947398f1e1ce238dc78f0e351bc63c786f08dcf1e3c37347618ec21db23a4c7610e9118363b8860c82e71dc40b947478ee21d1a393c7710e4d1b763b886dc8e4b1df439246db8efa1b6a35dc77b0d7519a63bd86688e5b1dec39646478f2e191a3abc7910c8d1d563ca86468ea71e4c32347518f1a191a306c77f0c19135e3a984d68d77) (ReplayFast.packedGroup 6 0x7e457c8b0105da2c9246ac64d1c8906e646a819b833606e40ce48d58ba6197c317c6af0f1218ba45ec03d03fd22de2e981331859226e3378bdf12512216743806b0545212e42182b1116d21164d082ab1135210e425888510860d144224885868e0d24439484b910a26e41a1884a916f22f44dc89a5068e22da45ec8d506920d1445e48d593a60d0c46a493380da08da42acc9917d60bc463746c981360322337c93305620ab442a433180de08d20b9c06d0661059628c821f0d9214da09acaf91615044e2e9865d01a6131c0f086010ef21dcc3518721038e3e943a8816302ca107408980910c0e04cc09a807502e619ba499c85d055624ca350c6a10dd61dd486750d18c12191a867d09702c60bc430050cd8cba174c30046918be2054434850cb80ca018c19f50c98cea4292198c331046d2f7e42982af12392e9607b8fe6969f2f7c5a782f11749431e08f82d6821307540844e6f9cde01e2306c1e70721135e2a6860d09ad218e4ab82af10c50436223810c9ebb07747ae50c581e241a2861c5f10c0538fe01a80791c7e0ea2860c59f0c061dd43b250bf8c9a0e2a85ec0db2177078c08650b9853241a285bc099019142d60e481d3021141a601a8059043e41a403c50b3820a42c602180c8a15f078c0d640078a3214dc3ac875f0dc61c1400383aca15b16e408a81eea15740cc1d650a9831a235a853c1e3021141fe08a907e9ffb07241c7478580b21bf438386ff0dc61a043368ffc8f0707cc3c246b987261e0a1ccc3990d71400e2de90029ff313ec7fc4dd59e1637520cac4c503291876329861c9eab038c7aa4ef7855e3bda2ecc4f90bb13f3e0208fcea00b0bbc8025021807240826abc51d1aad3ba62818ee889ab00f426a50a589f63ada814c0372051411e01d90469e1f03547874ee782e23b9a851c5032145424e33383908453056411450238066408a81ac58b20693e461bb8f908eef0e4c3bb425d83da09723a7c1e90e9d3dae02390929c0b0a447b54de181ba3812264c4c91bc1428e02083aca14307240e9810a99d70a1413c8ceaa13f13ec1d4509d892a0ffa84dc0410401426628e851f0cb1425e2f88326a12b026404a82a6a127092c71e509182f61282847c6550ca6173c74a4d578aa2141427a422984520cf261bcc3705da0c146af4c37987e0bbc60b4c15982a0bbc1768c36982b30541828d56a11b42346b283051831423617782ed1881422e2e582d88997132c06e81d8a113078444b5087933a034444b5085987a32841828dc0a107163c27a4ee980823ba2840c09904e541fe2dc82bca0fb0a44064507b86160b5a83cc5c30bd5380e01e8e0304011ce639c877289ab0be410043f1891613541f85077886a252a83ad0190e231c443624fcd80623f32837c30320dd41ce27e8ff11dfe0802838c23d1f5141be0c88625209541b611d8e549f9f13347e74487890e0802835c511061e3a92834c6e30ced419e27484dd0af1419604c8270a0c70cac16a4ff189fa3fc235cc1190b7a1ae2830c0210299080e14583010405417e08f814ca0bb00e427e828703fd416e20d904ca0b33cd41d5421f8a32016410f50578aae09ca82ac11f05b1414e38486fd075941462ab8572840713f401c8202a003122c800500f8a06403a827c7750ea5413602f851b076d412e2db8ea71c0d19c633887029fbf13647ef4e8b89fe3a2a774c3ad1dd2403a824c5c305b13aae2ed8eab0759411e20a83ac9d4f3a9c2ed504591a622d42e988d0a087227446684ad11a5390672084829fc3013c7f050418a1e3b62327c64f039e0e3a81fc11f1cb539061d08e40a07b143c752503b860a08027fec5371ffa01e2781c50f1e0540e62aa83f89e23187c0c283689dfb3bf47884c07968a301c2058c02a06f07cc0f88250a06b11142174e118cc63842819cf350a6d40c602f821e87e3023c20683f096071bcc1ad4af996060bbc1788af896072bec1828b0289ab135422b502185164082817c13b08ae1cb4349502d87ae095a815c3010516080a814c303031a381a813c613093940962ab8574a04713f40ff502185fe06347018202a03f15541fe501d8ac20ffa80dc17b0949406628b805b076d405e1958236a02b14647b250138a2e14e2808c32b05ad403e0208202a01b099c0c08362a007046417381ef2006080a805ce1d07591b2e36586bea01307bc37d83770bb5401e01080c8a00b14042dc8201057a400e37086bca00304642de84569f7b3ef43aa4fff8aaa15e27fec2af043d1ae60f786e50d713ab675685da8ceb19d43834ffb89a60af27fcc15f1d153fde00d80c89feb005401080c69c2b016470a45d98bfe17621f8c48b07e13fce28b8ff18b3a14da7f7c5170a6d37966f282be9fdb045c70385db095a115a7e4cfc904013fae17d82009fd3010479281fe9fcf00d41d58e3f00f13f960208fce9fc70a542ab82749ccb00d438386ff0d0219b403d83471cc93f4e0178fd29fc3144418c868c9fbf138c2bc46a58dd61a9239ec4e30ae11c7e38f873c9fbb047c16d4fdb82a604a46fecdfd02c53f662aa8e329faf016c03d4fd58bfe26e27e9c0f100f13f4627485ea9f9f3c941004fcd80b6057c03d4fcb811a02d27e4c6c50e0a0eb27e3c561014a09d27e2ceff0a6d3f0e2a782be9f8308ec7214fbf8e661c3a780c4fd1e021d127dec4c701aa))) (q (ReplayFast.packedGroup 6 0xd445bc88510722221c0e58ef10c120b1437988810be21d5a03bc89902263e3443e85d306f619744288077111502462c8864d01220e2c1a8893081230244452859100ea266c3f987f51312161c2c5858909ea0d244ca84c7130a262c0a88e031d8623ac4c4813302260de4329864d015603b44c7838f039239cc1b482d104e20264009814d168d26162c8864d1309380e78c886c930b423449846b7868e2612048c64d1c8a02441acc341217d024645285910c9a380c1ac811300ea15f40ee899b0b1602445bc886d133e26544c5898f0cba182426380d307061ada048c86d133e262405581330122264a1acc3590c9a376c326908d11b10d660ee8359133e262432e85d302663f6c4cb4e039bb623aa6fec55b04dd37ee2ad8f3292b701d44ad496182a2258263ac1cb0392194c32a85cf062e04b23f4c4b90fd130de195863e8d4305442f886a0982b01d44744bd38c7215e25d8c4e509d216623a0c4c71dce182c3a0496f82a217c42c2495d896e38aa454c6530c9a18ea193ce39019e011c087411391aa044a0b4c1d50215044e089898081db0dbc07641138c9a219c493838b0c9a376c1a7896f0be222a41a8896b068222944bf858b12ee131c2c8895d01a20e140f088e7026622a40a886530c9a0e3c0e481690dce19cc089832696f319347fe85870ca60d9c1b481f7059209c40128e94822705ac0894979889e3e2a4b8c1631ebe425a4b0cfa302c5257e024814c92b715442b9495983e607dc19c49379f4a18241bb87810c551d063a08756926b14742a4492f9f220ddc0b58f42914b235445248e98aa215d2453c593210522962c890c090c30b241b3484b8032009406647e988b642420aac77502aa174409447e7869e3d141118dfa82270adc08945f38fce1fa427a42c5858a0cea0aac5f302aa194c32a873b0dd6212a42fc2cf06cd212e2428f4d089e0adc2e746038bde180a2c8c58d0b221fbe03a857481d303a40ec471d9dce1c7478747eb87ca129236dc1171c05044e1b3897080eb044c78e80748d6f05ac348462f9c5e0f8a2a1c4bb1d8d107e26b887c80eb107c03a85430ef221f220fc075083e225a2c2cdfd0c0101de058813300ed107e03a884902263c2420f80750226222c42880b1026602442b48898883f219c03ac5430c9a135c03a82ab0226163445780750556044c20f858d1339107e03a82ab022616344c481131e1201d415581130b1a107c05780ab11d1107e089858d0ad223ac0998993133e02461bc865d0ba601de257862f033501d62a1864d09ae1b6c08985430b1601d407b80f50122107c03b88a7086e229220fc967086e259203bc1130ad21434287850b0b1613dc03b83e99e12032a048c973086e25e203bc34921862bdc5b58bcb176209044d08b7908060a645e98def171101d645481131e12150c36d88e7022625ac4c0813303c203442c583491096217c0568977057625bc0a880751dd603ea03ac1e101a201dc03a80908577193484640918fd61fbc1a4813309ee15f40a8809102d31a740b140918be205442638349070a1b9c38d86731ef20c9c2c2841f012205a428d82bb07d21ada42fc56912e9212e09981e106fa19742e98973015a12bc317819c8db7150c089859b05661b6c35f864d09ae162c2c6895b12b210dc4ab858d09ee142c287850d0ad2169c4b0895f0ba632946d4804103fd1a8e23284a48a87044c2a1858b0b1a166c27b84d90a1e14342b485a70d46217c78480cb10c2212c42d82ab125e24b446c8437015e0dfc5dc486185ba214c4918921086e248442980cb11ae02b45e28b7516c62f5c28c8fc5201d217e089858d124e217c42b82ab1255217e49381130b1a169c2b4850b0b1621842c689350556217a430c84b1e12174c065885b05562364497892d015610dc5ec484b926e0aac43046a39d9a0cc41f141138226233c3268e450d460ac408988488d4722a4089c6a30226193426b89508ef30d4485f46a38226235432684d7182916ee1a0838a89af0d441c543598c9a0d2c1c5411391aa044c8608c748227044c4db81130b2e235444a89f71f1a0d6421b89ec86b3044c46a88950b2e25fc48983790156032c2268bb882272354089887d056225aa089c5970c9a0e3c61b88d509ee076c0f281130562212c4288897110204cc330815102c640c42f8815110a204cc28781630d3a1a8c3738779212e180417780cb089a222c0588b62822715f44c0896f0fde1fac4bb886711ce04cc0698439098e17c40a88383069219840b18c6f02261a7429986e70e3619cc3a89097083a0d640b685bb09ad30de46a864d186e226c846c34f071531d6867897e986f14142878c75186e254263ac34f0446094261bc8d5182b216c15889269253078442d469fa11a305463a8cac8c7f30dc6528bed05e231c209ac929026918a62e9865d0d3e1a8c3b687790c5218fc30050cf912a0aac4cd4c7585e20c1463a50c392d6174c4c14871855a0ac443850c1a1820ac4157895ca18321b41568866a09f181c82750318b3a3e8e351877921853d062048bc49e030adc7394c9982a2425a60ad08d17dd215660a885498df19848604beb8a2e3c025efc05b1cde3fba588cf4102c52c2e019902300b6385a36ec1ff0d821b741594af996f203c458849d38be2054408949a1808226824d2c51b206126867d190a29253) (q (ReplayFast.packedGroup 6 0x71c20e816d07ca12944da42c58c9a135c4d88091211a271a0b0c58b122a27e41ac8161086e27ba0b0c64d09ae26e41be908d0b1627e426389b902660784329864d139e054407689df071e07241b382b70e361a740b080f105891c6e3738f4d14010aee32684d70b16283c48b89fb098e0aec4dd813306920784329864d13a2054407689e1071e07241b382b712e115ee32684d711aa225c44c887d10a219741a481330ba607742bd46e980be08820dcc64d1bb606e2356c149036906e6326908d037114764768918862304cc0a88347057205ac0768c990c822c0c37440d581aa0d720dcc64d0b7606e428e80770622081446a864d21220e3c0f081c90e35147603b8311040a235432688430d5a4244428838f03ba072428e46ad91aa225a188c8d50c9a0c4486c834109ae0e3c0ed81c903721ab438dd0910e760abc489871b21a91cee47590d5218625bc05689928e373e8c39d896e8d5b0c4486c83410c9a0e3c0ed81b90392135c46a90910a3b22040a8887d10a204cc85f81630d3a1b9c64c82b7057239cc443431181f62354326853109ae0e2c1c78341049a076c0e481b90a3a1ab438d80f501ee2bac57890d506020b9c17f8af715de0c44574471ba12243542be896f0e36244c39dc0ad13d91c6e15790cf18dd1ab68488851112a220443e81330cc2258228ec50521bd06e646a8a0a81f719346ed80fa833b034c068899481f7193484680fb11a2193403b84d70372162c28e88d50ca615f47db856d114a24dc1c781c906d20a3404c82530086031a07dc1b90b16235403b856d033a03ec4288917121a241c21b88eb070a1934345c4d711ea0d242c5890d0f821f142be838b069e274c47e40fb833a01dc46a851d03721934497908d0c9a010c06380970132162c2c38e330ada03ec099865309ae1ab40ee83690e361cec345492f8c9a01dc46a8fb70a3a0e2c1a788a50526094a39dc653094e128c4fe84ad14051c6e0998349098a054c07689c101222782345c9c913b224bc501468786fa278207dc6530152193426b86ad03ba3edc4c489b1135a034421b8f0100e6010c07d80c70d161a1c04b873b0e363c3c4da84a512f226ca780c64d211a193426b89bb0cba194c2be89a3114a05441298f79051a3ff41b446ad83ba21f444c8349026619742e9857b9fb6223a0cec07711aa06e42b6864d09ae26e448a90890266193484688d5210e02a40dc858b13de3dd444b8f5f122a193403b84d71372283c1be819d0d5a15ec07d8073133a27e4353871b1e1e281c7db851d1f7a2294788828d04a5308632e86b093ef10dc4fb41b98c9a376c0dc477985fe30fa0dcc0a911aa193450581b90ef20e2c1c78341069e42440ed81c9184243544b7cf5d12262734099815112de058c31e869d01da1b9c4ee8f0119313d7633082af11d625bc4c54c218c9a0e3c0ed909107160d04054887d112a2144440866112df054409986530c9a25bc0b185d10d3a18ec37384a719320bac7ae41b98372235484847738ee643320dcc8d5141643843bc81b9069243520dcc8d5141643843bc8ff512be06e486a8913141a27b409985d3012212bc4e6834f184611cc61041b981520abc86a88eb133e264c09984af0371438646a864d1416135c87050e583ba438e099892ea1c302a4848889510a2226443e8133037212bc44541b986fa06e286fc5510ae1282e5058896a1bb154486dc56f09e9436612b825100ca229286bc56d00ed43564c482af136d434e7fa895e8a3b151c28e50cf8be2262a28ec64d1bb60f342a283dd0a3a23543268551071e16640e481cd08560e7c7dc90830ae225746ab4fa3a1860abc7d150c391d626244c58091133d282e4ce82af141542fe44c884910fa22040488850a12322bc46782af1091420e00b8023018d40c61de80709f6f00447db41b3836611d40d64fc5827e06b26b5cd77183e0c0c6b54937913a22ec46488c3208a234c46085f1098e197449b4fbd939e283c7af89df125f0ae44974fa58a1615c27d1c913136e283404889cc9ef323d44c489bb1362268c7bc89a89c73028471c4f7983ba0e140b586090be2131c7de4f5f9eb6283a7a2cd5f05ce3292799cc851a8e0bbc6c84f2f88d2128249bc4af126d3bc61f18eeb8a4a0efa773ca091c4a2782763c45d0949394e06e842a98eb100c71f42cb859631d2161c0331c2e07ea114c229058538e62ad82749c5f008416c410983960422701c8a504a537f61b382749bb317c44e44ceb895e12b44f548a58ca6195c32688a48ab315641fe4ce18b86394a60ac097012a07625bccec30195261615c8f4c914b39d411c479d85b20cfa377c1c91e5d01de46a80768b2311c431d441f99d6321413d8c5282d3072c0b44077822601dc20f82ab1091107e2c88077115d03566ec8fa080ef164403b80d513390b162d38bb881ab01dc08982ab112d024609981dd0cba174c4b7407780ee3c6460a858b0b0e01dc089809105561644326888d10b6131c06a841f02260aac42d8ec310a20de409982dd070a194c326838b071e0d3c0e48881058a37f4443825b05722fe43778ce0858b22040a8834905ba07741b48e7304e2029415b8e21094a326444986ed02da071a086c0dd010e043203bc0910b22305478e858b02260aac1c280750c9a15f432a88990f3e1e74446885b0cba3a5426380771bb6) (ReplayFast.packedGroup 6 0x2ac2537cfcb1542002c52a803f098e131453790a3075a29ac26684fb15ce0f341f082491592288c74183b314821c340798727087d29be26384c50dfa1bfc3358725087a2a5c57383cd07c229ba7e5c00b14aa00fc263904515ce13ec7e550458016295426384c5079a0f845648a2300b60ed438986811f993f2e1d686ff0e4a2ac27c8c08f07d93cfe70e8e189cbf063c2594e198986131408b845293430f144d04ab1887a2a5e2ce8a9094fb13141ec83c314460ee45644a6f94462686564875d80b60ed2360c2931d660524066400b801611e455f467b8e4e1d72005c4c7098a002c53585030cf6288c3608ac900b60ed433586fd07521044207840314822b9456980490356026c70c46c1801629ac33d8a230d8241dc34246c1801629ac33d8a23208a29bc037839d03e601042818411081e100c5208ae515a601240d5809b1f723944015849504ee0a4408f8ae1156229f44978a968d0b131c342467b801629ac2638a910cf6290420880f50d0b428c380843e8cf72a440058a6b0a06131c33d90a3016a1bfc392843f0562268233dc045001629ac260840f08062b9456981ab0aaa026c7198e5f018e037413b81031bce257c16e87ea88b3110c39386c0816b131c7c8400b898e130c26281f1009e02d452090890cf62b9c27d800b14462a442ce843d0e461c9433587090e5a1bfc1d68003000a00241f68ac915a60e74033809b0056048408f8ae1152e16f422c467b816a29041498f6b0016288a05ac00b144600ec208804f098e2a4407a843f016a1c9412586ff1e7e2b9a05ac03b0822131c21f872b0d0a033c13b828f1f9629f2005c04f006a131c83b867b00f2002c02c8a6f21222904208843f0e561c9434286ff016a427c13b8ae7047e38f2848c03520ee19ec03c805914de131c844843f0e4a1bfc84f8ae7047e3a0a844c04f081e100c844467b809e131c33d8727087e10442078403148242265728ad3052606ac728507781ee2a42822ca910a0640fe02c8ba4a03b16f415e50078cca0e2a801c28f1ed1399601780789c3300cc06680c704ee03ac70c45138a32016437e8e650dc63d92028c0510a261a32752cea509b23b3212ec1ed04b904360f3810c9dbf159476f4fc9814a40727e1c015200d371e6e3823898db31b418282ef182531b65f482f118d93e8e2c68df91f460a927dec5cb05a93ed611b83330cb13cf679e835c9e8705ac7a1835c81c7038c11b45c98b92171432c4fa381be09ca7c8d0a30e0210f2423c1dd03be211a380c7270e0117062e085bf0cb1051609f81451d3d3de610283209eeb159c86d4f5d8a8e3bba787c2231e720a3c12844498892037485d46118cc6184432c86131c590f462c584490cc6078c1e8446188c21292780c5290cb13b1e785802b1d3e01941544ea389b2138c2b94e79839a074c06090af1f8a05147c9413d8aba0fe209bc13d000a04da2a4c50509c61522007c00f03f5167e0e68df889270f9c2bf865f0952181c2cf87690df21c8424981bf837e107271cc18f03263002581c39d1605385e14f85269ae7281450684ad122534b668f8b9b081634b2670c2671cf133261878ce099330c3481f4c6f8cca135a623c34719311d1601987448fd3185c3f445438c26150a198c52d06612c0e29284f495ef011c0674aef881e101468b4ae998c21fac68c4a0b8a0a15d2293c0650a4d12c625887470e0127e62048bcc93a710445ad49c98a0601047e449c796c6100c5b049c192322d6a4cac0411f69033e28780ce92f3104c20a8d1892e325444b7d077128915ee2bd84828d071c9434146d582a2054c4e4425d8a9e1b5412e496189fa016c39d493781263f0a497c3552005246663f840b190523b6751901e871b079c1c648d58a1a23a2421c18d20951fae807850300823c923e2c4ff19591f0602c805b188d149e29382348f1b16e42ed47818b6e176a2f3c5e70bc23a523abc58f1c5a394a39dc0331c2e080238dc03f0f2d0e660f6835507311bce02d805919911bb600b80230199195e102820b0ae916ee28189a08af7128c231455b8ab6103c2028d7a8ab736242018d7e86b716542f090dc86b304842e742c582fe3b1a15dc40b1ae506f632b855b04ea38e404e81d88373425c0de835a82c3137416d40fb8c9a376c0dc90d701f5053e0fa81f1052903ee0dc858b01f6235403b86530c9a135c0b088d1116a212444e88c911a64114457819d03be0df42638385029e0e2c1c781c906ce0b141a082ba858b03d42b590791781053e45a88d3113a0df4329864d0afa1954460816b0c120b1445d834f0722053c0e481cb0f020cec734878d094e128482142c58c1219742f882b90eae1bcc7c842bb870a1974326838b071e0d3c0e488cb117622d4329857d05760d9c86888c0857722ec329857d056e38847a681950dda05b439088cd0fd610720b0c64d09ae06e42c580fb0af60aec0b083590b760d24162868b921a10dc48345bb936210dc4d642c583720d642bd80f5057603ec2c581610c9a135c1628437135a04cc2e9837d168e11ec5e0435981f606e42bd82bb02c219341ac88eb070a1a2a1acc64d0b76193484681b90af60aec07d858b033a058432e81e1058a0d6409985d31fb602444e443598cba193426b908d13120e1426386530c9a15f44d181511ef20e3c0e48367056e388464c86ed0e42)))) (q (q (ReplayFast.packedGroup 6 0x295c38b859d0e4a10f21f5c4f908060f4426384c307d60eb41d4800307da1c5c1f9c67b0e162ac21f5c4c70dfe1c9421e859d14550f4601d90530b41044e27c8113146e104401d83d10e020eb21e8c4431509044e13b829314c22a9c18087ea813f002c27c80b508660fac208840f0806027c1e88acf0226155c55384f914ea0fcc2328acc88df3db452543f394fa29a4020803f0e6e298452586e51eda378c549411389f213042ba85790cc6188c55383f30b62044c2e485cb159a150c54941138b1a3814542811314e90fce2ba84c707e616342c585891c0a17cc542827b14e90fce2bc85750cc614c42d743d189f213041cf85551f7238cc2ba85790b16198c1e88017005a012c53e861108de3ec42e48a6709ea14a41f9446f896e2b7204fc4c1146e28f42aa85750af2198c31186331462027c23785c50cb216346fd8a2b1452044e13d81128b8b16c42e285c7147628b42a1c2eb14d2176c39a876e813f198c26085890cb214a4101842f013e12dc1ff446f873e3a2427a8a29004607c40fb909d144e28b451d804104fe24ba1f5c0b50016131c262897308de195c21f843d01d6166c2ba854b0aaa150c06583eb015624122a1c4c30a8627aa1f5c4f9098e130c51b83eb0e121bf41d2465789f2195a1e8ce51013638cc1e880c88cf728d41e78a1088df002c27c84c70aee166c22cc657087902ce29880b508b228cc0598a8108de25cc1448aa288df2a042198407156a15542ba85790cc616bc5518289022502ce22c8a3301662acc558870d0e4e2a04221c4c70b3a03d422140b388b228cc00584f9016a131c1e78a1701e62a042ce868f0cf6110c52e85ff0e5602cc54c8681148e3f04732805914d9116600584f908de09dc1498a5d15462a04180859d08b207f43448a1688df14c405a800b086611bc2ba85790cc61a0c3c984c7098638cc2a189f48d07166c29884c70866032c07584430e461cac38486c71d7a381453983ef156a3944021804b0092285c52e8449148d0fbe26384c30126153c1f7446f898e130c2a585530aaa155c55a8a7301260fbc38b87250d06032c075846e8d07279c2a1868293cf130c26289fc8d072a8c6ef84c513b225ec1ba8a02816700dc2638277051e2a045398aa30b3a03d4046818d08861a0c059476981d6110a3a7c4e30ae91ca62338a1c8cf7131c07b84430cf614f2342c3c31431116626380f708b2408a05ac50d001602d4342468f898e167482e80f508b11a16551850f14ba0c043428a170a0a2af427b8a81050a07f4344c6bd0cd62ac41e78ab28d0b1a1407b8a808d0b141455e850f14ba1d143628729098e11be2378442893309dc065446f8b3a2a0205ac00b093202d427b850f01f2103c533804114fa2b742358a51060a3f3c8398a8c87e701045628f71156238143898a7b0d8e0fcc5464449860a1d12101c4c7098a27ca07cc4c513d102d600584f7016a03e401d8a7d040503e605a8499001613dc07c846f14fa29a40168035007e1cbc399870b0e062ac41d284030a1e138426f84db0982284c5218a5f14c2019c0d5809b1c6600ac08d844888df02d4101c50f08ca299207cc50f144d02d624c800b09b613dc0208a7d040602d420180f906020c1423784c9954e3ec455540f981f209dc27b899481f302d420184f7008229f426d84c90aee166c3428689019606240d5874f060a010426381bb038607141d58fcf0e0e1bfc839869b0d8e1c9434784d50e8a110c77680f88d1313dc0208a7d08ca28ea342c59b09ee010426380eb0d11132605a8403008213dc26384c901d61a142ce868988861c9437f83aa8d0b13dc0208a7d150a1a1451d8a31092a0c047e48a2904fe1faa342c4f7008229f426d8fb1151513262648a37097a032a264c4f7008229f426d84c9147628c424a83011f9228a413f899489933ec471684c9019502d62538685016a03ac2cd859d0ed213dc02083ad0e0e1b1c32081bb038a18f413b856f2046403c07c83010d121db431689f08ed315dc3b480cb14551da626184bb13d5080e27b804114fa10441d686850dfa1c1c07a87090d8e080c2d08a8509861314555849513cd168626384c31f21126600584990a0a1682237ca3b08de28923a7ca4b1f62293a347c305026d168627b8a210b422b8c2078a5501ee2a3a2d0c4f7006a29f42328ade8933002c27b8499008229f45378685016a141424c90a30e0e1b1c03985a114a613dc0208a7d08d62b7a2d0c6450376071431e874f056216843b4868f01f20a2c5574a6f881e29ba24cc505093129be208840314dd29f61d58e1d14d129be26d8505147e2b8c5688fb115bd29a626184c50b6e114252ac4c7087e195e38083a48933143c5344449808638b4213809b0932076408180c687b7026c015400b87b6002c52a84c3098a29bc55f803f0822103c2018a4115ca2b4c2aa8e3301363ec4570811708a61ccc38183ab09f6140c5738a6b1d660a4c741804b0cae3dac0648449019929be1eb8ae7001629542338ae114fa1c3c3998e189343025404d86ce87b726841ed8a9715cd26861ed8ae70e4619ac5588ac914de0f0c55f43db87b6288c26389a10e1a1c9c83b843e93430f6c5118a6f157e131c26289a087b729bc55f8aa107b62b9a550caa10e4619ac5378abf15620f1c5644ab1898e13147d94aa1952e0f845734a97898e) (q (ReplayFast.packedGroup 6 0x290a527c4db1fa1290e6f782a487ef03841fb4a37839a0a9a4c6c343131928a63248368942b104401d83ac94270c541238fa8928f251c49682af10b1280e325833e93e70b1425f495b855237e44ad48278aae209a132c4e904c927660e682a8932f10dc4a5499581ba035c1fe494d8b7207ba003c4fb000d24be01d84fb0a3242aa482c0770af2232e33185ae9193163407d48618c9619542d74827a0ae09bc04e82a887ef0fdc36747e9a12a3b1a3e2c5031fc91ea631c8fac8f4f199c75e471f8b163baa249c435092512162ab8291210110762f78153087215fc069841d0e3e12123c9c43b1ec108862dc82e504411e0675a81368ee7340c1768c0e83f307e464a4769965e03c4689426584ca398a37ac3710572389437a8f4c8e9b157424b83fe8e6b3f2471183fa8e57125c09e472988324062393c2ef06020c1460847238e460bb417f8d4c8e4730b41738c1a8d4b05443528c468e2f077c0568ef68e1b05ac1bb81988e0337e4373c1cd1e0d1b962e582da8d67142c2ba46af8b6e045c7d5445d82fe117424f468f8a0240aa344c11720420bfc267902e8d0b0e0c0a886b28d07233c4618435119119ee79a87768caf199c1c546438c322182320c2f118cd18ae751876a8c3713ec7f346179d863c242bb461189ba15c20dcc371037117ce6908b9d082234da2e3c7a90f4e00aa2e2c1192039168627e81fc8a87150c70d8c9a8a87101c2088c8c8a731c4482642bb85762eac5d7840317590aee15d8d71080e35ba15dc411057507e60fc8c6d1aaa0bb461a452989f61f12290c5050a9215c2276c4ed09c215c2260c4eb09be15c2243c17703590af671c8b4503222e32110c519064a14e43ac86e30dc2088400682bc83db07b4046866887533cdc1d4447d8a02121c3c044578c722ef221fc117084f16dc22b43f58a1a3eb21edc4fd20463bfc80941b9868a0ae42f886090ee61b9c37881b88307072c1c8410d9d2a16ba001c003040503e60c18426813f010c1ed40038006027c4f3864d0c9210cc23480f907ea18d408641c186920242086c6671f4903e621480f90d9d027e00184c3098a10cc4fe8829104e04340e08a030bbe184c2f288a71e8e0fd427a809f098a000c0e08a03098627f4086861303a63cba0e0c4c5038227fc31189e90876223c06e843f098a070431184c313fa000c1fa8fa48383043426288271052130c4fe80030a16070448787e902f611f426081490362162c21981cd013d130628587e90c4617aa23ec44309ea0fd425141c1898a000c26189fd038204344f484af1559043626284c313fa000c25b84b91406243c08681c186fa0ddc4d989d9030a187c1b3830b0715043600184c5098627f425b84b9021a162c260890f13d2280c23e84a7104e174432081c1037618f4219862b0f121abc7cd8199111e10442038de10f262ad429083ea821b13144f489ff0876223c086894c8993061430f8366898313042e04459839606b2224c85b0876254221fc4330d9e10fc22443eb873e142c1f5443f8a16000a213c17f005503e60e98427094902d6214842b0167193479040738c261292005c1851dc9000e0598003016a002c26384c3098a10cc41489fd13e6209c0398653114e116c21f84a503a610aa039c4c51402232c26389f30166000c21986cf039a01cc07c44498b16437a221c6170c3613d221ec5010c4a0c043c040b38406130c26289fd07ea209c4f480b3073e000c05a84331196280403981c9039a38ac45384f5013f0eec2174073898a01cc1a0894d021a424c447843b13fd01ce2628433013e01cc768888f087627fc791894c8767037421740b38006002c26289e7092a110c10180b30a8e2532059c4330016000c4f3849508860f841eb843f07ca131c26283f51ee202cc55c8a1d158613fc01a805b076a1c4c33586c70dfa0eb42088a3b1c52381414984c914f21d3453240b38016000c4f38495087e110c1f083d7087a02cc1d9443d956610f450c43b3898e13141d983b5099a000402d8a7d142d110e21f84c7098a2b1c56f844907b22af427f8a7d14d20004221444995be10fc56384c7098a288402d8a6908873efc1da443f87860f3c1e68a21157a2b7c21ec03507e713fc53e41c38aaa0ffa051c0a307fd027e32181bb038618f46ff4003813e000a1f6c5530aaa12721f5c55509e9044e393870c813f002c04f83c308e2119c5628add156202ce7df8a68813f002c27c84c70986131421984a707860f6423c846713e627a44fe8f7108263e544ec809f14d21cbc3858ab10d0a2924018906f1549027e26289970e522b0c51d8a4f156238143898a790d8e096c224897b05262992001c0b3001613e404f800302260fac208840f07da0a4c04d83f3052609dc21f8a67087a2ab221fc2930aaa09dc7d884c914ca10f6180899487e713e42638a7d14d200b4020803f0e5e299c52b8a430e4a06ac2ce8769018d0fb627c8a3d08ca28ec53e8a69006a0fcc39743eb8016131c1f58035008200ec1f682931456167421e87230cd62ac433d43ed89f2131c52b859d08b10fae00584f9098e0eb437e87070dfe19ac3638725156210fc21e859d07d628ac54180f3079e28521f5c293052229fc52b874d14e1000e27c84c708060fac149829100060eb437e86ff0e121c941f7843d0b3a29c2001c403098e130c001804107da) (ReplayFast.packedGroup 6 0x321c1778d48866f07c40fa860321060a520c1c339066e192c0c146039e323c7427645ef85e231aa150c36303920a841b245c783ee07c43918c8a86d706141b5459f8b2e1562122c523048a39da2c2c36706c6157c83244ef8c061ce47cc44eb81363b6a26fc5a70b5a17021f3c3e715de34ac2018d1c87cf34a469984091a310af615e8e9c86d707dc0fa861f06d5053e841814e87430634344439b8a0a15c20c3c4ff0755054e055825b16f5034e38489368123194431d40739b5e2f242068da080530e04330857f0e81007e6f49012803320cc4148019003e199426b87d8803f20143d580191d86007a012cdd1067d007e00c801f02661f1a00fc1530692131478c801f0f8e167c3cf80d31622059c0b68072803f07740f08798803320dc3d580190f8e17bc00f88330cba18841c284eb0052160401281bb07ce20ac82790cc805307947838830804b17bc41985d30cba061c31084ef09be17ac01484eb0cba129c1f38025105500a61cd83a1090604bc1f385c70b09006627784df030e17ac00c8029031205342f78621012220cc09981dd0cba174c7ed87d4812304cc339834f1066024440646739846174c419462190660d243d545ef830e2012279c6491bb513ae25c8a8e89cf0d043338e0e804b009440f43e78bde20a2012c607098613cc2cf87510eaa1d8c0df8823152e00943fa87930f3d06fe39086f9086a0f9c0df8ec481a7034c06884e6830f137c2758571030e195a2dec1c914510e462de83908b3f0e1400fc01f0fe913ce2bf858109cf208c54b87f48983102c6c5443788761c5a1d2cd59174e102c6aa439f8082140c204900b20010e76281909a872304641aa81ef0da6395a1bdc67107490d760bc836283af16ac2ba407380e620aa0cdc51b0dd100961ce839f004901ce1cf83a100e500962238e52803f007c2608025005200647c3819b029a20143e38f8709de137c2f5826103ae20dc41988b70f55075e1be836f1035066e4258f76804b3c6400fc01f004a066c0eb87c7100a0c8c3cf8a97073e0e8455582611d86376c324901b072220cc0dc881683bf1c9c39141d79e121f1a0e7c66709ad066e3e38e67030f0d443ec4025803e061c012819b0fce0d2c73387b283371eec73383510f9d0096012819a83570ccc11b419b8f4a1f9c3d140ed8ba6322a012c02501da1f9c76187b281db3b0c3dd40258f3e13bc26f802501da06ac2f5819b0ba61f643f387bb0fc60dec7848d130562203a0d5c7db0fce2042076c7f70fce1f32012c80d0fce1f34130880d0fce1f4440687e70fb613bc26f802904c20b643cf880d0bd600643f382171cfe066c1a484a706e2182432e85d31cd21e1c3ba802502521efa012cc8b1eb206ac391401f830e009400f80ec8337204c3f387dc81db20343f387d8803f1eac0e782610f3e2a5c0768837102e129c54b882306ee05ac0a883830646077c00f84e7098e034c3428673038e1e2c35386f70e1a0d740548259052a081411b8fa10f1e197c41840ed805213bc19182db0312066c412881b098e03b20cdc15103be129c0eb87fb06fa04cc1a18ed7033602b440a419782a20e0c76a819683af05441c181df094e05ac1bb90e30ffe131c06986730d4e3e6c3fe41cf89be13ac2bc4025886e2aac32b866509de00a401284eb039e1f9c63782d71546167a0e7c665071e16340e681cf03ae37e432c833309e510de2b68189004a00640638437030d171e0a98828886f19941c781c90f3e2a5c1cf83a1089a207c21b80ad179a18cc252882307ce20aa2cfc2731e42392a0c3c79f030e13067618a7e872320ec40d8825105e20f43d788130afe19841c08171098e034c30581e10d21061e0128019018e061a150c649071d075e01284eb0ca6185413982a6830f171c54b839b073e1f2c2608621030e113421b87c7015a2f347a08bd4830f199400f84e70ada1b9c0c38aa30cae3c1c80b859e830f00a400f802509d6139c7d18273030e08dc72581cd03ae07541c8833305411b9e2b6802509d618543734621873e0e8481344c189be13ac2bc84c10cce163413084ef003e13ac2738f070cae07240e681cf1ea237e43108fb4886f10dc41147cb8fa6171e2e387e709de00a426f802509d615d42bc8c6f05ae2a8c373c2730d4b1b9c72545c78b8e1a9401484ef09be0e6c00c83a10982199c26b814d0bd6120a352c56d1061171e3f38a97155a09842cd85c7098103b640482b90f9600a400c87af029a0544099834301da2ffa2e3c59b18de19941c781db039211347a887c7102e00a400f802500320e040b58801103a202c2e387fd1042131c06982b90d4920061cd839f0876294c056836f179a1ffc1f38800955b166c555c4df09d615d2551c6651ffa39ca550cbdd168203c469c4a978b2e0e741cf80e708612a3e0bd8f50951b039c6e94a839b9a376a53fc1e51e0e130209fc175027e06c253ec1e5036129ee6ee8f4e94f329e4180872294f329e45f882eb17c529e6174830318ed29ce31b86330cb129c62858a5494df0ddc06a4a6d94ce254224dc49b090507e663681f894cf216c1578930913f15442a9865881d33054074483f913e0abc41f49d993b20e3a39ec4d90e7929762818fe891971634465429d853a3c6c82b4a559cc213d42ab82a694a7156c6c78d7d082a2ee2528c5510aae3aba521cf4f0ab2))) (q (ReplayFast.packedGroup 6 0x1ef411c481190220322004c4fb0806106c00483ac90430a2413d828510422d4c417c277105b399c06548219f0a2082415c2770aed20a63de84f4904b005c32980750ea2217c45248218cae2082411c80709e920862ab8e0505120a143208277200e15cc39385050a162da42ff8b6a8b0b005c015823902fa0b342c247739f0a1db632b866e8c831904142827b0512313c7028b588c8331e413c828719c638145d445c58b8a19021f8c44307e11ade17c8c608d2726e435b88aa8c5b31845ca828b1a191826221849c8bdf0be417e8ca48b8b0c143b9458f8a0200f481d455d860a30a2200c5cb05ad0fc62ae840085db110c25142e5822e063c01b83f10d2604ea170c2e505f20b8460b42e5983e0bb469f426b971e34642038d168417082c102857883df077c2f78be6830309ac0c08ef3054d062e286801882a30b942e240d583a638dc6e5858f085d017620884ff007616e41ca81151c161fa417886fb0dfa1c0c0ee879703161b843b0907f03de176c0a886090cba18b406a876d03da017435a44558b6e115240fc4ff1d6d1e1628c87848df71bec7278186903b011440c47d18c2a18ea30ec523048a16a430e84f50bea19621a6c3050fd508a61a6822887f70ff41fd855d09411dc608387708c9f193c3e847d38c9e1f4a3d8c64f0f61137e32784de9037193c7de48198c9e37c214ec64f053903a632780e8902f193c44f48158c9e29ca372c64f0dc9204e327908a9023193c60a45c98c9e17222e0c64f0b81203e3278dc6901b193c84c480b8c9e38422e5c64f0b9520263278f728ee3193c3b841258c9e0492403c64f1e1920163278e0c8efb193c3be47398c9e1ce2401c64f1c1120063278de68cb3193c32c41d98c9e07623ffcb3b1662105457947fd8c9e067c6f847cf8b6e1f3a3fdc6bf0cda3fba3fcc0331c291fa627f87e882df05bc0ca47f7a192066a3fac7850eed1fce01082728fe300447a447ed808a417a3f4c2f11d510fc6384872d07e11f96284823f1db1171619285c48fc701140a64781807e1e023f0c03f0276393c1d3478d8a020bbc3c647df8612417a3eec3c90a5d1f6e4f889eb095a241a3ecc4e909ba15d23ebc50d0ae91f2e3e589ba893725542e98952892f125c24d47d5802635023e9c0431e611f4633385c88a7b142429e401f803e0ee2357c2fd02be1aba22ac11708a91f3e28180411d591f3678882da8f9723d425689b48f93162c2228ee28f8f303c5ff82ef17c11f0e052856104e11efe22380c48f7b193c73a45ef8bde322a3ddc0e500551ee621c885a8f6f026483e47b589fa00cc3d9c05b01ee39bc7f9453d8492390a29dc001001a04e2007c1e9001d133629e84cd0a751ec62928f008f5f37ac4d24019803229523d6c01914e11eae00c8f5286b700641ad42658032099204fc019013d1e9600c8f748887006422140f9803203e2243c019090d043600c810c8f4700647634177803205da3d0c0191cf1051600c81448f3f006476f45e78032179a3cdc0191e3d08a600c82288f33006445347938032423a3c7c0191aad1e2e00c8dd48f0700647c947718032389a3b1c0191cc1187600c861c8eaf006476e475180323a523a0c0191cc51ce600c87828cbf00643b84607803238d20abc01902ad00ae00c802a89eb006427a41bf895215fc32f8607037e1e24313472790e22112391c01901061fa408546418c82315a390c6530b5d0f4620583d08e2f13f47f5468f80721a3a386c4ff208d14a6281852889ab13f426a4461847a3a920bfc17f08c10fde2c783f68df3000c52646ed80062a22374c003156d1b9e0018a1a8da7000c56c46b980062b5a353c00315291a860018a9c8d23000c53b46218006298a301c0031471171e0018aca89e3000c56a44e180062b6a1b5c00315810d7600c82970d223a7a188c36f06210cde1a286a08637010435c41f58eae0eca0cac3830329065e0ba8fc483070394818414f9c462212062c0dd0d9d009e5bd827f16a9008e21d80af01f9005e0138ec3066e1fb40c1814f004e07c40118017032e09fc1418f19018a2d520cbc6ed0c41060e0a787ed04f609e40c1414f804e065c78c814f0fd9065e0cb827703ee07d40138e970d22008c00b8603018a1e6c37482ab16f5065e0fa81f1032e0dcc628827706361bb4339431b83ea065c1b98cd4832f065c13b81f703ea009c74b831b0d4e0e341a887b086371a4478e87c9055a07d466a419784ee008c00b80c50f860dcc31041838d2207c40f981f518b2314414c8c4482cf000c55440278c061f5c41a802709da060c78486e70f72065c3f04027804e07c40fb8167063a11ec18d41679006009c27881f703e213842f58c68804f1f5c41a835109c213c42f580270b3613b2013c35d004e059c3d0435d900e3c2437387b70fbe065e1bf86d282cf1a4406881f703ea009c3d6883903c206e440c836b06ba0d8c41687c902ce130c256837d032d009e0fb802703e2005c78486e7029a29e42e386d30ba61fc20c1c1f703e60d3c0c146f783ca3c5a374c7bd01561e6a373c6671bb6053a369c2770046005c78480c50c411a9e35386d30fca0de43de46d386da0dbc3da46a78fbe1fe41b987b68d231fcc0f981f51e1602cc151468981562e62310c1f103ea1884339868596b609f4628467384f20a1c5bf462183e207d47b743399b2a) (q (ReplayFast.packedGroup 6 0x21c11282571dc2041c2ba87710fb2142c286835f1b022c9c6c18c25060a2584412c3c91af10d7e168835f03b2048c80887b585ba1f12168c1df0f890a7616884f484db19043d7805d000e09dc136829d042915762ae8d908e47363c2048d86853b0264242829f01b6005c02181030e4605f414e8157024624cc7398ea28f5f001c143828500ba2efc3da810f010e1eba3dac4fd000e03ac3208557050e0a1413b85750a1a2ecc1ef8af107922ed402d8fe68f5f2ee408783cf1ee225c2352c431089919ce1c49007039a256a003c2790c82155c13b8a0b0c82155c143828504ee19cc0038285050e2efc320855704ee15d42858bc107be2bc41e48bb5063619ac80c84190899001e14282870c82155c02e82771772001c339c7d71765001e5df859d052e19cc7a78b6f000e37bc5db4673977e155c14f86730806103c2bb87d9176e2ef422b8623102a401c0528e6b213a2f041998aa317761f3c1828dd7168d19ce020859d052e1a1485185170e0e2ed436f82b501ee0f3c57846418c821a9402e466f809a0322320c05d04ee190452887ef1d5d1906142867304f309dc3d740e9900e13d428f880b0af1034e2828277204a096a02ec05d1e3a20ec02ec27700ba034c03b854701d209e441c825a84f33c1c0e485570c821e3c41340d380ba19bc13b80d30a8a03a413c825b16f220aa3d9cc8308363202342c4fb2155017641e805c84b71a1413d828916a50286644828916d1017607480d304ee017413d82890142185c5a98f690aae006c010826f07be096c1a78253106a20da12dc05d051203a413b80a10c2e2da413d8b5307be2bac2ab826f1ed2006c44d859b0b4e1ed45a8871502cb016428c803509f60592050c0a104ee1eca050c25b04ee0284129882f1135028613b805d051209ec0748b531ed2006c12d80d3014219bc13c834f09b208e212dc05d01d2034c13b825b0f6701dc77787af96f215da12dc28904f609dc5a98f690aae008413787d5106a01dc777857681432da45a98b6315d63da42ab801b0042028413788250b5e19241b38d3d0656375c83d8fbb1b862dac5af84f90f65017607480d304ee322402e8e0518a209b4642859d10721ebc03b8b051dde03dc437825b1112032c78985768f5f010c12086c9188a320c14c800718fe0f1c64087af20b5001e201800680bb03a464480d304ee2d6c13e8c510f863da42ab801b004209bc02e859b1e12212c4388835069e20b4422487184ee03a413e8c511ed21f5458280f1109a02c442c484b84ee20ba416c3d5048231fc48c892f1889107e27d90331429017613b80e916b609f4628855704de3da4010801b0026296452d80d30cde20d41a8834f04f23a8c11c84dd0a16143412982d7191631fc6358a83029a2f9c1ef83cf0ece321402e8c8084f309dc2ab826f1ed20084337883520a103a607483dd01d221c42a380d3048609344258e0504f20a1420f8b1301ee20b2438c0d301d2212c13b88391e3a217e78c862a90970a1413b86731ed2155c2828021014209bc3c79051106a3c64337483586a20d3c03b88208f1f141400b853f0cce169441140e984ee03a43c7826d84da185e30b80ca8f1f09dc069878f00ee0d3c1a882850ce63da42ab801b004209bc4108835108b094c41bcfdf047120d61ef80e8904319942008aa28f1f03a43c7882104ee09b441c4821850e0a1413b8673177e2bc47b4809d104206dc44d482184ee0a1433982870aae09bc7b4801b006613f42cd85a70f6a2dbc28c805902cb059429b82ab1cdd1ed611a852b10163f7a3c7c78f020a20da3c7c28504ee19cc7b487d504db112c7c040e981a620d41a7882101d2094c7dd8e0504f20a1420f8cef16261ed467340e9904209dc069883500ee005c0218087048202043c787c3013237cc1e7826d00562a0c0f281770852048c074478f808609e41428277083e33bc65786c90a3233a43c78ff09043034c41a834f050e0a1413b867317722efc3e18bb71042094c5788fbb0f6a2ed2410c24116de14644108ff0906b20d441c883d9e3a20ee78c882a907309dc1f4866e906f010c13b866f1e12371241ac28504ee19cc7b4809d021619bc417c0771ddd042e0f3810a905b09e41428277083e2c4c657803300b201e433b86810cd61c1c4168ce51c520f14674905b19cd20b685184031c5233a23c7c7590ebe19ac382905b19ce0f1c3c78ce490431d643af866b0e0a416c5da83c717661e3e20190a28ee72ec43c746418a46005c7b485570a0a006c050826f09ea34f430c836681a73e14069458585fa322a069c76d01a609dc3b9858501a6208432082771912195c80390510e4e142c2ff8c8a8b0b1db406982770b0a1dcc12b45858eda034c13b85850ee715142a3900720a116163b68081010a0a1c06988210c8209dc1288585177e155c32b90070ae61c9c28585ff17811616832809909c6161413640d38ee620bc043825707ba09dc3b9882f010e095c03b882d10422c140758c5104fa2d6c64283cd19020ecc02d8fd91906106c06983d718fd034e01a80790cee100c069482f905a2084628827d105e2d6a419c3df190920b641683dd104209e43b9882d1066021c589827700ee19cc20f83cd07ae339428180eb0766339c7ec805b18ea33a2419c82f0ce520b641086730ee6095c13b8087105920867c288209063) (ReplayFast.packedGroup 6 0xaac158899a84b7001c13b81aa848b22541568841068e21aa11ec2770196001c7c2823186a23aca112cbbf00d62eca0b2c27b05122db45c38aed00d62e0208cc119177101ae03582ad02c9084e657827d16dd0806589827d15e1075e2fc8816828b19241b3411981ea03c459440db802e074c0e681ad028a3c0a03ac075000e09dc06d81190eda143c067821300220d2c118411981b6001c13b81190cae163478381cd0a1e033c15382130026155c1839057154615e208cc00704ee046480383890716073432682a70357143c8284119800e09dc28780cf042600440098307069601dc11b8ea30cca2a8c1c79057146d044e29581aa81b7001c11d82770cae034e80385768143028413d828916f902865d4827d19c5023e25f84430d4501e62ad82451af901d6003827700ea142411f83dd064d01d603a844b107501d6003827700ea01e42308e9906963e1203cc00704ee023c03c8e4c811f001c03a83e300f20cc203ac0db0216036c003801704ee012c047823d1d32040c19384db00ea42543d18eaf02ae42040be81d8811f09dc85e808f00ee3aba047c277000e012c7bf407984763e1202fc01d0f4501760d481a303b1001e02e8277000e0fa478e805d907609e400340098bde2fb2003c05d0012001c12d855704ee112c2ba85050142017c5ad808f07be2baa02fc00704ee002402e844b04b6155c2ba850501421434075828918fe017c58282850792320202fc3df00bb0024724805c805f0b1c0154009800e096c2ab8277001214140eb8007005e0a24004805f07ae2d7202fc007005e0a24004850504b6155c02e801700f22bac01a805f0b1a16a429f84f50b6217042e485cb16d62d945ab84ff02320bac0c386fd0e061b843b0894d06ea176a03cc0070012141412d855700ba005c13b805f0b1a151c03c861d00ca09cc009808880bf001c0698009805e0a240038b690012017c575808f85121c5414483c9011e2d7a074c67b1fdd023e02d851709f619ec29b82b11fcd017e1ef8009800e00bc1448b6300122bac5b4859d04b6155c02e827701d2017c0478b5d02ca2d42074c20107c503360898440811f001c12d805d053e00bc1448b6300122bac07b8b690b3a0ec4777821b10ba224412b822306820ca4441405f84ee0802004c007005e0a2412d855700ba09dc1008b5d000e096c02e802f05122da41e78b5f1ee22d8c27d8ff30eb21d7c3358705001237bc5b0402f800e017c282825b0aae09dc02e802f0aea01e628280170b1a37e42d48fa30a7e074c411405f800e00bc622805d16b6096c2ab827719120a5c03c808f1902269402f86cd0cfe0f7c7e98b04811f0f041e58c7f218a2c1203ccc890a3232142ce841f040231fa017c00704b6155c13b80e90a0a075c0038225160a0b440038c8516b600bc078825b00ba32047b8805b00f219dc3358709019a13446f78c830f66023c20382be819b320406683b685a30f3407442b58a0a16a4748422587c203a6003825b00ba2d6c2ab801704ee32240748b0501e200bc1128c7f0a1a08042ba859b09ba322c27c8bdf07823202112cb0501e23224142822519010a1627d83a3005e016c03c8e3f0cee246433587291bdd089614b822507923212112c4fb01e2167450a87070dbe0ad2074c00704b6155c02e827701d231fc1ea82018a1a15d4465857881d3001c644825b16b620cc27d859d01ea104450a86ff0e4a110420c83cf019b37bc3d9406b82ca0ac4834400780ba005c13b86410aae001c2c68225090a01ac28285a9019a37e40e980e8819b16ac2d48505090a16342ab80170a46187427a88070dde05e4065406b8c82089404c8485000e155c142805d052e09dc32f90b3066a033474d8df901963f0c85b81d3039a00b402481b103be01ac65e8d81164e360c612821f0d96163a035c2770aae37e40e981cd036201ac0efc50b17a501ae6fc828504ee1c042d6858d03a6201c2cd8557002e080416e806b03be0b5c2bc84f50bee202a035c5030b5a16340e988070b36136416883610cb20b5c197806b07561bfc3368fef099a36142ff8d688403140c10086bf0cda0f247f785370a3232fa19ac44b0cdd033613b80170c82155c003865f044a137414280cd1b02360c2cd844b216e012419a8c2489bb142c3b88578866b13f42c786bf0cda3fbc41240cd84ee190411280990cbe001c2d6848500ba16342ab8017066a15e43b8880b0a5613d42e58f15019a0124168433589ba0cd2380cd97050e30aa26ec0070896197a19ac50b000e1374320805d04ee089432f85ad0b1a3f0c85b8049090a0b441b08659066a1ed416b465f80ba1e9c0034287860a1f12136cd6d060a3072122c55b0e45089602e80070e020174003858d0c82155c1438285002e09dc11285050b52148c27a85c10b9617245e08dcf177615e4311865f100617d41228af1006611f2112c285050e2efc02e800704da232c142828707be2bc41428287000e166c11283d317651ebe195811f08011dc62b4866309be18c44144225806613f4143828504490d7e286857884db0a141438bbf00ba001c2c68eef09fa001c2cd86410aae0a1c14282770af214345d98041044b0f245da8fef0ebe1c147c1400780ba001c06d86410aae09dc11287ef05510896320855704ee282c320805d000e036c0758557050a09dc3d7848504da))))) (q (q (q (ReplayFast.packedGroup 6 0x34323dcc9510f72252a38ac6650e2a276242ec7630551212e5c78037180521165cd8c6505163442420c03b16a920f63328f208efb001c49047158cca1f543be87150cca20cc7468fa71c2e1df413086e50c620c7a41dcb95181206343a748399e3215c2077c0ef0f150dd6285863506e920de7408eb88e9f346467e8d3709b63022049c8251dd2345468b8cb31a32024c66b44d989b21d3a41aca130aee3e94308c557052913a627486109067005473d452d866214b40a747d3a04a009a321c3df0c85134619585cb09a11eb65c78c5b1a0e0e8468d47ab9a4234bc2058b9c8ee71dcc3d58c91081a2d723d5c40908162d9a3b9cb61191a105464e418b802e062a00cc01700311d0600b87ac890f005c24342c3800e0b0a19ac43306691bee2d2877289b700fc37d43d59e161eaa1adc01706b5099626d8264856b005c3a042b3800e0aca146c66107a909ce14682728303090c15a40df81be06023e8c6650fa117de04280810bed0ea62b48563002e13d2158c0350751008e15880228dbb001c36e43a1807a0e8212ec39704b91b0602586c08f370ddc7a141f783ee1e6a321c1a91e3a1f5485883d91e3a1f541f08eef0b1615640d480770a5f09ac4a2444b998a330c2038b7083533c743ea844b00863c2406341a38352068c3e944d18ad6005c3cf87510a5d128e32089548897195c2b5856d1e3a1f5400b83e107b20aac3338f091dde04342c5855909a240f41838a131e0e1e4c0e4844b094620b44a244d19e3a0f84777858d0ad6005c333810d0556195c3ea8f071fc607243218367059e0d4a135c4d104d634a42058b94905b193c20245f38be6302c68e834d18c520ae17f8301184520a60218ff701110a76015817d82fa0a72412cc5d18be310c63080931899208e6908c5b060a300a410c0091f3d1fbe18082eb18e51f7619d895902ad101619a8db517aa102c6d24335880a0cd23dac01b046908be1178df88f6731ec52e8d708f4f28244fd899f0e3a2782283c50711691db626e88c48a0f2344460850711a50a7600b829d06d1028e05181d88ebf37bc14a47298d46002c77d472793e2270c0dc89d48e4b245c47e81b912011c8e71084828e43267c4c5899d131206e44c7429d84d20a741b342d185a20c7a365cfbb04a5051607c802b097e0512351c6a3097d0cd63658e5d066908ae33181f30455171609785c4817b31c464f8c9b18a60e4464240b7816e02f401547158c2a415a380c6130cb11b7e644830518551b363de82328d97369472e8bc6880733546838d0d196234242018d0a8d5f2d9c1418c548d270a2c13f8b848cf705ec7dc461f86d205f42008364850333b45de8281190d186630f861c82ff00ac80f817e814703e405145438a8618645ae4673863e3ac416d465f996e34cc66f8d2b1a3a100c6924405882610142078bc28c9f253c25588e28c8312bc471461d8d46128a30cc543138d0dee294837a81b7146c06d460f98b634841778cfa883700c435740cda0b6106c06644038806024e2a780930836379482d426f8abe09ba2fbc017005508ae115855a8beb17042e5831e8bdf001c630827f19b515ce003862c804f001c2b9802705160a0c6264027800e009a2b9c0071edd156e2b185690c0e0a22295c133180d148e33185690219141e0dc88ba89bb231c45f81b911711346135841108062e4a266c783214d12660998906801300242f782fb187d1216282857888c3193c2e0848284f7170413d43278d260c9c1a4898c864f0c9c458444b88b612fa220c80d1c610f5632e8a0c876f141c2e085ea86eb205c2ba4345828600aa19ac403179d0ca60928462864f0d1445642e5919e04cc48942d19f5e120a15fc50b149e15ca156c5c11ecd056e00d815a8557192439041e391d6264c257899e835f078c0d7429f820e04040ec428984b6196202fc01b00bd002e25f846500150a165b187c5178909f62a9861909e9017e008805e84f717242414279829e0f8a00fc5ff003d09ce02590b684b717dc2fa84f48427209c152415b8042056a100c12d06b90516092848281b700ec342406b80d62ee2050cea7027501d62bc860f09e901ae6c78d8718520b946c64007800e09dc0508ec9000e02840a2806b04ee38f40098f6b01b6393403a900304b63c7432b8f090b560c5413982010426016413c8bc117662ee427f8ba484f3001c13b80a11c9a09f40788cf119ca213427f80b11c7d09ce13d828916da2e245768b83170213fc81f425b90be226a035c14501b6001c13b80a11c9a01d40678af7002601aa0a2c277000e01d4339830700ee0aa415289d903a6051441340db81423a0c00340a18142036c73342218bfe13e411040db814201d400382770492091c1a8805104b6143c346801301b601ae801806a81b7143c06d82a91bf223a212dc231000d091631d8651047b14bc3034225902e20542bc41ab8fba181a0b2d0b5215d02860b28547000e09247c2807504ee01dc1c481cd05521c9c0e5838b0c960cf424c80a1000e09dc0b282490a8e401c0d5416580ea001c13b823d048a0594793825482cb09dc003805100ea0d3c123807704b601ae0b282130402089413e8cef00d6339212dc50f0d1a00540098827200620844ec86670355091611e883d00ea0d4463784d70cae0e24325864d0396073419e82a90e4e096c050c0a1048a) (q (ReplayFast.packedGroup 6 0x64c0c68c3280ff18d4318828880cf165c7754063882a27e202fc1d108b1010e2168e8680130f841ec806300120d4c7c2805e8013018c004804300ce022478e807f020603fc06080b9103a005c0ab81d91e3200e40a2408980c600240218089002e1f540ab8833018a3eda0d1cc011a260bc467c412598120c0c69b40d59a1a0bfc63040c580c207947618f091bb6202432590cb09d20b62033cf2b0575018e031800900be03fc081807f1e3a005c78c88010eae15da031c00900be041403383cf000e03fc081807f1e3a0b74741806301820a4400b8757024a044c18f850b10d60ecc7ec8e451e3220e432489f307da25144b8864f017a048c6d2406780be3e1402f8f191f0e002407f810300fe04141a58fa700c6391400b86490c9a1d5c0928113002e1d5c0608f1d05ba3a0c148873d063e142c7d680c513e60efc1f3827e80c73cac02fc3df0012010c04480631f6e00243ea88330086022403381a91bb6193402f8a6c80cf010c417888880c70f7c004804301123edc004804301120184031806703ca068c0ec80d507ce251215dc829001109fe04984030cbe209413f8cd719b233741cf8cd2843b23cc47c88f111ee124c477416d936a26ec47a89a902da3cf4248416197ce29746124123800e2972089c12702460762004c3df0011042e60687671a01019662c8a5d1a0d00261ec80090aaa22dc41987d500ca0d04004855502c240f408583cf0226190c80f8f710c3a399c80387e31f4a2082032c0090aaa22dc0b0903d0216044c2e683e10faa058481e810b079e001c08980090c86070c80f84191ee2019410e8da71b32323c5e28cc50a72417210ed01f083229746518b63192e312427d803b209a19ac37e83aa82170aec08580d7071a087215dc1130576341468c8b950076058481e8c610a060f8469a8f2509a90aee0898643079e348c68c8161207a318428180090aaa1f541fe83ff08320b847b88c0900ca32d482687130d8e0aec45e45cd800e1eca293c83f1145044e2e6838d0f5a2512032c06502263b34293873d0be7199438045cd8012173408580d7203d173600487d5203d0b8602282e100ce0222297ce310cca18c4406438d81ba042a170c833008a1f8c04480611f1a10ba15dc2770f86009a10ed01f001106fe6028d2706063422041c84b007e00ec5a240098c860f640048083128a06fc306838d0c9213b4733887113e617ca0dfc64307b225140b0903d079e0024729808300fe3c642bb893b043a10144a581bf12a1087608580d71c92428414a8fe306a61ca40fb8a828073293c7d2400987b2058438b8039207a0d044198161128a24ec80385430682058473387e30b9a002482482e080730f6401c82bb128902d66dc840b17b100e60b0903d079e02d438b83d90c8614bc0038161128a24ec4a889271296216c53382af04c225041f0852f000e150c0b484fd02c2254c2998039080a06fc76188e306de01e20dfc955093619040df86f7129d00e61a983230a8611d401c81ff0d7a1b8c10e87b908951f1e5e2840d1b391ee61a98473186d1eb632184488e2f190c1e780b50f71135626a871718121e8e23d8d368a5f0f6429747a185d60c0463841699b4e05a46db46b78d6e30222e2c5c518c91d8e68c8c611a6e0d34604471583ee38bc7f1412182421f8a30ec93d10ae0abc49541bd885610a47b881cd03aa06f2309cc09060a34da2e2cc0d060a34ea271c5c50f8d132e44287c282c30f640b04039808200e21adccc3198e10345b8420f839a0e220b0c161200e190c2bb838b1f0a19343ea883309960d6c2aa8fad1f4a083c19080450f4629b21adc3cf02c2190c8038945071207340e4838b0c9a19247c28e6708621134351835a899705843218945071207347c287d507161934265901f07be0f3c21744cb84d60f2c35244139486220a0b0c1610626011c0f88413128a190c28784cb00fe079c78c8e45090e3eb42b8864909c60f7c8508871011e17ce162882c89972bdc321883714d905a62058bd682c30f7c4a2864302c23e1c0f38f19214205a4085857709da132c06b87a1052a3f8c6f785cc82c30f7c20983cf0c861f540b0901f1ee229b20b0c6430826058453645cd80163aec4164161928a104c41987d507be058402287a30c9a194c6ed838f039211d41adc61d105905861a588ad0c8625142f982610a860a542ab8833002e001c16e81610c4615bc38a835b0ec60c7c2e689710fd600e46d4847d1b45058641a857102c20c7a2f9c0770aee226c3328715146e0e3a209c9450c86104c50983df04d6143c7d68f190cca1f540e18613114a18ea2b0c56104ea13247e44413928a0f7c1358555116e2514135855506960b7432187d507fa070c45687cd04ee0a54458830b061222ac3d68b8f1a32119420985f28f9b20cc3ea834b0fb215dc2ba8f690cca184c28587cd0c7611d418f48b7932a042a458c29504d637bc0528fc9115a13247f147ad84d622ac7e48c0309121eb2456ca7b1ee1112e2258b7508163332455c7eb16aa104463048a78cc210da452c4b70385227e325838a9123388c7358a8c90830104420488980ee1e8c44d48859ee237ba01cc039007a2d2221cc88b13ca10e44f648839f9213247e348718f06042a437ca8d089920de023828f106d21ae78c90de90bf0a542ab839a8a931524505483b9076) (ReplayFast.packedGroup 6 0x191c3308539066e1d92172c9ed05ca301a29cc6610b45105e44588510a56212215cc95d057226c4332838f039a15bc46c853903860a54009821685730d3c4d8895d08660b0c332838f039a07240ed8ec306820f2446c853907ca0a54736823b047a024425389ab0c16105c5038a01210e277c4e7817182e20ae40ca44178c8e10dc38c87430eca1bac20b86611ec1105e4f6841712251bae4c78ecf133110de37583370cc227744e6898513fd0cde19b898b139a23f421b89c28c8f22bc461889d114e233a305c86d112622044478895110e225c30586610b02191a11ec815047926ae4dc898911ea26dc4d688a710f9257676186650586135c39a4871812208f220bc0ad082d1cd643889448a73236429c89ab1f9114e629c88d8858719941c781cd05860a4471182a3089a3f6402142c38cca0e3c0e681c9002e09dc4de83e30e6a09fc74389d9054622a4033828f08ea01543b182bb05851cd6711842d0776098c39a895d0f4926f62268597079225644d8c5f3135712dc04842c391da0b0a4d2cd2118ce34e420a85ba933f2bfc0788b4c933b2e34683840b1a1513062608d8293371e143bb47e1831a1f82308c0391f4a0c54308460d8e7a1832021c04307c51e466f7879092b3388c7e48a8c8e771cec4ac49978fe208e2266d0b5099a42ba476c8ed1161263639e844d11b2039411a486f879221ba4bcc73d089a23640728238858722c457482c31946186c647473b8e761fac593495f85ba0c24275846b10590ca60e988d8853f074c0e483288237257c869811b023a0a7a4adc30114ba34824accc7f1fce2c124a6cc591a222c5c6849075204524f66c48bbd081635fa49bcbf9184a30ac57e90b917e9023677e808c9267143c0f8873d1f5a023c176492f97822bc45df8bb316de13e401a87f4925729746cd8b0b1669246663385bb1a410d660278fc106b11de65c68d071a1a10443bc48f7847638ea21cc439182e0c0c6af443985d20bac61f427f84fe10e2479cc0706061eaa2e7c7a50c0e173a3bcc779011923c620782bd11b923b6078828491c32d5452e8b8e906b403441a48df98c216ec68c48d99ec61132092c1251a19103e2078e7d1a65103e4bc8b8f081e2e5233ac67520290ac664c8e5b02360cfa046c277171a344458b8cd51a0e023427d82b091af2cbc6cb861b1b05080615181d303aa08020d6c1d3039a06b2266c141028e1332469ccc1165635fc67690b91b250d6615282b505461954329835d023e0d62465ca5d18c1231e63185bb1a3923162878e42918339647b348ad86fa22b2014c5f1005122fe47088d90e3a237a45dc30114ba36c245cc9d318fd22de64487eb1b0122c658387eb166522b61b888da9157242c1b888fe907f27046e7883f081613041778d448863038421847a18f42120a21acc3114ba2fb213fc27f111a10d444a4673906e22ac4a24197832e19ca3ddcc9d18aa31cc1c88ca681c303843dd48ab914a22ac647841516c522ae52e83011b5122966d28a5d1941228e15d9055034d2226454884d0be60eec214842f01c2070a081ca5d020620fa438c87111c522161b789d482072974081488396b629745d9487190b6254449888a712a521ae23583090b9d215e720831e8123192c048485391da40e23f9c4c10fe60d344e046199ab2102c5d344c189822f020d3c6191e6506860d381a103b120b641680bd14ba1f52426c0170ade212e303863a907f31fc6a182ef1b0508f600b856f047920de6be8a5d190920d60ab833e847b18ec329823c905f14a428084fd1b6120b664287eb1af920a664585bb1b0520866438a5d1afd207659f8b2316562c541c88b3a9023354c67a8dab0722367a404c40d082a35ea211cdaf17b6102c6dd433988460ce2403cbef060632b23f9cb470816309a3f7c5df0c621ec43d247d599e635446ce83911b451f3648b837112011e8671080fe8c331e847a244238fde32ac1738d62880b26ec47a83771351028e2268a8d0aaa108c05142e1880a26b215dc2e10575157e47b89bd06ee26aa202c405136d0b861708ca506062fb22a7c1a510210d862af83610fe61b921ccc54f073106167888def030a18623e3c8d7015a214a3e1cb2d161e24bc59347b990ce02b447344d5911602ac4834269900e09a426a47ad964e03c45d94799807e00d457e4119823203d407b8af08ef32e3468680f3162d1d9e013892689ab201c26a4729823e204a20dc5ff09f2106a38bc0ad18411c060e186ce8cbf03c459a455d8aba237405588588c8731843e28d188827029420945d78aa61554351806286ff238c1bf895486cb175c4a2402f99c200bc1b2461d99c20d941638369005607440e980708c1b3edc11a45e58bbe179427a426984d213d22eec31d1fba0c822ebc99710b5173602780ce889311244a2455d816202bc42645398be63f2226acef909e9124e32c87b10bf112462ee84cf0bad0d160a5834488b31e643df426d84da31e2203c11305b1101621d887c88070bfc1748c70873f0dbc1be89e2871b1e642144161811235fc0b0818f17650ca625f832909050cd6409833e85c30c043bc42bb8aba321213fc43b13ed018e19a840500c61f1a0f7cba105de2f2a0d4c435136105166de8cf71b6a0e446ae410386020b9c6aa40ff94f207ba062cd7b1afa101c5d9408981122f1c0c88b488113))) (q (ReplayFast.packedGroup 6 0x243c48088fd01a205c2053c9ab014e182c05680b50956272c50389db0622233205ac63908ae2d341748ba2814f182c47582af1225017e2b385e480bb029c274805f0a1e0a3c2b8855300ba0a847888ef91bbe326414f405d80be039c46280a70a1e437c02e8fad051e0a4c1f1873d04ee053c29680ed031206d40d684650d9e09fc1df8011042e0b74183874f016a251a076c28f0e7a053c39a40e7814e13a402f850f051e08ec15a834f06a20b5410390df00ba15c42a98fad05260f8c13b83410926196c1c380e7031206cc0e881d302ea05ec367846304fe05cc0bc81a1087203b43a7417980c6182c08c89ed0e420abc69b82eb19f905ce0a3874f016a031643b89af055e261a05ac44b02d202d43ea80c4816b146405a84ff02e6136c01f87f5164105ce5a5840b1871051e23a80631359039e1f183b101ce09fc17086ab0d9e074c2eb89ed09ba051c0338778828f167427789e881cf13a416a83e30e7a26ac07383bf0fe210e43bc80ed9afa36440768c2881cf0f8c2a989ab002e0ef41fb86cf0056074c16285d701cd03b63cc810281cf182c08c8067910a22aa02fc05d07c6029c02f82610186019c6ed817903ca19246ef82910365019e224873d04ee019c1a5893b0576434c23a867280cf019c1a940c3869e1b2a02fc05f069e0d2c02e80a709d21124051405f80ba0f8c05384e90e7a017c22480670147228c49d406784ee0b7442d8ae911da0a440a78a6c80bf0174053835104a60f8c7dd806f09d20b5439e85f90086019c0a78555014a0a4407681e51b9606ca02ec0a700ba030c1a580a30a1e0a3c46285711f5a437c02f83291df1017e39e844d051e388c2878217002208d400a829309d20b640738ddb00be280a073c50f042e005427485710aa6437c7d688d903a624cc3518f568147028c061844d002e039c6ed8a8302f20794324832d059a07646ef80e10522051c02940e78146098402e87348147028c6ed81e501860d2c02e844d0832029c13b80e71e9e24ec1e48a6d129a256c24d8c6681cf1934226873d01ce0a447118235131a19ec6e440e78792113411b81970365028e02e844d01463d3c39a40a380ba029c39e80a3046a183400d8fe28147030c199832b014e1cf402e8173069611347118291089a388c12c85971eaa039c00b83c911b225641c28053092e028c1c38658870b04bc23a88a1128a24a44aa86410672238c3cd8938866f0ce413e828c846f0a547f18fc7013a23620cbc17b12b1030e02e8353046e030c14783070541030e053873d00ba08dc1308233079213a400b83371bb607940a481970c920a44061861c866f017411b82610e690a6e25f8856846f01742268433014e13a411b8ddb03ca052432d864d05360a4c28781ad05cb3eb446c429b8292065c05482911c46216c4508951126224a477b4237814e1cf4274805d089a0a6c11b828f1c461cd2161cb1501e22e1215cccc719a232ec5fb8e8509b508de18f82db004200747fa82371e9e3f8a14dc05d089a029c23a83130e6a0b7413b8e2305220a6c25189448537216c146827d18c61fac68e427d81e209f2146cb350fd62c2213ecb6702462f1a081c2f1030e13fc65c8d4b0f0a2c72036c897113222040dc888680d30a3443e405d86a2113405384e900ba1934329859721be10846ed838f0a1e072420b86a3003a1fc42bd405d869e1134053873d02060a4c14882531c4608e400e806900da3edc4bc873903ca01742aa8dcb0361040e053873d069e13a42fc83510682040c15c850f0ae23eb440b88d904fa0e1c0e981b3053509f6147850f002e09f4150817d05ad0ae6274873d04a60a5411c8979014a007416b856085371cf427485f90536143c2b88fad0aa6205c46c865b03a624cc35184331356182c15c81e31ebe410c6b981e11ec210dc3b242b99542141c39081e10572270c4f789d5037227c215ccefd05720abc0568a0d0d62277215cc9170ba6147214dc253052a3f1c4bc4103814e1cf41a784e90bf20d4422682611c46039c16a828f04c60f2446c895901da12e437b40ed84ee0a6c161828d02060ce428380ed057227c44e181c113dd0ae605684af11060dbc4f040ed922e24543e680ec851b26b44dc828d05710b0e23a874d01fe19644d6865b057322d447a89a9137607740568f888537225c43e8507113221440e0888082ab0aec49d40a785720cdc16183e30ace14942b78017160616641de8425070a22a4332838f039a0724761801706820d441a780fb082e11d43768293051e081c053826b1cda1de4015811107ca0b8435589c305ca222c4c989e90be219840aa829a87cb34dc6048b951a320c0c3f043bb92be0c7a19bc2c3066e0e167618734866f0ae41f182c30cca0e3c0e681c903b63b0c1a08351069e3eec1298293051e39b440d89b1066e213431d83bb027a018c4d5888b13aa241c1b7811886af34cc5ea80f116790cde4f384a7102a11d42f689ab0c16046421c827f0d561b3c32383e5086e1d0c375829b12260dbc4ee429b870a1b5c330843b0b020a6c3a9835713a9046608c877885730b0c76182b905263edc19b84170e6914ae07f893a882f0d3c70143378cca0e3c15c81cd13623ee446c42b9858619941c781db1d86257415c88a908ea1cd422684210afa10cc1a780fb1356105c1728337122a27bc29588d0866f) (q (ReplayFast.packedGroup 6 0x199441b8ec313b2135c14a8def135605e403188a503de11ec0b9890683df19940e8c091047906de2b7846b0fbe173a04fc0171fea027a0d9c0631f920a520d0c2471195021e0438008832f103c46f4181879e00720b1c73d02c505d64118dd70c1d044e52e81ee80f32cdc1778b1e80a72e842068d4e805334dc68c87cf1a61007600e85050052014c0ba8fad09d21cf41cd80c1002e0a441498531068211642908351069e293c1ee86ef1df2023c16a82ed00f2228c07f83390d0604bc7af872503ba02e203cc9ad043a26a4089807882eb05d40298291003a00a41cd85531bbe14147d684e9002e0a4c0548ddb0a42196c0c08351149e09941ee83cd071a09fc451887d116a26dc4c481e11ded05d60ba80530052065c00e40b3854602cc1524197802e0a4c1cd84e91fea14848698039069e090c16b826501fe26aa0bac02902ea00720c9c9f1095628220bfc06d10f905e62398475057505d61a8852082e30b3c41a4093812620942dd8822825b04b4100405380520074290801d0492217c014c01d0a0a09dc7618f190cca0e3c0e481cb00520a4c1488ff51cda014c0b887950ed624d428f881507ba222413f813d06a6204c7c7413d9fea0d2c37283ba80a719941c781c9052239b478c8ec31fea0a4c0e68351069e090c86982d3054626ac07f863900a500a6332801d0a0a00a40b8876b126a147c40683dd0be62054444813c82e706440c98b4a827b04f4031894482e318c422040298cca00741a8834f048609240148053802e150402f884c80530a54332838f039a072c0e480171e32141413b84a70c7218cc40687a508ea0f741e6805300e205c4052842b04fe1bec15d876304d217244dc84a50051029600b8fc7014a0a720b8c053052a005c78c827704c23d3c131827f02fe0aec3b189b9005323b4014416d9a1a34dc1808c6082cb2cdc0788bca805321cc43c887510fe21dc014887a82c70d3c4078252829f10d42018836825b0ad422f810882370a84460872282130d7415140ed83ca121a073c29904b9037621c8c291b220bc46a340d998522ff460b8c39072230ea061c3e304a6010c06140d7941e280450389df0dea273a05cc507017e1b540b1869d0c521bc477389d0814f0e7c48d837112050236463827d166a16ec584405d933e302a02ac2c91fc5007602e8e450c92192c78c84e90e7a029c01c801d0526143c1478e1f036e042485a8fad01b20da402a808d06a6085c11a80150f3902360b28e450c9242d41b4810f0866005c22c8109036e387c78c80eb069e08ec10382d50f0604b44f982c5089e035c05c9043017e03740468499126d037677e8937098220241788b9e81af26b477e87cb0572262414c816c80ab0074147805d1c8a192414990b506d2043c21981b701ae036478c84e9002e143c7d684591c3e029c01c80eb04ee23147e0804f0ef60d3c3c184cd08d611d416283c900aa02e47af80bf0e4e130440485d317762edc2458a08817f027434387cc817302e4469808c8173019c3e6837d0f4d02761b8836f122d01fe65d82eb19a101564dc89ad1dfa1f2c211881d127a157c40885330a6a186c01a87f500b6332a00ec01700ba3c6405380391c8a192432584e903ce039c00e835300aa0a4405c80bf0182055c03f833f013a3c4414f8368813b101c4a8893b020203744b782ba80ff017478c8039065614aa02ac29500a6387c0db807f0aae027406c81f704e90076073805d1e32029c01c8e450c9a13a439e80eb04ee0d3c12980ed05220304757823900aa007416b82a101fe26a408d88b711ae13e439d411b91ea044e1bb89ba81db079c70f90b5101d039e053805d1e321cf407380c1023618ba073c05d014e3c6439e84e901ce005c722864901d609dc14a81b7021e155c4ca83c9099a11ac23a849d128a1dcc327892b0845039e722864d069e094c863807f05220304757899680ff387c03f40a780ba39143248f1909d21cf4075801704ee0b741a8834b1f0e08cc053850b1f4a18441f583150616155c060845912e211cc2348945093a20b432783c9104220744088a5d19521f0430d40a786a20d2c02e8f190e7a3e1c1198e450c9203ac00b80a70526143c1478307118a08340db810f02ca3eb415080dd0f0610cc4f982c5128a193c21182b901ce016430d8d7f011222fc46d40e791c63a4c59540a786a20d2c02e8f190e7a3e1c1198e450c9213a40f380a7063e039c148862f017e005c080811305b60f2430e40e79f0e005c14a8053036e155c04e8783058e09d2053c3510696017478c873d1f0e0b74722864909d2079c6eb807f0c5e030414880eb002e09dc22381011fb211ac4008475093a1d5c4a2864f00aa2084408881d0a523f9a03fce450c920a540db90b50aae02746fe405d80ba01fc0538fa50072155c1858dec814f005c318863515460e3c2e1830b0392072c0e687a51cda1ef43d8828f052211ec038825300a607dc1a9407f80ba142c13b807f1f4a00e47d690df0aae0b7418a830b062e0d440538469089220b2053c44d1c4611cc46c81d314fa1cd203fc05d002e18d403f87ef07c501fe02e8635071e07340e481db0c6218e476185670a16005c1a0844d00be13942c987bd10ba01fc46c85e908f611a440d8df71f72029c4d58907057a182c4c982af13d9029e31c89ab014e0af430588eb1222) (ReplayFast.packedGroup 6 0x3fd47db804d005e0b6a052c0a500d201ac274873d04ee0e241c58321063a072c3258649089202cc14a85570ae2143406e82c119c208cc5368475032e002400b844d03060d1206ec5dd1fc61ed419e40b3864213a400b8fb705221834024802f067a1772035c06b200d02960348017014a017c035834b0a1a038a052c2610716401c190831d0c9a13a408f85dd029603ba034c06900be03b40358351069e143439e84e90ae2154c2ab8155014a41b405983d30786035c06e89aa818b07bc7af40a580d201ac02f850d0ae2155c274873d069e0d442a9815521be03b414a80ff1fea3edc0268109025a26aa034c01707120e2c80381c9039a193439e80a500d2031410482930ae23eb449981c3011e236413f8145135635ac0a3904306923d7a0a3cdc105ee363a0a2cc9908f20b7c2eb89ac818b01a4052900709d20e2c324864b0cb60e240e581c903b609dc06280a91fea434c1488369028e05cc16c8c6906760b8443e89b7028a3bdc19340c589d21cf40ab8295010a02042ab839b04a208e438a833a80d3029480384e9071619341c481cd04c21f9c15382d5051e31a403440a587161934324864b071207248038277002e0b741028f79063a029408f814b029a08a423c8475028e11ac25081e304fe03144d083cf02ad078e57488a503c635cc0c982af10a1070e86f8fad11b21b3a0becc7914ba359a0a6c14d1e723c3c79d86510caa155c2a2828882e70f5c1ec825681bf0be417982fb18590296274811f040a0b6c06f8157014a0a5206fc4e9023e0b6c39e8fb71db60a4404b80df1df20e6c128415790be095a0aac2d702fa0b5206fc2db01be08e20a6cf390446098c147824f067a02140ab414787be3dea0a2cc1f1aee31ec1a68d7080d701ac332805f028a3954836824908e20f0c4384145828a11240a2806b01da017c1e98154828b017c0a384710289051e035866501da017c1e983d907ae094c15d8471109a089c4d5406b86a20b74076805f03ee05140a38293051e0c1c03541478cca18ec1a5835100be0c7c7508833028d051604886650866222413f406b88ce22a433280910be609dc1e98889207201ac0a2817311c5051e3328091115217cc31d87d105ba159c3118277063e3a847d7811100423fd41e983d707fe370c444827f0386051c0b9814c83ef11c402f41ef8e4a064e675819283870aec03541b78aa637b430f81ad865e205a0d3cdc11942333c6c78dbf167a13e418087f8823b013408e814103a607340d88ff4830309fc15d40e38ae21cf4274826501c600620bccd0d024a23e40bbcd370c4a34ca0a6c17702761a5c36181fb029a329427c8ca282ef30fc5f6847d187505360a681fd16c600dc5f6414d83f632145b18bed193e210c65241479b8236f423e8ca081e72c6c0798b988283005c1e08431089904861eb805e823b0f0435241098f1608e207dc23b052a434c0a0873881db11e402fc01d00be093400440d7802e13a47d680bb871a09fa036c82f0a52325427c8c9280bf017c05d85511f4a0074004801d048e01b405d80fb04ee035c02f80870c9a376c1a8834f07be1d8c27482e109c6388416b8ff501d9035e03680bb01f60d4400e8085048e19346ed8653010e017c13b8121029a04741ef8475034212840108ff50d560b840e188e104d626942e989f080db0074004801d0682017c04380bb048e09041a8834f02120f7c13085970c9a376c329827709d23fd40db82d504fe27cc1628063135a01b4097863e8173317452e8d1480db229482187cb00da078405c80d6818b038421740bb803a002402f84e9010e09dc0f780c501760d3c71082d705aa049c13080ed05223fd4279836881db13a47b38009010a0204123808701da120c25f8489028e0b840bb89ed02f21674032891912b60c0c5f0417982f21b7c41441799176201a0bbc177110622e42088c25060a360a0bbc17702f236b461a8bcb074232520bcca5d08222daa0bbc30306022d0c2088be8828f002412383df010e05e44d540bb810a02041238dd70fda047c82a85f703ee02ec14a40c580be13a40f78f67003a002404280810482091c1ef8087002e09dc06280ff05c2051c4d5817701da02ec0f28291036212e423281c31059051e7a782a505520f544ec8def052206b44d6864913e6018a062c05f09d207bc7b3801d0012090412383df010e06040a380c5052a434c05d81410bed031600e80090482091c1ef808704ee0a44209842904fe06840d380c508ea018a0a3c4e91ece3d3c1528def04fe0a440d3814683df00740e8c351001106f668f8a5d18c9042604285f704c604220dbc7910b3d05a618082e70749029613382c70bed017e00e808703a2060413b83df001209040408e471d86073402f8291013e02cc21580fb04fe068202fc18103a200740048081010a091c1ef8087002e194c2b78277014a0074004824703a20a54761864d09ae021412083df010e005c32a82771e9e1654131827f1bde017c2fb88a9036e04440bc8435106e0a144d6854302d213f481040a581f6068413f8593052a029421581bd02fa03820d0c009034234620e8c01d0012090412383df010e060413b86651c8e135c1a78ec303920734217827f03de0a447ec90d31fea39b4372814f105a11a423281d083df09dc00e808703020f7c0048e47039a10bc13f82470482)))) (q (q (ReplayFast.packedGroup 6 0x23d44d4816b070210140cc86a90a0e067436a86b4809b3c2432b834f014e199c3e48f070392076c2a3856b052a08ec026811905560f8c77787b1077e006c2ac808f00c6019e03389ac809b151c2d3881b018a09ec3cf85150112013405f892f01e703ec3d64089935a23d415e8e8f015a24bc04480f3020712bc4dd40f3806a2d3455082b917b6429427f8784818b206c25380c501e6068c3d680fb16de2d3c28c892e81f71e640d1876901e2040c57e40f3937226b447a89bb0e2e26a2062c0bf0809029e78884bf023502362d685a70792134203fc4bf01f2023a012c01d0a8e00941f18f091dde1fc438f402f86ae00bc0794025811a0a3c00e856b02820d6407d829308d611d42a3856504ee005c2d685a7088a0f240128f071e12072404b8e5b19320d8c1fe845d02fe051c0628aa100fe33fc1758d0e80ff0b0c03f809d827e2caa03fc0a700fe02742e982991321051e4d687cb1dfa2a8440e8423017a03c427c811d16ed009614985650ad6096c15884d10049023600e854704a602341f18ef51d0d023600e854704a6095c07d829108d611d413b85ad0b4e11146f781471e0e072424f808d0f5e01a619c80690fb5023643e88f503260a34046827d1df9051e00e85ad1bb5051619b8efd0119050e3c783348283195c00e413f81e22ef2096c86910f621d438e8878825719fc006807a824f36cc59e8ca107b636fa076c56301d9047601a899a813f3edc04f41099e3a20e2072c0e51e5903de2e8837a81eb198c2ad40ef8cce1182076c1f30ee1038e0e487fc81c3001c0a940df806a1a12052c0a518b503661508307071616f41c440c78cca0912035c06b0d5e0a0205ec65f178d028e00380a2814b341c1458b8e80530f3c014409780264182026c1b5017e068a021c00710c625b2017c0f701ea2bd2014c3cd04ad007604b8479003a01342e6802f008615dc00b814b0292050c2358475019622a405e80630efa029416e85770c4600a205ec043003a15dc04b84750fa20524065804d0b9a39ac3b3402980523182052c27f01c21b3a017c3c9003a013404b844d005e15dc021900706121cd44ac84c91121025e00e804d0a9202f402184d90fb215dc00b80970a1e393457b857511d2181c2aa80c707c619941a580a50c75031e41e88d8812f007426c8577002e025c28686070cca164204bc043003a01342a480bd0aee031c332834b1bb60e3c00480cb039a0f8c6ee8449012e226c03b82a8812f025c3b140c780860c7c00e804d017a13643ec8577089a0364332834b1bb617e406385970e6903662268043063e007402680bd0fb215dc332834b01b2376c7118027113625cc3e388e081bb1f145aa40d99f86032c78982da818f0d8432c40b38c5a0682048c0910341025604a8972814b18dc3198492812317bc686404d803a010c63785768087007402680430a9200bc05e83530aee3b043f8801709b2199406387d908ea02443e880a520aa0e3c0e5833f016608d205ec01d01a5010e00e8577005e013405e9007002e136433280c708ea22a404889b1102e282c1c781cd13560aa415382411f92236402140c78a1a11fc42540bd803a0134781802f0fb215dc23a88a90cca1f444d880bd07be1f8c1c788a300420734380827e817b00740268f030fb200bc23a85770fa24154634834f0122199440b8a0b0fe211e426c80a504a608e4059c89107923d2a052c44d1c25028e6338d1305162e7204bc55d17290136051893b003a15dc33280a30a923b2401780cb01fe01341a981ad065615d427b850d012e10640048f4f1b86112444d82bb104617141e483ab037e1bf4335904d20322c32051c01d0aee199426c87d9016600742bb866509b2005c051850d0c0e1642051c01d01460294003896a814b00742bb802f014602944d582e11372032c26c87d90bf202f406382d70256120c47a896b10fa26dc4d189b3096e20540558661070617c42628fc9136a15f45c98b97091e08b2063caa3107639ac43740bd804e25aa052c01d014a15da051c01d0aee199426c87d9014602ce2878575102e17e4052c6652119028e00e85770cca13643ec80ff009a0d3c16b82d50042049c30a8e6d0aae09c42fc86590b2e025e2268180812b219c21d897e80d71a4c1404069907e05a43b9402f9e0a007600e802f00d2017c0768351069607940358e8305220c7c6ed8ec30c9213a46ef82db08e204fa035c01d00d203b4035805e805f0074034805f01da00bc149806b88e206d2017c01d005e01a402f850d0ae2155c86f80ed07ea062413b829500d603fc1708471023a119c05e80d9007a3e7436286990276045c08a8d5a80d701a402f802f0a1a15c42ab801d0aa6377c0f280ed09d2101c0e98471036101a6733801c809b013406f80690b0a2f9a034c2f705ea2fc2026c26d105631f41818be4805f3b0c00ec06900d61cf4274802f0a1e013472a903d003a0e240e680190e690136035802f0a1e01a400b804d0696038c39a404d805e01ac2878389039a1cf4274801900d21cd2017c06900d613a401780a500be14341fa857121be154c2ab82951fea01340638141012e0254367836904fe028a052c02f00d201ac274873d12761cd41c481cd04ee09840c588a112a60d240be88ad12860dbc472402f80d613a400b80a500be03b41a5850d063e15c42a98557052a) (q (ReplayFast.packedGroup 6 0xe40078ec31e0e07344d8903507f2032c4a2826b00f3001c493406980de198c01c800f07c616bc2c580791d8601a203cc0cf00221c7a037c071001e3b2403785a91bb6121406585570ecd01c603785a90a7e003c24290670696075a037c00f20ce00e4333800f002e3bbc6ed810d0b16143c034c0cb06ca15cc4934067801e15da031c52f0c5500e6007803901963c1401c800f07d100e601c80630cca0e3c00e81cd001e1f64285800f002e136447483eb11b1018e21983dd079200e422285a700c615a42b18663001e005c78381cd00d2019c1a980f504b60a241178225101617cc1379039004e3bf4490406780d210cc1ee83c9007211142d380631d86019c05282dd0aba0372034c00700cf003c49340639d8615a40078017019e3b241838e430022004c16e831506962a8c783901f20ae0734725877f018e129c25b846500c6019c49088dd127e24b4070885880cf267469687ab180e13e4032855d215101965c98b9117162e5c5bd85170731018e0038921123a247c491871d124900e600785771e12003c49380070aba0dfc5c6402f810606f447080b90342145c20f8c5b09fa1fec0ff40298ee63bf452e811301e201e200dcc611a1a0bfc604400f8036401c007801b0ada018a00dc029001e006c01c4029801e019400d850b08ee11a42398067005e08140148277002e1cf47d680d70c1222947338024805f019c007847b08ee0b74032801b04ee00bc149829100121cf4290844904f22ba43d988b1086a057c293402f801e11cc356800900ce11a400d850b002e1cf47d68609004a00bc42d4067801e019400d850b21be083c1724065801e006c031c47700bd015632e86268037006c32b404d8f5a013420a80f10f8501365788bbf16de00ae27d811c803700ac007850b20f23d9c00d804d0aca11dc239854705563c1c78486671dde07243e488c91c560d9c1fc802507ce019c687404d8056003c2d685a7055900ae1a8801b801e006c0268f09005501362d485a5076d00ae004801b001e142c7b385bf09be005c23b835300c63edc034401b801e005c00d853f0b5216942e0879e80370024784801a804b064c48389170952244200dc00f06160c5428580171e0e199c0e4801b0bc6043200dc565001e111400d82dd04ee11dc2348473093e216c4a2864f10420a340128291102229743dd402584fa013200dce330ebd003e007856d0039003e00e8657001e0744012400f804a003c14780d9003a003c2b280250416021478381db10b62514251801a80433bf421180bd09f214dc01f90588037238c4a089550e2e254a007c025003a005c032800f0a7e16a42d285f50f3d003e0128065063e00742b58017001e0b243a88f091dde11141e9806e801f02040128065063e0c8416e801d0ad609dc00b80851e0e0d2c33381c9039607347d7801b08e20ebc1e183d3206a3bbc155810d0b1a0b2c25086cd207201c44a283650056193c59e807f1b6a30f465081a701161bcc09883970062003a00dc01d0cce02140128065063e15ac00b80211dde018c086858d00363edc02a4021810a0074012806506420d2c16884bf091201b418f8faf0cce02042cd82770b4e1b9408880211fea370c7f1829710b6251447180ad11c21b741598b6516d61b643968426810b3c2400e4081804a01941a8832080ff36fc61e8dbd1942370427c86da80df061414d4065804a00742b2856b04ee005c23c8f070cae3c241a8866703920734184847508d61e4c032853f0b560f343c7879f206a38ac037829106ca04f2037c1b312890196012801d0cae0c242b580170f263c1c0e681c906960d4478482dd1dde1114036827700ca0a447db84eb0efe127c4a2864f051a20844088a5d18c6312c08e8ca880cb09dc14a8def093e216c4a2864f0289013677e88c6804b00740128f07039a013403284791caa0f0c81a893b06ca0aea032c04d002e00742b58565004a195c1a9825b1e0e07340e581c90cce3c24004806505223edc7fa8e4b00c63b2c2d2814280cb15ac2b2825b1e12002403280690a7e1694401879f088612fc07740698cce0f8c777810d00c61634008801b00de085c0b88fe280cb3c1c0e681c90cce3c2400485650ad611d482080970fe2018c29f83cd0b4a1e3c4018443206a1ca41f881b300d226b2031c3e30e3e3bba026c017003a15ac2b280250cae0d4c12d8f090b560234026829321a614aa026c017003a15ac2b280250cae0d4c12d8f070b5602341e9844503923c2413b804d0a560a3c10b82a100260ff449d8945017e126c260404d801211d4820846b012e0ff424f806910fa1f2c0a24025803a15ac2cd8277002e151c012808107b202141ef83cf0cae3c243338eef048e09043e48589119201b40d080b9037a3fbc3ac866b009a0a44869809f012601fc1f3404d8a2e09dc14a88e11bde107c68b905b1965009600e8547004a11c423c83d30cae3c243338eef0f921634464804d057a05e43458850809b0a4c7db8416804b00742a380250cae3c241a786670f920134148828f1bde030c2d3806300ca03fc3d0800b1035019613b88f500ca058452e8773135901960058405135a01943f987ac80c705fc00587a110f9013600e86670f92080c32b8f07039a076c1a78f09004a151c00b8e4b014e05fc02680a905263edc7fa8417080203fc4d688f50206) (ReplayFast.packedGroup 6 0x61a038cf1d0ae900ae1a8802b0016003c726402b9e3a00ac7418070817f00f42c78e0102561b1205ec7b700bb3c7402e40bb85fa3a2a05ccf1d00ba0a5205ac5871e3a002c007835e80bb3c6402e857680bf017c7c2405d9f0a3c642ab805d0ae1024604885488167003c0438ebe815714347ff40a79d660d4474140a5821e003a047c069011d018e78e80a508ee11c41e986630a8e018a052c00b0cad015614980cb00aa0c4c7334097848e399a02ac0a5034a0a4c1088049012e067c02a81d902b6032202ac29303aa0152052c2930195025e1a78e67012e32641a7889f0fb9028e4aa84a9128902860178256813b15543eb40758aa601d2038c3d300e1024e8098fef20320ee420e8fd680d33c74007406180d2017a008c7f100c2004407181a51009024678e83d70015023e78e83e8811b005c266408b878610a2044c5ab1415020e2dc8115014101fe2aa86b280e73b4c038c009021d01be02f857680db0bc485640699e3a002a032c56d00bd01361e9800a807319641998830805f00bc78e8f811e3a0482017c02f00721bbc0f3821500990176286805e80a734d46308b1912c2348a026cf1d1e32058a021c4a7036900e6118810f005f0f4c016cf1d0057017c7c04021804200a66df8b3d1b662584650402785fa3f52012c4ff0ce100864d681a9136d005602582168027211c483400b80160f3c00980250072002c123800f002a00842ef80270a16005c26c902507d602ec04840278072002c23d85df0c6a17a4285800f00ee001c1238241204a15d404a82a5036e010c1a782d5029d008600e8015802600e4005824d004a091c120800f002e166c15585230cc6158c2b485df120a009c31d84bd08ea032c05980210029009e01c800b049a005c29182ab0bbe218443582dd0ad2003c2b189050cc6166c12382410c7612f40658027005d00960078577001e0094044807e804b02240098024804301b4411802101064162013c0a5004e21143e284cb18ba310c5aa854301b5009600790670072002c123824d00da166c1e78241069e199c7778ddb0f92232406580b3002a05d442083ab0dfe19b4010847508d6375c0124021837e3fbc2e24015819623d44b580a5004e1f142658c5d18862d5462f854301560332009c3df0017003c01c800b0026022415f834f0bbe13642fc837480270074005c0890072002c33187c90a8e166c007801304a63a1c1f180ed0b4e08ac76180cb002a1f4440d8021000e00a404b9057004d00a612986630b4e08ac07687d11036166c0378068804325ac433806f08d6214c0148972802b3b0c33186230b3611d431984b70f7a0e3c81c83a9039216c42e58e7300de25ac4d488f5000e028c0528373133a03da009c0890072002c33187c90ad2151c007868d0022004c2d38ef0802700e400586630f92022400785690d1a004c80f802d002a005c2a3823b00e2086478185630b3616bc144843307923b0c2008aa30426209c03280ef07521454010802b1dfa0af4483402b800e219c4b5805d009a02344b9800700561ee402982e91691017604e805d016a0ba40788b228043022c0108efd00e6023c6078b9d031e241a047c08f18060bc467d408f8d0a042c5a74073981633fc1788d388043001c4338021011a25cc003802b00e6059402984f905e216e45fd80e7185d00ae20484150ffe00ac5e8408d92e60d6c204841516e5008602e8aa1017a0bc401086851ac1022e47a896b10fa001c0558efd171e1a145cd4065894e11cc23284b700ca023c003808b011a219c28c851b169e03c459c408f834623cc4b9836d06f223fa046c0070116023449780f310cd0236003808d011e059404982e90c32359406f8b2481272c040158c40811f21941b7884e811b0bac1818c1315f600ac60c408b800e219c57c808b17ea0bc465c408b85d60c0c5f94065811601944778877130e03844d34065800e34b43d5899d025a02bc27c80648117259c4b2895712d21c744b1408986a200e2038c6510ca606ac1554055819601242a7400b80aa00e433387c9001e419c1a88f67069e3f7c2a380170bf2205c27a850f04a63a1c1f1800b1bae11ac23a8071004b009419c40718cce003c01c87c900aa0d444b5887d1e120094065868911e9002e3338fdf20ce0d3c2fc85a70cb2005c40b84f50a1e094c743835100e2002c034cf0901960af447a400b8e5621f44b58f09019623d400580ab080a2e3202ac039001e01a41a78351000e151c03b8eef12d60f244c186670f92419c7ef83410bf21964302807108d611d44c085d300aa0096333838f1e12072404b802507f6127a038c25320ce0d447b38667069e166c037836120c63c24053406f80da1a7c42a81f901d204d202ac65d00aa1e1c3ba860102523762034c039001e199c833834f1fbe143c0eb857880c70aac31d4039801201c4034800f00c601c423d803907c601c403786350c6201a40078ec3071e1ec40e686390bbe1d0444d80cb11e1020663086130c8501c6034801c80df019c034c039002e01a4285806f0b1a16943a885c300120f8c040833100e20d4a040c06900de003c2a8850b002e179c2bc40718caa0cfc0ac871e80df01a401c800f002e01c4037807f8a16419c2f5407180d200e403886630bc216bc29f83a880df198c2d7853f01ea0d4a034c00900de01a42d283cd0ac6))) (q (q (ReplayFast.packedGroup 6 0x2994281804107be287202fc00500ba2a2c0098293012d0176234800080870004002803b88d213c2002c05b000a000401d847b148d00ee70c872f0e16001437480b90131001600286fd0cd600ea002c4c3098a010c2298451000a133c1d540438e5e1c2c01dcab1007602e402f83dd0dcd00ee1ef83e10da5004e26289e900ba00ec058807f0026010c044800080870174021840b00d6292c0c68aa6807700ec00984c7121a023c2238850811f01fc00080eb016600ec263890d088a004a03fc03b0026017403f8f1d088a131c48689e5015a223203fc08f04ee131c03f89e5011e09dc03f801300ba00ec22384d480ff000403f80ae811f004c04784470405023e01d805d001e1ee44b9403b80d606d401d84c7098627d406d808f0976004c02e80a10001023e00984c7098627d40bd806b00ba06bc04740db8986131c4fa89e5097202be021805d0816105456740a18aaa02bc7d2403b8002004c22284470165004e01d80130002120437c401380860e8c05080128077000406d84f108da0174021803b0746130c05086b9031e12cc3a48703074d036e02e80430002142c06d86390026102c2e38fad0aaa3c7400781de81b7010c70c87310e8e0e8c02e84c30142397c35c40b38c72019a047c0af0899010e047805d098a010c4878203088e27a4056888e8087023c02184c3098a27f410184bb088e11140334043816601ac0218aba81670f4c047c05b0dd1022628580db0f5101ae23d800080bf2ac405c8a2080bb000402e847b14490176000805d0e6638642348a3a80bb1b0c02e8a2b00b628cc28180071179017600084691476386439887470e6e1a6c08b805d147a016c519803f0986289c5188191096a04ec31182e9199228b202ec4730001016e23b800080470f24559401f87922b12000c05b011e017c07380dd09fe037c00f800100760f4405783f3159a1554714857515be143c53283c915862ac4335831a8003131c2628a3b07e629a400080350e5e284438583cb076a28d200fc05b011e017c07380dd0046037c27f84c500ba002c51783dd07920f7c51f8a35003e284202ec4c7088e038c4bb402380b6017c07380dd011e037c27f84c7098603842aa80af0aee15d4311850f0166008c02e844713ea25dc24a806a804715541ef83c9011213140058023092a2b8c5628a1f003e2a7a057c4c71e3a036c22289e5015e2232070c05b01ce037427f83d1011e017c06f80e901c2036a074c05b01ce037427f83d10076017c2bb8aa7030e1bf438386d10d8e1a3c530850f0aea40942a58a750506097c761835511ce2a4c0c6846e81bf180c01d83f309e213fc1e885c70aaa03a406f86d281d3282c242853f0cc60ea42d285c881bf037c311846501661ae2073c05b09860f4c1eb83c30da60dac558870f0e6611e437c843f08ce13c206ec6e900b6131c26283dd07920f7c55e8ab3142e13e400f8a99009a00bc06e401380261bb2071c007145503860038a8481bf155407086b90af2143c31086ed01be1b0c82e40df8e6629a406f40e1816618940b340b389861c3420a84b080bf017c04780b281bf119427840d989fe061c3cb86ff09a61d6a050c6030d721054374409987be285a02fc00f1e3a017a047c08f001e023c14984c70132041406c80a101bb111c4a540d987ba0266047829304ee026402d86910c42059c18080d90da6021c28286e7006607ec35e870907de03742e340d9811e0a4c310805b02ce0c0404c869104ee168435e86c50d861c24396874b0ec20fbc2e385551f723c4418084c314d213c47d8845b0d72189425a84910f1a06442ff86a70df21a841849054811f023c2bb8f190c2d026602d80d900ba0a4404c866f017a09cc5408a5700920a1c52240d98522025e00384c512f5016e270805b07be288a02dc4e1012e037c57380d914d62ac438986c700b6408a06fc3dd09c103662708a91000e036406dc4c71e3a1114007897681b3143c06c800f01b603762aa810881b70a4c5208a9100262b4c205840d157e11c457240d99522001c28784c700ee15d42aa80d90f7e25da06cca91000e15dc0098ec301961ee452040238c8a130c0dd81c50c7a27ac4be88930046281205cc4c7098a1d7204bc3c91591016e0038a908083001c02084c7098a016c0ff871107690236043802f1f0901a66ba8dc1024e17fc6df401381b6251400987e704c2003c78c8f87011a025c4f88f19017201a406e89bf01b2275a06ec0dd138a3d6c87240dd8372270a05cc8fb121223fc0dc890a811b003c0468944812f003c0098f87135901a63b688b28027025c034877d0ada01a4009894880d3004c04b800700d2018c4ba406980d2025a009c09701723c2448389ef0cba3c7400980dd118503660dc81c111fd02e604b8945039e26b204bc9ed1326025c157888a812f036c06c80df011b030404680970171037e06f890681b3037c00480d9011a237206fc945118627bc4f6866103ba3df478c89f1135a037609985d306923f6c4f440db800e25ca06cc77d0182237206bc02b1ca9031e12480c6819f021c1e3800a819b34d46828d37004e3022064cd350a2e348a05fc305017d02ee0af80ba818f00ac6fa40659caa019476440c58606189447c4025807e009202bc16b1f421ac4537878903da015c0e340c389fe04542dc9008805b00b40054025804a) (ReplayFast.packedGroup 6 0x7e0048b191a6a1ddc68c847908e2007a013c53d1a0a14240278e3d1eda08fc67e81511969006e69b8d1909fe103c0bb8eaa802311ec604802b0a220054047809680170f3403f8b188013002c0088009048e31841ec8d1900361f1200fc01f1a6500461ec8d050016302468c83e11a6a004467e80271a6e17fc02140279a0a002c604801107c234640148d35004e346401f8082804f1444023821720e200f2008c00b18120f8468c8029002234dc835830f00e1004668c800b18120f8469a803f0106009a005c0870f460f8469a83d90016002402e8247196a34141108cfd061a0042005c3e107b2346400580299a0a0164682806500523b0c27385770182003a014c06500920e8c02a8009206e011423583cf08ea0f9c2aa802880cb0e8c02a8475081d012668283a300b234d4032804907c5019658c8d05196a144c3bb405998c227241798d0c8093095c19883a300aa016420783e700923f6405e8e2280b30e8c23a80559a0a1adc32140038f46016469a853d1a0a00d40c386fd0e0e1b8c340807b00060c941a1834719fa1e5c18685b1218d000e0018d34804b32d468c8b19006a0c8c0c386fd0dc6000e0cd83cd1a45000668c8b19006a14c41c98a8707c61ddc02a86fd0e0e1c0c370869b0ec2000c60480990ba201bc253806519fa1d3c08a85b905e2010c3f4806d018600942fe815d03ba0002032c7770e0e1a0437e872d0dc60d0401a8393056e23dc04f8cb51a6207ac0328059043e045c21f84550c3619a403d80d103c205ba037c53107c6015468c8b190eee1bf439680031812026438386810dc60d0401a8d3300de0adc47b809f196a34c40328059043e10fc22a861b00f6034424681e1032901be6998c091a3233f42dc82f100de009204fc02b1c4223dc19190151969026669b84731a1a34cc01581911d66025a039c1911a19000e3d180550056013c2358d311a322c643bb87030ec213ec2db84751a6601bc2ed800320be33f41758d0c80070154761800280ab346458c80351a0a1ddc383869b0d020154604815f00f601cc29d40559a0a2c6468c80350f4617fc06c82f71a19004668c80271812047c0f88d051cb611ac23a8d311a6616dc03785d50ede1c143868b9500aa004405b4027804e3412041cd190106302416e87c518c200ac68280991a6e0c3c67e81151ff22c64004805d007b00f465a40998bfe0362041c2dd1a3213ec1d587c50e0631843b0830d063233f469b85b90056176468240658cea1dda01bc0971a6e2e5401b802b025e34cc0928d0d036a18940628065049234d427c8083209633f4698834f1c41025e239812f036a11dc2078906811f2e540c68d0c81133464630808581aa1f1203ecd371a620f8468c807d010a0a1c63040859a3214240158249002a2e5440f87070d3640a4686407d9a3234c408b8b190176341202bccfd05c60d0458c803102be015c12b8c6100fa34641ce86c50cfe0f3403fcfd71a4501f61a0902d00af00f465a823f00ae2c640af803119fa0b8c08a81390d2a19e47e683c31a45015e69a8b1919fa0b8c08a8ff91a3100f667e82e3022a0c9401e8b190062057c02c80570cee01ea01eccfd064a045403e8c61007a401469b8477064a0b8c68c839d00fe1af203ec24b1a6a33f403e82211a6d01f629883410436095467e832508ee34643fb807c80ff1b8c0cd807d879e348a038c24b048e01c2039c2f51a1901c609780cd200e3322037c6251a1901760438e808007000c78e808700e60084037404b80960172009c013172901ae00780aa80d3003c04e88d50851007e6988d3718c2007c6044029813e38b40048105005201f407c405f9812341469a8b191a6e106c698402f9e3a008423b83d707861434795847100be3c642b884ed07ea0f4c233838d04ee0a4c0b983ed00e225c4034402188e20f4c010806b07861bbc23380298942127c329809b07660fea010c3d308e20084035802f01ae0f5c1e181f505ba3c640388f1d01d625c4014402187a601ac23b802f01ae0f5c1e1847908e23c6403881f5005e3c744b89085004101c6051894e80d7016c23b8084804303ac78e81f50041001639f8004807300e431a801c80cf3b0c033405f9e3a3c64274405b801e032a02bc6e30dc23fec7b240438b720bc438d404198122c6469b8d351a46057c01884f91ce100ee2198eee804713e405f401f807a163c36286990d7a1cb4182847d087e12b47034013831e3022000c00100ad0036000822c800b00043aa400388f2002a000c001079a000400283dd06d50006002801306d600041e98ab280030004234800500262b1c02f800d0006297a009c01307860f24374401380be00041e486d300261be4020803a8027017c1e486d3001a18842358002801b0014006805b00461ba2006c00108e6017c035804300260014038800d003d01c635081670d721be427d8070801b017c02184fb0026001400683c914922a9454d807182be0bd40c8878080870014021405f800a017c50c83c90dcd017e00283cf07be0daa02ec55500e21b22009c0a70025010e56383c90da5010679f8776801b004c024800100aa3f8418c81070202030440c400389f600d41d586ff0cda1bf439680130152000c32284c30376071431e84c502462a2c2298451001a134c7f380fd0a6d0016021805b000a017455c8a8b00be)) (q (ReplayFast.packedGroup 5 0x24007800b013a14340038017000609fc2bb84d911aa01d403480e5085a0f14067803904a5000e0048011001e00b41e9800280230024007809100260044016800908660d942c58ec300d6022a009c0110012019a008c009005a016c28680d7001e0044009858b06c9004e004800f005a035c286805b007600463e98094800f0f4c0164005800e0014860897e801b003c004cf851e323ca4043806107a60022005c02b00a10026017810e800b15dc332807713b2001403c8243001201dc00e804d1ddd0026332807900ee1704285838f13b207341138018800b023403c400380f2000600184650006119c00280111812002c0048b191a32000469a8509047e092465a8d0502be3e5c20783e70526012a002c003004a006c0088c0918c2163c35f866d0d7a19ac280830500122c640188003089e2a1c0098d2307ae34d4006802317d60ee480c8fef0b6a16cc2fe8f8b0afe0012009c3c3003500360048b191a6a31843a286bf0cda1b1433f86bd0cd613f401981e90006113c5438d230192014c1ca901320323fbc35d80930bf617f42c1854d0019002e0058c09002311ac001400b80122c64005815f1a0a0044009802b018e142400a80a48027004463083d7010a3462008c12f000634d4004846908ce0004040400b803e1a5c0058c61025e00443098137000611940398d328017000c2348009163200c469b812f0042004c38386810002002c69a40219a6e00241e180d707ae341469a85ff0081007e00f8003004200962348d3680433184361858e803f1c0c33e8009163200c40088d3700260f0c06b8d231f9a3412009c1871a31004623480038012000c69b801100262c6423d8c091a0a057c450401380122c640018d3708f630240088d0502be11dc00980011a6a3464239823f00ae32d41878f971d66103a008c009000634dc23b8013000234d412480108027000c69b847b08ee022460440038026000c630801f08f2163c604401f8006006e2e8816d0c85000e69885b70ba2002458c801f1a32000401a84ff1a6a01f460484750a7a34cc6828003003634341f386251d55000e00480011a6a346458c82dd0fca32d401280028037174468682f70036026c360401f87ae002458c8479181200c42388d331a6234d427c906f1a19004e2e88009003e009c23c847107ae017c0108d331812004c01b4027803e1b1438286bd0dc21744698800916323464000803509fe0eb469a807d181211d40138293081d007e36187610d8a1c142e88d3118c2007c014807d181211d4699843d1a1900a62808009163200cc36187610d8a1a6435e872d1a6216dc2e8847908e230243098fed1a65) (ReplayFast.packedGroup 1 0x3001a000406940038cae00060018001000a001c05a8f5c800b0004031800280030024007800700160014000400b805a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24518 : (runProg 6 (evenMask 217) (s24518,get4 s24518 0) p24518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h20 h48 h88 h94 h96 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s24518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4404,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z888 u20 20),(R (R (R (R Z5858 u48 48) u107 107) u112 112) u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1923,(R (R Z7084 u88 88) u94 94),Z1923,Z1923⟩,(R Z3094 u44 44)⟩,⟨⟨(R u100 Z177 100),(R (R Z4834 u48 48) u112 112),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1082,(R Z6363 u88 88),Z1082,Z1082⟩,⟨(R u106 Z2181 106),(R Z7239 u94 94),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3359⟩,⟨⟨Z383,(R (R Z5134 u48 48) u112 112),Z383,Z383⟩,⟨Z1306,Z6747,Z1306,Z1306⟩,⟨(R u49 Z2550 49),(R Z7498 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3635⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5413 u48 48) u112 112) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6936,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2815 63),(R Z7694 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4616 u102 102) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z941 u20 20),Z6019,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2006,Z7114,Z2006,Z2006⟩,Z3175⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z4933 u20 20) u48 48) u76 76) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1174,Z6491,Z1174,Z1174⟩,⟨Z2344,Z7274,Z2344,Z2344⟩,Z3434⟩,⟨⟨(R u65 Z441 65),(R (R Z5199 u20 20) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1340 u94 94),Z6811,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u113 Z2623 113),(R Z7530 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3686⟩,⟨⟨Z704,(R Z5506 u124 124),Z704,Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6961,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2881 u54 54),Z7745,(R Z2881 u54 54),(R Z2881 u54 54)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4736 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1004,Z6099,Z1004,Z1004⟩,⟨(R Z2053 u36 36),Z7171,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u63 Z3239 63)⟩,⟨⟨Z287,(R (R (R Z4998 u48 48) u76 76) u112 112),Z287,Z287⟩,⟨Z1262,Z6575,Z1262,Z1262⟩,⟨Z2401,(R Z7349 u94 94),Z2401,Z2401⟩,Z3491⟩,⟨⟨(R u106 Z492 106),(R (R (R Z5254 u20 20) u48 48) u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1394,Z6880,Z1394,Z1394⟩,⟨(R u100 Z2683 100),Z7577,(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3735⟩,⟨⟨(R u15 Z734 15),(R (R Z5594 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1845 100),(R Z6991 u94 94),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2943 113),Z7829,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4173 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4783 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1051,Z6203,Z1051,Z1051⟩,⟨Z2128,(R Z7208 u88 88),Z2128,Z2128⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z341 79),(R Z5068 u20 20),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1290,Z6671,Z1290,Z1290⟩,⟨(R u113 Z2529 113),(R Z7412 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3553⟩,⟨⟨Z586,Z5326,Z586,Z586⟩,⟨Z1491,Z6909,Z1491,Z1491⟩,⟨(R u113 Z2745 113),Z7627,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3823⟩,⟨⟨(R u15 Z763 15),(R (R Z5704 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z7039 u88 88),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z2998,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4420,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z903,(R (R Z5865 u48 48) u112 112),Z903,Z903⟩,⟨Z1929,(R Z7088 u88 88),Z1929,Z1929⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z188 u76 76),Z4846,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1090,(R Z6375 u88 88),Z1090,Z1090⟩,⟨Z2295,(R Z7245 u94 94),Z2295,Z2295⟩,Z3393⟩,⟨⟨(R Z400 u88 88),(R (R Z5163 u102 102) u124 124),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1317,Z6760,Z1317,Z1317⟩,⟨(R u113 Z2571 113),(R (R Z7513 u88 88) u94 94),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3642⟩,⟨⟨Z671,(R (R Z5427 u48 48) u112 112),Z671,Z671⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),Z6945,(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u127 Z2837 127),(R Z7708 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4680 u48 48) u107 107) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z6043,Z951,Z951⟩,⟨Z2024,(R Z7121 u94 94),Z2024,Z2024⟩,(R Z3199 u54 54)⟩,⟨⟨Z247,(R (R (R Z4948 u48 48) u76 76) u112 112),Z247,Z247⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z6507 u94 94),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2356,Z7287,Z2356,Z2356⟩,Z3452⟩,⟨⟨(R u65 Z450 65),(R Z5205 u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1366,(R Z6832 u94 94),Z1366,Z1366⟩,⟨(R u113 Z2634 113),(R Z7539 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3694⟩,⟨⟨Z712,(R (R Z5528 u48 48) u112 112),Z712,Z712⟩,⟨(R Z1735 u36 36),(R Z6971 u94 94),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u118 Z2896 118),Z7753,(R u118 Z2896 118),(R u118 Z2896 118)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1011,Z6135,Z1011,Z1011⟩,⟨Z2066,Z7181,Z2066,Z2066⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5032 u48 48) u76 76) u112 112),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1268,Z6599,Z1268,Z1268⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7363,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3498⟩,⟨⟨(R u106 Z504 106),(R (R Z5284 u20 20) u102 102),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1410,Z6891,Z1410,Z1410⟩,⟨(R Z2695 u124 124),(R Z7584 u94 94),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3746⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5639 u48 48) u107 107) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6998,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u113 Z2955 113),Z4178⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1058,Z6223,Z1058,Z1058⟩,⟨(R u108 (R u106 Z2165 106) 108),Z7215,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,Z3317⟩,⟨⟨Z349,(R Z5093 u102 102),Z349,Z349⟩,⟨Z1294,Z6713,Z1294,Z1294⟩,⟨(R u113 Z2534 113),(R Z7436 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3574⟩,⟨⟨(R u15 Z619 15),Z5335,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1497 u94 94) u95 95),Z6914,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u118 Z2790 118),(R Z7634 u94 94),(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3831⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z5803 u48 48) u102 102) u107 107) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1874,Z7043,Z1874,Z1874⟩,(R u106 Z3010 106),Z4284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4464 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z911,Z5955,Z911,Z911⟩,⟨Z1937,(R Z7096 u94 94),Z1937,Z1937⟩,(R u127 Z3152 127)⟩,⟨⟨(R u1 Z212 1),(R Z4891 u107 107),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u118 Z1112 118),(R Z6399 u88 88),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2318,Z7253,Z2318,Z2318⟩,Z3399⟩,⟨⟨Z406,(R (R Z5183 u48 48) u112 112),Z406,Z406⟩,⟨Z1324,Z6778,Z1324,Z1324⟩,⟨(R u113 Z2576 113),(R (R Z7519 u88 88) u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3649⟩,⟨⟨Z690,Z5453,Z690,Z690⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z6950 u88 88),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u127 Z2847 127),(R Z7717 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4712 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z964,(R Z6059 u94 94),Z964,Z964⟩,⟨Z2029,Z7130,Z2029,Z2029⟩,(R u118 Z3208 118)⟩,⟨⟨Z267,(R (R Z4964 u76 76) u124 124),Z267,Z267⟩,⟨Z1198,(R Z6531 u94 94),Z1198,Z1198⟩,⟨(R (R Z2369 u42 42) u48 48),(R (R Z7309 u88 88) u94 94),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,Z3458⟩,⟨⟨Z460,(R (R (R Z5218 u20 20) u48 48) u112 112),Z460,Z460⟩,⟨Z1375,Z6840,Z1375,Z1375⟩,⟨Z2647,(R Z7546 u88 88),Z2647,Z2647⟩,Z3701⟩,⟨⟨(R Z720 u94 94),(R (R Z5562 u48 48) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1765,Z6981,Z1765,Z1765⟩,⟨Z2912,Z7767,Z2912,Z2912⟩,(R Z4122 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4764 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1018 u88 88),Z6155,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2104 u42 42),(R Z7191 u94 94),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z308 15),(R (R (R (R Z5052 u48 48) u76 76) u112 112) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,Z6619,Z1280,Z1280⟩,⟨(R u49 Z2514 49),Z7394,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3517⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5307 u20 20) u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1431 96),Z6901,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7590,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3765⟩,⟨⟨(R u79 Z747 79),(R (R Z5649 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1854 100),Z7013,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2965,(R Z4208 u20 20)⟩⟩,⟨⟨⟨Z139,(R Z4811 u124 124),Z139,Z139⟩,⟨Z1072,(R Z6295 u88 88),Z1072,Z1072⟩,⟨(R u108 (R u106 Z2173 106) 108),Z7220,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,Z3324⟩,⟨⟨Z365,Z5107,Z365,Z365⟩,⟨Z1298,(R Z6720 u94 94),Z1298,Z1298⟩,⟨(R u113 Z2538 113),(R Z7443 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3589⟩,⟨⟨(R u15 Z634 15),(R (R Z5359 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1507,Z6922,Z1507,Z1507⟩,⟨(R u118 (R Z2800 u102 102) 118),Z7645,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5813 u48 48) u102 102) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1896,Z7052,Z1896,Z1896⟩,(R u63 Z3025 63),(R Z4306 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4502,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,Z5995,Z915,Z915⟩,⟨Z1977,Z7104,Z1977,Z1977⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z226 65),(R (R Z4900 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1130,Z6455,Z1130,Z1130⟩,⟨Z2330,Z7264,Z2330,Z2330⟩,Z3418⟩,⟨⟨(R u1 Z426 1),(R Z5190 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1334,(R Z6799 u88 88),Z1334,Z1334⟩,⟨(R u49 Z2598 49),(R Z7524 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3674⟩,⟨⟨Z695,(R (R Z5499 u48 48) u112 112),Z695,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6955 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2855,Z7734,Z2855,Z2855⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4722 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z6075,Z969,Z969⟩,⟨Z2040,Z7145,Z2040,Z2040⟩,(R u118 Z3220 118)⟩,⟨⟨Z276,(R (R Z4982 u76 76) u102 102),Z276,Z276⟩,⟨Z1236,Z6547,Z1236,Z1236⟩,⟨(R u106 Z2381 106),(R Z7321 u94 94),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3465⟩,⟨⟨(R Z483 u42 42),(R Z5223 u20 20),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1389 u95 95),Z6853,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7563 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3716⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5582 u48 48) u112 112) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1789 u36 36),(R Z6985 u94 94),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2921 49),Z7802,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4775 u20 20) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R Z6189 u94 94),Z1023,Z1023⟩,⟨Z2109,(R (R Z7204 u88 88) u94 94),Z2109,Z2109⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u79 Z331 79),(R Z5058 u20 20),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1286,Z6643,Z1286,Z1286⟩,⟨(R u113 Z2525 113),(R Z7403 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3545⟩,⟨⟨(R u79 Z555 79),(R Z5318 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1466,Z6905,Z1466,Z1466⟩,⟨(R u113 Z2738 113),Z7611,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3793⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R (R Z5694 u48 48) u107 107) u112 112),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z7021,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R Z2989 u42 42),(R (R (R Z4240 u20 20) u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4818,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1077,Z6327,Z1077,Z1077⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7227 u94 94),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3352⟩,⟨⟨Z374,Z5114,Z374,Z374⟩,⟨Z1302,Z6731,Z1302,Z1302⟩,⟨(R u49 Z2543 49),(R (R Z7490 u88 88) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3613⟩,⟨⟨(R u79 Z647 79),(R Z5395 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1517,Z6931,Z1517,Z1517⟩,⟨(R u118 (R Z2804 u102 102) 118),(R Z7688 u94 94),(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩,Z3863⟩,⟨⟨Z864,(R (R (R Z5833 u48 48) u112 112) u124 124),Z864,Z864⟩,⟨(R Z1918 u102 102),(R Z7071 u94 94),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R (R Z3068 u107 107) u124 124),Z4374⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4406 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z889,(R (R (R Z5859 u48 48) u107 107) u112 112),Z889,Z889⟩,⟨Z1925,(R Z7085 u88 88),Z1925,Z1925⟩,(R Z3096 u44 44)⟩,⟨⟨(R u100 Z180 100),Z4835,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1084,(R Z6367 u88 88),Z1084,Z1084⟩,⟨(R u106 Z2187 106),(R Z7240 u94 94),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3373⟩,⟨⟨Z390,(R Z5136 u124 124),Z390,Z390⟩,⟨Z1307,Z6751,Z1307,Z1307⟩,⟨(R u49 Z2551 49),(R Z7500 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3637⟩,⟨⟨(R u79 Z659 79),(R (R Z5414 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6939,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2820 63),(R Z7696 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4636 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z948,Z6027,Z948,Z948⟩,⟨Z2007,Z7117,Z2007,Z2007⟩,Z3177⟩,⟨⟨(R u65 Z238 65),(R (R Z4934 u20 20) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z6495 u94 94),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2345,Z7275,Z2345,Z2345⟩,Z3437⟩,⟨⟨(R u65 Z446 65),(R Z5200 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,Z6814,Z1341,Z1341⟩,⟨(R u113 Z2624 113),(R Z7532 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3689⟩,⟨⟨Z706,(R (R Z5517 u48 48) u112 112),Z706,Z706⟩,⟨Z1712,Z6967,Z1712,Z1712⟩,⟨(R Z2883 u54 54),Z7748,(R Z2883 u54 54),(R Z2883 u54 54)⟩,(R (R Z4056 u20 20) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4737 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,Z6103,Z1005,Z1005⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z7174 u88 88),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,(R u63 Z3242 63)⟩,⟨⟨Z290,(R (R (R (R Z5025 u48 48) u76 76) u102 102) u112 112),Z290,Z290⟩,⟨Z1264,Z6579,Z1264,Z1264⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7354,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3493⟩,⟨⟨(R u106 Z495 106),(R Z5257 u20 20),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1397,Z6884,Z1397,Z1397⟩,⟨(R u100 Z2685 100),(R Z7578 u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3737⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5621 u48 48) u102 102) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6993,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u113 Z2947 113),(R (R Z4174 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4785,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1052,Z6207,Z1052,Z1052⟩,⟨(R Z2135 u107 107),(R Z7211 u88 88),(R Z2135 u107 107),(R Z2135 u107 107)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5069 u20 20) u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1291,Z6691,Z1291,Z1291⟩,⟨(R u113 Z2530 113),(R Z7423 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3557⟩,⟨⟨(R Z588 u44 44),Z5328,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1494 u94 94) u95 95),Z6910,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u118 Z2781 118),Z7629,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3826⟩,⟨⟨(R u79 Z786 79),(R Z5707 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1867 100),Z7040,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u106 Z3001 106),Z4264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4436 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z905,(R (R (R Z5869 u48 48) u112 112) u124 124),Z905,Z905⟩,⟨Z1931,(R Z7091 u88 88),Z1931,Z1931⟩,(R u63 Z3140 63)⟩,⟨⟨Z194,(R (R (R Z4872 u48 48) u102 102) u112 112),Z194,Z194⟩,⟨Z1093,(R Z6379 u88 88),Z1093,Z1093⟩,⟨Z2300,(R Z7247 u94 94),Z2300,Z2300⟩,Z3394⟩,⟨⟨(R Z403 u88 88),(R Z5164 u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1318,Z6763,Z1318,Z1318⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z7514 u88 88) u94 94),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3644⟩,⟨⟨Z676,(R (R Z5439 u48 48) u112 112),Z676,Z676⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R Z6946 u88 88),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u127 Z2840 127),(R Z7711 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4696 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z952,(R Z6047 u88 88),Z952,Z952⟩,⟨Z2025,(R Z7125 u94 94),Z2025,Z2025⟩,Z3200⟩,⟨⟨Z261,(R Z4952 u76 76),Z261,Z261⟩,⟨Z1185,(R Z6511 u94 94),Z1185,Z1185⟩,⟨Z2357,Z7289,Z2357,Z2357⟩,Z3454⟩,⟨⟨(R u65 Z452 65),(R Z5208 u20 20),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,(R Z6835 u94 94),Z1369,Z1369⟩,⟨(R u113 Z2635 113),(R Z7542 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3696⟩,⟨⟨Z715,Z5529,Z715,Z715⟩,⟨(R (R Z1736 u36 36) u42 42),Z6972,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u118 Z2897 118),Z7755,(R u118 Z2897 118),(R u118 Z2897 118)⟩,(R (R (R Z4108 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4749 u76 76) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1012,Z6139,Z1012,Z1012⟩,⟨(R u100 Z2075 100),Z7184,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z297 u102 102),(R (R (R (R Z5043 u48 48) u76 76) u107 107) u112 112),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1271,Z6603,Z1271,Z1271⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7366,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3500⟩,⟨⟨(R u106 Z505 106),(R (R (R Z5288 u20 20) u48 48) u112 112),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u96 Z1421 96),Z6894,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2700,(R Z7585 u94 94),Z2700,Z2700⟩,Z3747⟩,⟨⟨(R u79 Z743 79),(R (R Z5643 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1851 100),Z7000,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u113 Z2956 113),Z4188⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4800,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,Z6231,Z1063,Z1063⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7216 u94 94),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3318⟩,⟨⟨Z353,(R (R Z5098 u48 48) u112 112),Z353,Z353⟩,⟨Z1295,Z6714,Z1295,Z1295⟩,⟨(R u113 Z2535 113),(R Z7437 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3575⟩,⟨⟨(R u15 Z621 15),(R (R Z5336 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1499 u95 95),Z6916,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u118 Z2792 118),(R Z7636 u94 94),(R u118 Z2792 118),(R u118 Z2792 118)⟩,Z3832⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5807 u48 48) u102 102) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1892,Z7044,Z1892,Z1892⟩,(R Z3013 u124 124),(R (R Z4297 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4468,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z912,Z5963,Z912,Z912⟩,⟨Z1939,Z7097,Z1939,Z1939⟩,(R u127 Z3153 127)⟩,⟨⟨(R u1 Z213 1),(R (R Z4894 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u118 Z1121 118),Z6419,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2319,Z7254,Z2319,Z2319⟩,Z3412⟩,⟨⟨(R u1 Z411 1),(R (R Z5187 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1328,(R Z6782 u94 94),Z1328,Z1328⟩,⟨(R u113 Z2577 113),(R (R Z7521 u88 88) u94 94),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3651⟩,⟨⟨Z691,(R (R (R Z5477 u48 48) u102 102) u112 112),Z691,Z691⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6951 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2849 127),(R Z7727 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4716 u48 48) u112 112) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z965,Z6063,Z965,Z965⟩,⟨Z2030,Z7133,Z2030,Z2030⟩,(R u118 Z3211 118)⟩,⟨⟨Z268,(R (R Z4970 u76 76) u102 102),Z268,Z268⟩,⟨(R (R Z1204 u20 20) u32 32),Z6535,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z7310 u88 88),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3460⟩,⟨⟨Z471,(R Z5219 u20 20),Z471,Z471⟩,⟨Z1376,Z6841,Z1376,Z1376⟩,⟨Z2652,(R Z7548 u88 88),Z2652,Z2652⟩,Z3703⟩,⟨⟨(R Z721 u94 94),(R (R (R Z5573 u48 48) u107 107) u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1786 u36 36),(R Z6982 u94 94),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2914 49),Z7778,(R u49 Z2914 49),(R u49 Z2914 49)⟩,(R Z4124 u20 20)⟩⟩,⟨⟨⟨Z87,(R Z4768 u20 20),Z87,Z87⟩,⟨(R Z1019 u88 88),Z6159,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2105 u42 42),Z7195,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1282,Z6627,Z1282,Z1282⟩,⟨(R u49 Z2515 49),(R Z7398 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3521⟩,⟨⟨(R u15 Z519 15),(R (R (R (R Z5308 u20 20) u48 48) u112 112) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1444 u76 76) u124 124),Z6902,(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7593,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3769⟩,⟨⟨(R u79 Z748 79),(R Z5650 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z7015,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,Z2978,(R (R Z4220 u20 20) u102 102)⟩⟩,⟨⟨⟨Z141,Z4813,Z141,Z141⟩,⟨Z1074,Z6311,Z1074,Z1074⟩,⟨(R u108 (R u106 Z2174 106) 108),Z7223,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,Z3325⟩,⟨⟨Z366,Z5110,Z366,Z366⟩,⟨Z1299,Z6723,Z1299,Z1299⟩,⟨(R u113 Z2539 113),Z7446,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3591⟩,⟨⟨Z643,(R (R (R Z5386 u48 48) u102 102) u112 112),Z643,Z643⟩,⟨Z1508,Z6924,Z1508,Z1508⟩,⟨(R u118 Z2801 118),Z7660,(R u118 Z2801 118),(R u118 Z2801 118)⟩,Z3858⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5824 u48 48) u107 107) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,Z7055,Z1897,Z1897⟩,(R u63 Z3037 63),(R (R Z4354 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4512,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,Z6003,Z917,Z917⟩,⟨Z1978,Z7106,Z1978,Z1978⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z227 65),(R Z4901 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1153,Z6459,Z1153,Z1153⟩,⟨Z2338,Z7265,Z2338,Z2338⟩,Z3420⟩,⟨⟨(R u65 Z434 65),(R Z5192 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1335 u94 94),(R Z6802 u88 88),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u49 Z2610 49),(R Z7525 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3680⟩,⟨⟨Z696,(R (R Z5503 u48 48) u112 112),Z696,Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6956 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2859,Z7737,Z2859,Z2859⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4728,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z998,Z6079,Z998,Z998⟩,⟨Z2046,Z7152,Z2046,Z2046⟩,(R Z3226 u94 94)⟩,⟨⟨Z281,(R (R (R Z4987 u48 48) u76 76) u112 112),Z281,Z281⟩,⟨Z1239,Z6555,Z1239,Z1239⟩,⟨Z2384,Z7328,Z2384,Z2384⟩,Z3467⟩,⟨⟨(R Z484 u42 42),(R (R (R Z5231 u20 20) u48 48) u112 112),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1390 u95 95),Z6859,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z7565 u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3719⟩,⟨⟨(R u15 Z730 15),(R (R Z5583 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1797 100),(R Z6986 u94 94),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2930 49),Z7812,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4780 u20 20) u48 48) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1025,(R Z6191 u94 94),Z1025,Z1025⟩,⟨(R u106 Z2115 106),(R Z7205 u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3264⟩,⟨⟨(R u79 Z334 79),(R Z5061 u20 20),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1287,Z6651,Z1287,Z1287⟩,⟨(R u113 Z2526 113),(R Z7404 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3546⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z5319,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1470,(R Z6906 u94 94),Z1470,Z1470⟩,⟨(R u113 Z2739 113),Z7612,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3794⟩,⟨⟨Z758,(R (R Z5698 u48 48) u112 112),Z758,Z758⟩,⟨(R u100 Z1860 100),Z7031,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R Z2990 u42 42),(R (R Z4248 u20 20) u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4821,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1078,Z6335,Z1078,Z1078⟩,⟨(R u108 (R u106 Z2178 106) 108),Z7231,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,Z3353⟩,⟨⟨Z375,(R Z5118 u102 102),Z375,Z375⟩,⟨Z1303,Z6735,Z1303,Z1303⟩,⟨(R u49 Z2544 49),(R Z7491 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3620⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5404 u48 48) u107 107) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1518,(R Z6932 u88 88),Z1518,Z1518⟩,⟨(R u118 (R Z2805 u102 102) 118),(R Z7689 u94 94),(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩,Z3866⟩,⟨⟨(R Z885 u20 20),(R (R Z5834 u48 48) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1919 u102 102),Z7072,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3073,Z4376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4408 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z901,(R (R Z5863 u48 48) u112 112),Z901,Z901⟩,⟨Z1926,(R Z7086 u88 88),Z1926,Z1926⟩,Z3124⟩,⟨⟨(R u100 Z183 100),(R Z4836 u124 124),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1087,(R Z6371 u88 88),Z1087,Z1087⟩,⟨(R Z2212 u44 44),(R Z7241 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3380⟩,⟨⟨Z392,(R (R Z5159 u102 102) u107 107),Z392,Z392⟩,⟨Z1308,(R Z6753 u94 94),Z1308,Z1308⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z7505 u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3639⟩,⟨⟨(R u79 Z660 79),Z5418,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6942,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2826 63),(R Z7704 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4648,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z949,Z6031,Z949,Z949⟩,⟨Z2015,(R Z7118 u94 94),Z2015,Z2015⟩,Z3196⟩,⟨⟨(R u65 Z239 65),(R (R Z4943 u76 76) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z6499 u94 94),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2347,Z7277,Z2347,Z2347⟩,Z3445⟩,⟨⟨(R u65 Z447 65),(R Z5203 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,Z6817,Z1343,Z1343⟩,⟨(R u113 Z2632 113),(R Z7535 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3690⟩,⟨⟨Z708,Z5518,Z708,Z708⟩,⟨(R (R Z1733 u36 36) u42 42),Z6968,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u118 Z2886 118),Z7750,(R u118 Z2886 118),(R u118 Z2886 118)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4738 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1006,(R Z6115 u88 88),Z1006,Z1006⟩,⟨(R u100 Z2062 100),(R Z7177 u94 94),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u63 Z3244 63)⟩,⟨⟨Z294,(R (R (R Z5027 u76 76) u102 102) u124 124),Z294,Z294⟩,⟨Z1265,Z6587,Z1265,Z1265⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7355,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3495⟩,⟨⟨Z502,(R (R (R (R Z5281 u20 20) u48 48) u102 102) u112 112),Z502,Z502⟩,⟨Z1398,(R Z6887 u88 88),Z1398,Z1398⟩,⟨(R u100 Z2689 100),(R Z7580 u94 94),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3739⟩,⟨⟨(R u15 Z739 15),(R (R Z5623 u102 102) u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u100 Z1847 100),Z6994,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u113 Z2952 113),(R (R Z4175 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4787,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1053,Z6211,Z1053,Z1053⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z7212 u88 88),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u79 Z344 79),(R Z5072 u20 20),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1292,Z6699,Z1292,Z1292⟩,⟨(R u113 Z2531 113),(R Z7434 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3561⟩,⟨⟨(R Z590 u44 44),(R Z5331 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1495 u94 94) u95 95),Z6911,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u118 Z2783 118),Z7631,(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3828⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R (R Z5792 u48 48) u102 102) u112 112),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1871,Z7041,Z1871,Z1871⟩,(R u106 Z3008 106),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4456 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z907,(R (R Z5870 u48 48) u112 112),Z907,Z907⟩,⟨Z1933,(R Z7092 u88 88),Z1933,Z1933⟩,Z3149⟩,⟨⟨(R u1 Z200 1),(R (R Z4879 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1108,(R Z6387 u88 88),Z1108,Z1108⟩,⟨Z2302,Z7249,Z2302,Z2302⟩,Z3395⟩,⟨⟨(R Z404 u88 88),(R (R Z5168 u48 48) u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1322,(R Z6765 u88 88),Z1322,Z1322⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R Z7515 u88 88) u94 94),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3645⟩,⟨⟨Z688,(R Z5441 u124 124),Z688,Z688⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z6948 u88 88) u94 94),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u127 Z2841 127),(R Z7712 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3880⟩⟩,⟨⟨⟨Z35,Z4698,Z35,Z35⟩,⟨Z960,Z6051,Z960,Z960⟩,⟨Z2027,(R Z7127 u94 94),Z2027,Z2027⟩,(R Z3201 u54 54)⟩,⟨⟨Z262,(R Z4953 u76 76),Z262,Z262⟩,⟨Z1186,(R Z6519 u94 94),Z1186,Z1186⟩,⟨Z2358,Z7291,Z2358,Z2358⟩,Z3455⟩,⟨⟨Z455,(R (R Z5213 u20 20) u102 102),Z455,Z455⟩,⟨Z1370,(R Z6836 u94 94),Z1370,Z1370⟩,⟨(R u113 Z2636 113),(R Z7543 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3697⟩,⟨⟨(R Z718 u94 94),(R (R (R Z5555 u48 48) u102 102) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1737 u42 42),Z6974,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u118 Z2899 118),Z7758,(R u118 Z2899 118),(R u118 Z2899 118)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4751 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1016,Z6143,Z1016,Z1016⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z7188 u88 88),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z298 u102 102),(R (R (R Z5047 u48 48) u76 76) u112 112),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1273,Z6607,Z1273,Z1273⟩,⟨(R u49 Z2509 49),Z7370,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3505⟩,⟨⟨(R Z506 u76 76),(R (R (R (R Z5299 u20 20) u48 48) u107 107) u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1422,Z6897,Z1422,Z1422⟩,⟨(R u49 Z2717 49),(R Z7587 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3756⟩,⟨⟨(R u79 Z744 79),(R (R Z5647 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z7009,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u113 Z2958 113),(R Z4200 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4809 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1070,Z6255,Z1070,Z1070⟩,⟨(R u106 Z2168 106),Z7217,(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3320⟩,⟨⟨Z356,(R Z5100 u124 124),Z356,Z356⟩,⟨Z1296,Z6716,Z1296,Z1296⟩,⟨(R u113 Z2536 113),(R Z7440 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3578⟩,⟨⟨(R u15 Z622 15),Z5337,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1505,Z6917,Z1505,Z1505⟩,⟨(R u118 Z2794 118),(R Z7642 u94 94),(R u118 Z2794 118),(R u118 Z2794 118)⟩,Z3847⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5811 u48 48) u102 102) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1893,Z7046,Z1893,Z1893⟩,Z3018,(R (R Z4298 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4480 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,(R Z5975 u88 88),Z913,Z913⟩,⟨Z1942,Z7098,Z1942,Z1942⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z4898 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1123 u88 88) u94 94),Z6423,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2326,Z7256,Z2326,Z2326⟩,Z3413⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5188 u48 48) u112 112) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1329,Z6789,Z1329,Z1329⟩,⟨Z2594,(R Z7522 u88 88),Z2594,Z2594⟩,Z3661⟩,⟨⟨Z692,(R (R Z5484 u48 48) u112 112),Z692,Z692⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6952 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2850 127),(R Z7729 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4718 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z966,Z6067,Z966,Z966⟩,⟨Z2033,Z7136,Z2033,Z2033⟩,(R u118 Z3214 118)⟩,⟨⟨Z270,(R (R (R Z4975 u48 48) u76 76) u112 112),Z270,Z270⟩,⟨(R (R Z1207 u20 20) u32 32),Z6539,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R (R Z2371 u42 42) u48 48),(R Z7313 u88 88),(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,Z3462⟩,⟨⟨Z473,(R (R Z5220 u20 20) u124 124),Z473,Z473⟩,⟨Z1382,Z6844,Z1382,Z1382⟩,⟨Z2658,(R Z7549 u88 88),Z2658,Z2658⟩,Z3704⟩,⟨⟨(R Z722 u94 94),(R (R Z5577 u48 48) u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1787 u36 36),(R Z6983 u94 94),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2917 49),Z7799,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z4126⟩⟩,⟨⟨⟨Z88,(R Z4769 u20 20),Z88,Z88⟩,⟨(R Z1021 u88 88),Z6167,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2107 u42 42),Z7198,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z5054 u76 76) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1283,Z6631,Z1283,Z1283⟩,⟨(R u49 Z2518 49),(R (R Z7400 u88 88) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3525⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5309 u20 20) u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,(R Z6903 u88 88),Z1452,Z1452⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7596,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3773⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5676 u48 48) u102 102) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1857 100),Z7018,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2986 u42 42),(R (R Z4232 u20 20) u107 107)⟩⟩,⟨⟨⟨Z146,Z4814,Z146,Z146⟩,⟨Z1075,Z6319,Z1075,Z1075⟩,⟨(R u108 (R u106 Z2175 106) 108),Z7224,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,Z3328⟩,⟨⟨Z369,(R (R Z5111 u48 48) u112 112),Z369,Z369⟩,⟨Z1300,Z6727,Z1300,Z1300⟩,⟨(R u113 Z2540 113),Z7449,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3593⟩,⟨⟨(R u79 Z645 79),(R Z5389 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1509,Z6925,Z1509,Z1509⟩,⟨(R u118 (R Z2802 u102 102) 118),Z7669,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5828 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R Z7057 u94 94),Z1911,Z1911⟩,(R u127 Z3057 127),(R (R Z4356 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4592 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z939 u20 20),Z6007,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2001,(R Z7107 u94 94),Z2001,Z2001⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,Z6467,Z1167,Z1167⟩,⟨Z2342,Z7268,Z2342,Z2342⟩,Z3432⟩,⟨⟨(R u65 Z437 65),(R Z5193 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1336 u94 94),(R Z6807 u94 94),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2621 113),(R Z7527 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3682⟩,⟨⟨Z697,(R (R (R Z5504 u48 48) u112 112) u124 124),Z697,Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6958 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2878,Z7741,Z2878,Z2878⟩,(R (R Z4034 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4732 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,Z6087,Z999,Z999⟩,⟨(R (R Z2051 u36 36) u48 48),Z7154,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,(R u63 Z3235 63)⟩,⟨⟨Z284,(R Z4988 u76 76),Z284,Z284⟩,⟨Z1259,Z6559,Z1259,Z1259⟩,⟨(R u106 Z2393 106),(R Z7343 u94 94),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3488⟩,⟨⟨(R Z485 u42 42),(R Z5232 u20 20),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1392 u95 95),Z6865,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z7567 u94 94),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3721⟩,⟨⟨(R u15 Z731 15),Z5585,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1798 100),(R Z6988 u94 94),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2932 49),Z7819,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4781 u20 20),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1046,Z6195,Z1046,Z1046⟩,⟨(R u106 Z2116 106),(R Z7206 u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z335 79),(R (R Z5064 u20 20) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1288,Z6659,Z1288,Z1288⟩,⟨(R u113 Z2527 113),(R Z7405 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3547⟩,⟨⟨Z567,(R (R Z5323 u48 48) u112 112),Z567,Z567⟩,⟨Z1471,Z6907,Z1471,Z1471⟩,⟨(R u113 Z2743 113),Z7614,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3795⟩,⟨⟨(R u15 Z759 15),(R (R Z5702 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z7033,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R Z2991 u42 42),(R Z4252 u20 20)⟩⟩,⟨⟨⟨Z173,(R (R Z4822 u48 48) u112 112),Z173,Z173⟩,⟨Z1079,Z6347,Z1079,Z1079⟩,⟨(R u106 Z2179 106),Z7237,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3355⟩,⟨⟨Z377,(R (R Z5123 u48 48) u112 112),Z377,Z377⟩,⟨Z1304,(R Z6737 u94 94),Z1304,Z1304⟩,⟨(R u49 Z2545 49),(R Z7494 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3632⟩,⟨⟨(R u79 Z656 79),(R (R Z5408 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,Z6934,Z1519,Z1519⟩,⟨Z2806,(R Z7690 u94 94),Z2806,Z2806⟩,Z3868⟩,⟨⟨(R Z886 u20 20),(R (R (R Z5853 u48 48) u107 107) u112 112),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1920 u102 102),Z7075,(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3082,(R Z4388 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4410,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z902,(R (R (R Z5864 u48 48) u112 112) u124 124),Z902,Z902⟩,⟨Z1928,(R Z7087 u88 88),Z1928,Z1928⟩,(R u63 Z3127 63)⟩,⟨⟨(R u100 Z186 100),(R (R Z4845 u48 48) u112 112),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1088,(R Z6373 u88 88),Z1088,Z1088⟩,⟨(R Z2214 u44 44),(R Z7244 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3392⟩,⟨⟨Z394,(R (R (R Z5161 u48 48) u102 102) u112 112),Z394,Z394⟩,⟨Z1316,Z6757,Z1316,Z1316⟩,⟨(R u113 Z2569 113),(R (R Z7512 u88 88) u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3641⟩,⟨⟨Z669,(R Z5422 u102 102),Z669,Z669⟩,⟨(R u96 Z1651 96),Z6943,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u127 Z2834 127),(R Z7705 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4678 u48 48) u107 107) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z950,Z6035,Z950,Z950⟩,⟨Z2016,(R Z7120 u94 94),Z2016,Z2016⟩,(R Z3198 u54 54)⟩,⟨⟨Z244,(R Z4944 u76 76),Z244,Z244⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z6503 u94 94),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2348,Z7279,Z2348,Z2348⟩,Z3451⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5204 u20 20) u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,(R Z6829 u94 94),Z1364,Z1364⟩,⟨(R u113 Z2633 113),(R Z7538 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3691⟩,⟨⟨Z710,(R Z5523 u102 102),Z710,Z710⟩,⟨(R (R Z1734 u36 36) u42 42),Z6970,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u118 Z2888 118),Z7751,(R u118 Z2888 118),(R u118 Z2888 118)⟩,(R (R Z4086 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4742 u76 76) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1010,Z6131,Z1010,Z1010⟩,⟨(R u100 Z2063 100),Z7179,(R u100 Z2063 100),(R u100 Z2063 100)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z295 u102 102),(R (R Z5028 u76 76) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1267,Z6591,Z1267,Z1267⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7358,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3496⟩,⟨⟨(R u106 Z503 106),(R (R Z5282 u20 20) u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1404,(R Z6890 u94 94),Z1404,Z1404⟩,⟨(R u100 Z2692 100),(R Z7581 u94 94),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3745⟩,⟨⟨(R u15 Z741 15),(R (R Z5628 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1848 100),Z6997,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u113 Z2953 113),(R (R Z4176 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4795 u48 48) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1057,Z6219,Z1057,Z1057⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z7214 u88 88),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z5084 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1293,Z6707,Z1293,Z1293⟩,⟨(R u113 Z2532 113),(R Z7435 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3572⟩,⟨⟨Z618,Z5332,Z618,Z618⟩,⟨(R (R Z1496 u94 94) u95 95),Z6913,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u118 Z2788 118),(R Z7633 u94 94),(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3830⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5802 u102 102) u107 107),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1873,(R Z7042 u94 94),Z1873,Z1873⟩,Z3009,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4460,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,(R (R (R Z5871 u48 48) u112 112) u124 124),Z908,Z908⟩,⟨Z1935,(R Z7094 u88 88),Z1935,Z1935⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4890 u48 48) u107 107) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u118 Z1109 118),(R Z6391 u88 88),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2312,Z7250,Z2312,Z2312⟩,Z3397⟩,⟨⟨(R Z405 u88 88),(R (R (R Z5179 u48 48) u107 107) u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1323,(R Z6768 u94 94),Z1323,Z1323⟩,⟨(R u118 (R u113 Z2574 113) 118),(R (R Z7518 u88 88) u94 94),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3647⟩,⟨⟨Z689,(R (R Z5450 u48 48) u112 112),Z689,Z689⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R Z6949 u88 88),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u127 Z2846 127),(R Z7714 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4708,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,Z6055,Z961,Z961⟩,⟨Z2028,Z7129,Z2028,Z2028⟩,(R Z3203 u54 54)⟩,⟨⟨Z263,(R (R (R Z4962 u48 48) u76 76) u112 112),Z263,Z263⟩,⟨Z1192,(R Z6523 u94 94),Z1192,Z1192⟩,⟨Z2368,(R Z7296 u94 94),Z2368,Z2368⟩,Z3456⟩,⟨⟨Z459,(R Z5214 u20 20),Z459,Z459⟩,⟨Z1371,(R Z6838 u94 94),Z1371,Z1371⟩,⟨Z2645,(R Z7545 u88 88),Z2645,Z2645⟩,Z3699⟩,⟨⟨Z719,(R Z5556 u102 102),Z719,Z719⟩,⟨(R u106 (R u100 Z1753 100) 106),Z6975,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R Z2910 u88 88),Z7763,(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4752,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1017 u88 88),Z6147,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2083,Z7190,Z2083,Z2083⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z299 u102 102),(R (R (R Z5051 u48 48) u76 76) u112 112),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1274,Z6615,Z1274,Z1274⟩,⟨(R u49 Z2511 49),Z7379,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3506⟩,⟨⟨Z512,(R (R (R Z5303 u20 20) u48 48) u112 112),Z512,Z512⟩,⟨(R u96 Z1425 96),Z6898,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u49 Z2719 49),Z7589,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3763⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5648 u48 48) u112 112) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7012,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,Z2961,(R Z4204 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1071,Z6291,Z1071,Z1071⟩,⟨(R u106 Z2169 106),Z7218,(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3321⟩,⟨⟨Z359,(R Z5106 u102 102),Z359,Z359⟩,⟨Z1297,Z6718,Z1297,Z1297⟩,⟨(R u113 Z2537 113),(R Z7441 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3579⟩,⟨⟨(R u15 Z633 15),(R (R Z5348 u48 48) u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1506,(R Z6921 u94 94),Z1506,Z1506⟩,⟨(R u118 Z2797 118),Z7644,(R u118 Z2797 118),(R u118 Z2797 118)⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R (R Z5812 u48 48) u102 102) u112 112) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1894,Z7050,Z1894,Z1894⟩,(R u63 Z3024 63),(R (R Z4299 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4500 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z914,Z5991,Z914,Z914⟩,⟨(R Z1948 u54 54),Z7100,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4899 u48 48) u112 112) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1129,Z6447,Z1129,Z1129⟩,⟨Z2329,Z7258,Z2329,Z2329⟩,Z3417⟩,⟨⟨(R u1 Z415 1),(R (R Z5189 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1330,(R (R Z6795 u88 88) u94 94),Z1330,Z1330⟩,⟨(R u49 Z2597 49),(R Z7523 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3663⟩,⟨⟨Z694,(R (R (R Z5495 u48 48) u107 107) u112 112),Z694,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6953 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2852 127),(R Z7731 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4720 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z967,Z6071,Z967,Z967⟩,⟨Z2034,Z7144,Z2034,Z2034⟩,(R u118 Z3217 118)⟩,⟨⟨Z275,(R Z4976 u76 76),Z275,Z275⟩,⟨Z1235,Z6543,Z1235,Z1235⟩,⟨(R u106 Z2380 106),(R Z7316 u88 88),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3463⟩,⟨⟨(R Z482 u42 42),(R Z5221 u20 20),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1388 u95 95),Z6847,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7551 u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3706⟩,⟨⟨(R Z723 u94 94),(R (R Z5581 u48 48) u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1788 u36 36),(R Z6984 u94 94),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2920 49),Z7800,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4770 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1022 u88 88),(R Z6179 u88 88),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2108 u42 42),(R Z7202 u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z328 79),(R Z5057 u20 20),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1285,Z6639,Z1285,Z1285⟩,⟨(R u49 Z2524 49),(R Z7401 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3539⟩,⟨⟨(R u79 Z550 79),Z5313,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1456,Z6904,Z1456,Z1456⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7604,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3774⟩,⟨⟨(R u79 Z755 79),(R (R Z5678 u102 102) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z7019,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R Z2988 u42 42),(R (R (R Z4238 u20 20) u48 48) u112 112)⟩⟩,⟨⟨⟨Z152,(R Z4817 u102 102),Z152,Z152⟩,⟨Z1076,Z6323,Z1076,Z1076⟩,⟨(R u108 (R u106 Z2176 106) 108),Z7226,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,Z3351⟩,⟨⟨Z372,Z5112,Z372,Z372⟩,⟨Z1301,Z6730,Z1301,Z1301⟩,⟨Z2541,Z7470,Z2541,Z2541⟩,Z3595⟩,⟨⟨(R u79 Z646 79),(R (R Z5393 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,Z6928,Z1510,Z1510⟩,⟨(R u118 (R Z2803 u102 102) 118),Z7672,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5832 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1913,Z7064,Z1913,Z1913⟩,(R u127 Z3062 127),Z4372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4608 u48 48) u102 102) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),Z6015,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2002,Z7111,Z2002,Z2002⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z4922 u20 20) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1168,Z6479,Z1168,Z1168⟩,⟨Z2343,Z7272,Z2343,Z2343⟩,Z3433⟩,⟨⟨(R u65 Z440 65),(R Z5196 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1339 u94 94),Z6808,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2622 113),(R Z7528 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3684⟩,⟨⟨Z702,(R (R Z5505 u48 48) u112 112),Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6960 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2880 u54 54),Z7744,(R Z2880 u54 54),(R Z2880 u54 54)⟩,(R (R Z4036 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4734 u20 20) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1000,Z6091,Z1000,Z1000⟩,⟨(R (R Z2052 u36 36) u48 48),Z7157,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,(R u63 Z3237 63)⟩,⟨⟨Z285,(R (R Z4993 u76 76) u102 102),Z285,Z285⟩,⟨Z1260,Z6567,Z1260,Z1260⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7344 u94 94),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3489⟩,⟨⟨Z491,(R (R Z5249 u20 20) u102 102),Z491,Z491⟩,⟨(R Z1393 u95 95),Z6870,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u100 Z2679 100),Z7571,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3722⟩,⟨⟨(R u15 Z732 15),(R Z5589 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1817 u107 107),(R Z6989 u94 94),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u113 Z2940 113),Z7827,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4168 u107 107)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4782 u20 20) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1048,Z6199,Z1048,Z1048⟩,⟨(R u106 Z2119 106),(R Z7207 u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z340 79),(R Z5065 u20 20),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1289,Z6663,Z1289,Z1289⟩,⟨(R u113 Z2528 113),(R Z7407 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3551⟩,⟨⟨Z579,(R Z5325 u124 124),Z579,Z579⟩,⟨Z1490,Z6908,Z1490,Z1490⟩,⟨(R u113 Z2744 113),Z7617,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3799⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5703 u48 48) u112 112) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z7035,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u106 Z2997 106),Z4258⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4823,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1081,(R (R Z6359 u88 88) u94 94),Z1081,Z1081⟩,⟨(R u106 Z2180 106),(R Z7238 u94 94),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3357⟩,⟨⟨Z380,(R Z5129 u102 102),Z380,Z380⟩,⟨Z1305,Z6744,Z1305,Z1305⟩,⟨(R u49 Z2549 49),(R Z7497 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3633⟩,⟨⟨(R u79 Z657 79),(R (R Z5412 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,(R Z6935 u94 94),Z1520,Z1520⟩,⟨(R u63 Z2814 63),(R Z7693 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3869⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5857 u48 48) u107 107) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1922 u102 102),(R Z7082 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3086,Z4392⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24518 ok24518)
