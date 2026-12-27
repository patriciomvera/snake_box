import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s22086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927848735823216664) (lf 57349) (lf 57349)) (node (lf 417827) (lf 9298239982621621616704) (lf 417827) (lf 417827)) (node (lf 103367511432038939215052822) (lf 1044909887320457224) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872528070710259417176) (lf 1062958370958917692) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 756688309946753156) (lf 954876383787122766) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1071961176664260750) (lf 122604941901836) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778327) (lf 7748515293456293724172) (lf 778327) (lf 778327)) (lf 17249050873)) (node (node (lf 114908697059465) (lf 8265006119719660945432) (lf 114908697059465) (lf 114908697059465)) (node (lf 11806492703664705601568) (lf 14966931530) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1908841) (lf 972885277557686292) (lf 1908841) (lf 1908841)) (lf 3227955)) (node (node (lf 14698111123) (lf 123156577386536) (lf 14698111123) (lf 14698111123)) (node (lf 43435743043599) (lf 1062972120894373958) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943791) (lf 15570108476) (lf 16040943791) (lf 16040943791)) (lf 3514795))) (node (node (node (lf 1597579) (lf 1135014318951071772) (lf 1597579) (lf 1597579)) (node (lf 1035923583082487942) (lf 131955757547606) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 66526426882073) (lf 972852294088065032) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250203) (lf 118755041148988) (lf 16846250203) (lf 16846250203))) (node (node (lf 7453250302387237781643) (lf 1080987063388209187) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953510057) (lf 122606686879764) (lf 12953510057) (lf 12953510057)) (node (lf 876645) (lf 936825696092291084) (lf 876645) (lf 876645)) (lf 3285391)) (node (node (lf 14161207443) (lf 6862945485923151052828) (lf 14161207443) (lf 14161207443)) (node (lf 1459221259480481796) (lf 950367) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1117024664621449384) (lf 11140562982) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3326269)) (node (node (lf 10537361549) (lf 123156845821996) (lf 10537361549) (lf 10537361549)) (node (lf 1513271052884099088) (lf 122609640308818) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507192074449) (lf 13556940874) (lf 132507192074449) (lf 132507192074449)) (lf 3309933))) (node (node (node (lf 2617319431) (lf 1116999921515298860) (lf 2617319431) (lf 2617319431)) (node (lf 15637749897) (lf 9298140911126400680014) (lf 15637749897) (lf 15637749897)) (node (lf 9150593986187843240088) (lf 7674593209172499939340) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 1056879) (lf 8707836088069808390212) (lf 1056879) (lf 1056879))) (node (node (lf 9731940485) (lf 94567664025616) (lf 9731940485) (lf 9731940485)) (node (lf 94905178124558541550665754) (lf 12819152934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 909820588183601172) (lf 1990891) (lf 1990891)) (lf 3522833)) (node (node (lf 10268893331) (lf 7822284264148849655836) (lf 10268893331) (lf 10268893331)) (node (lf 12175328519692063694914) (lf 122608834625596) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1941613) (lf 8707745999584586399782) (lf 1941613) (lf 1941613)) (lf 3211591)) (node (node (lf 1269903) (lf 117659958689846) (lf 1269903) (lf 1269903)) (node (lf 102158438002440724053245970) (lf 630578722407284744) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332403) (lf 108856349261874) (lf 8255332403) (lf 8255332403)) (lf 3375481))) (node (node (node (lf 13745036271623) (lf 1135014320695902262) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538124898317) (lf 74773166194696) (lf 33538124898317) (lf 33538124898317)) (node (lf 1843419) (lf 909804095509250060) (lf 1843419) (lf 1843419)) (node (lf 2023647) (lf 1062968267100749912) (lf 2023647) (lf 2023647))) (node (node (lf 11745239183) (lf 7896161305839299887120) (lf 11745239183) (lf 11745239183)) (node (lf 68723570745373) (lf 1004418177033715754) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 111055640870932) (lf 1892455) (lf 1892455)) (lf 3359007)) (node (node (lf 10268893321) (lf 9298239962830412316700) (lf 10268893321) (lf 10268893321)) (node (lf 15906463885) (lf 936856480001851455) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091565) (lf 8707746001783609655338) (lf 139104396091565) (lf 139104396091565)) (lf 3342675)) (node (node (lf 4362346513) (lf 9298113878533520130106) (lf 4362346513) (lf 4362346513)) (node (lf 64327135158293) (lf 107761266884616) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 1044950569250865202) (lf 8121147447) (lf 8121147447)) (lf 3506559)))) (node (node (node (node (lf 548869) (lf 1080971123154092056) (lf 548869) (lf 548869)) (node (lf 125355869667460) (lf 119860592590926) (lf 125355869667460) (lf 125355869667460)) (node (lf 135804116164807) (lf 7453367386077380771848) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249018073) (lf 111058459639868) (lf 17249018073) (lf 17249018073))) (node (node (lf 2885787659) (lf 1080977167783411747) (lf 2885787659) (lf 2885787659)) (node (lf 11289920815357025861650) (lf 14966423564) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1827031) (lf 882782500563746828) (lf 1827031) (lf 1827031)) (lf 17249018097)) (node (node (lf 720655664502898824) (lf 117657945423896) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1597507) (lf 14966980688) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 1044946171204288532) (lf 66528037642281) (lf 66528037642281)) (lf 3359031)) (node (node (lf 8043618171440365453450) (lf 8265096200508301541416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 113813078204559) (lf 1004418179181199434) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 114362363281476) (lf 1974385) (lf 1974385)) (lf 3260771))) (node (node (node (lf 4630585349) (lf 927848736896958504) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 136354072559706) (lf 57727112241161) (lf 57727112241161)) (node (lf 66526963769369) (lf 76969169551372) (lf 66526963769369) (lf 66526963769369)) (node (lf 2072701) (lf 7453376426261984362564) (lf 2072701) (lf 2072701))) (node (node (lf 24740957921293) (lf 1117024662070427760) (lf 24740957921293) (lf 24740957921293)) (node (lf 1581209) (lf 12818284564) (lf 1581209) (lf 1581209)) (node (lf 843843) (lf 8560262104693537964044) (lf 843843) (lf 843843)) (lf 3178761)) (node (node (lf 15944596496389) (lf 9297915703657241051164) (lf 15944596496389) (lf 15944596496389)) (node (lf 1026937276495052932) (lf 122608700391474) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 118758396592166) (lf 7315742795) (lf 7315742795)) (lf 3440961)) (node (node (lf 778273) (lf 9298113870836938735660) (lf 778273) (lf 778273)) (node (lf 14027448465) (lf 127556167565416) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464107210014928) (lf 129756331606096) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3441009))) (node (node (node (lf 4765048839) (lf 13087653934) (lf 4765048839) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 8855446078252865290324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 67626072694859) (lf 107761535320076) (lf 67626072694859) (lf 67626072694859)) (node (lf 909407) (lf 8560262136579375169606) (lf 909407) (lf 909407))) (node (node (lf 11611119757) (lf 102264245534736) (lf 11611119757) (lf 11611119757)) (node (lf 137451705688234) (lf 1004410480183771174) (lf 137451705688234) (lf 137451705688234)) (node (lf 1876069) (lf 491540) (lf 1876069) (lf 1876069)) (lf 3277077)) (node (node (lf 12282159251) (lf 9298023790048298139676) (lf 12282159251) (lf 12282159251)) (node (lf 14698537163) (lf 114355585286204) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314408036) (lf 8560262118987189125158) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162443)) (node (node (lf 1564823) (lf 138550679928886) (lf 1564823) (lf 1564823)) (node (lf 118211795902611) (lf 74770817384456) (lf 118211795902611) (lf 118211795902611)) (node (lf 137455464243410) (lf 118753161871410) (lf 137455464243410) (lf 137455464243410)) (lf 3539321))) (node (node (node (lf 9739988966106397196292) (lf 981891933633462330) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611234445) (lf 12818907144) (lf 11611234445) (lf 11611234445)) (node (lf 1794205) (lf 1044912086343630860) (lf 1794205) (lf 1794205)) (lf 9445859000902036996286)) (node (node (lf 11745222791) (lf 7084252369413516525592) (lf 11745222791) (lf 11745222791)) (node (lf 11658900734477227884572) (lf 1826866) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7047274535) (lf 127550328553492) (lf 7047274535) (lf 7047274535)) (lf 3490079)) (node (node (lf 972865490711134344) (lf 9297933724652820332584) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1941713) (lf 1004418178778546244) (lf 1941713) (lf 1941713)) (node (lf 9298240007368016167084) (lf 13959299122) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3277145)) (node (node (lf 10805813393) (lf 113262583201856) (lf 10805813393) (lf 10805813393)) (node (lf 64327135043605) (lf 9127755784) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 1062977062656868402) (lf 16712130791) (lf 16712130791)) (lf 113262784528419)))) (node (node (node (node (lf 1106053) (lf 878301993364799516) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 117661971955796) (lf 56628540153895) (lf 56628540153895)) (node (lf 9076798002144061472918) (lf 8707745983091911983112) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615675) (lf 1062963868517138492) (lf 8389615675) (lf 8389615675))) (node (node (lf 5033517067) (lf 963886881576763476) (lf 5033517067) (lf 5033517067)) (node (lf 11437512784544503480342) (lf 1004410478438940684) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12986944728738332016672) (lf 8560181039900245147660) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 17248952513)) (node (node (lf 936836693155233928) (lf 138548666662936) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 680003) (lf 14967046232) (lf 680003) (lf 680003)) (node (lf 13282196226605860028456) (lf 972892974139195412) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3359035)) (node (node (lf 33537051025421) (lf 100067101294636) (lf 33537051025421) (lf 33537051025421)) (node (lf 8781650092566125265038) (lf 1004421478118785104) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695761) (lf 129755526299716) (lf 62129722695761) (lf 62129722695761)) (lf 3211625))) (node (node (node (lf 9463472261) (lf 1080971124227833896) (lf 9463472261) (lf 9463472261)) (node (lf 1384615) (lf 138553498501216) (lf 1384615) (lf 1384615)) (node (lf 136904298930391) (lf 945832893064839180) (lf 136904298930391) (lf 136904298930391)) (node (lf 70926889558077) (lf 8560199085085080240196) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 9887652997285959254020) (lf 83572547584016) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 2039961) (lf 114355585286164) (lf 2039961) (lf 2039961)) (node (lf 106994141370981130044981282) (lf 1044912087149379596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391755)) (node (node (lf 10182981046451145187346) (lf 7084387479601361141788) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12027736550504384708614) (lf 122609505796146) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846266603) (lf 1062940778772709414) (lf 16846266603) (lf 16846266603)) (lf 3547567)) (node (node (lf 778263) (lf 116559910174766) (lf 778263) (lf 778263)) (node (lf 15101206673) (lf 76974940848136) (lf 15101206673) (lf 15101206673)) (node (lf 1153054011731804368) (lf 14093811794) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3539313))) (node (node (node (lf 13355786375) (lf 13087719478) (lf 13355786375) (lf 13355786375)) (node (lf 129204361732267) (lf 8265123247394833252438) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698569931) (lf 115458116829196) (lf 14698569931) (lf 14698569931)) (node (lf 2105583) (lf 8707908148962381332554) (lf 2105583) (lf 2105583))) (node (node (lf 1140973575) (lf 8265006115321614434320) (lf 1140973575) (lf 1140973575)) (node (lf 35738222026781) (lf 1004421475300212774) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 13959299092) (lf 7852630117) (lf 7852630117)) (lf 3424537)) (node (node (lf 14429905047) (lf 131951865233436) (lf 14429905047) (lf 14429905047)) (node (lf 8634058124478159274122) (lf 129749620351036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314358828) (lf 114360618450986) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359055)) (node (node (lf 8191210140627507527822) (lf 8855301948771138011194) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8043744303020015894674) (lf 1044909887320129544) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867093) (lf 909834881834975282) (lf 68727597867093) (lf 68727597867093)) (lf 3391869))) (node (node (node (lf 92918464454791) (lf 13826023502) (lf 92918464454791) (lf 92918464454791)) (node (lf 129753983303820) (lf 122604673794056) (lf 129753983303820) (lf 129753983303820)) (node (lf 1843357) (lf 936825693676208140) (lf 1843357) (lf 1843357)) (lf 8658067553)) (node (node (lf 9346855575561) (lf 92369177608216) (lf 9346855575561) (lf 9346855575561)) (node (lf 516151) (lf 1826876) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 118753161871380) (lf 15638257863) (lf 15638257863)) (lf 3424553)) (node (node (lf 6107144219) (lf 7822257249148155150376) (lf 6107144219) (lf 6107144219)) (node (lf 1613965) (lf 1062972120760156228) (lf 1613965) (lf 1613965)) (node (lf 7449960495) (lf 15838576690) (lf 7449960495) (lf 7449960495)) (lf 3490139)) (node (node (lf 12953329817) (lf 131954281152576) (lf 12953329817) (lf 12953329817)) (node (lf 14564368581) (lf 1044909887320375304) (lf 14564368581) (lf 14564368581)) (node (lf 16577781975) (lf 972885277557686332) (lf 16577781975) (lf 16577781975)) (lf 13087408144)))) (node (node (node (node (lf 1138823) (lf 963877533110681628) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 136353669906516) (lf 100617059360903) (lf 100617059360903)) (node (lf 66526426882133) (lf 936823497069035528) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599003) (lf 1062964968028782652) (lf 16980599003) (lf 16980599003))) (node (node (lf 11476770955) (lf 1117009268907638868) (lf 11476770955) (lf 11476770955)) (node (lf 1581239) (lf 1004418175020449804) (lf 1581239) (lf 1581239)) (node (lf 15101272273) (lf 7748569336651822268428) (lf 15101272273) (lf 15101272273)) (lf 3187075)) (node (node (lf 1812111379) (lf 9150539907251877609496) (lf 1812111379) (lf 1812111379)) (node (lf 1728707) (lf 15839256684) (lf 1728707) (lf 1728707)) (node (lf 9150666052579048063144) (lf 127551134302228) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522875)) (node (node (lf 33537050976269) (lf 113261241024556) (lf 33537050976269) (lf 33537050976269)) (node (lf 53331750412305) (lf 1004421478253002834) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323242064) (lf 127556637229126) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3178861))) (node (node (node (lf 1613957) (lf 11543085091) (lf 1613957) (lf 1613957)) (node (lf 15637749927) (lf 8265096221399022469198) (lf 15637749927) (lf 15637749927)) (node (lf 136903762026649) (lf 76973598736396) (lf 136903762026649) (lf 136903762026649)) (node (lf 14020102025499227553852) (lf 7969939303522319876164) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 9731940491) (lf 7084252365015470014480) (lf 9731940491) (lf 9731940491)) (node (lf 33539064487979) (lf 127550328922132) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 882796790993436692) (lf 1876163) (lf 1876163)) (lf 3260685)) (node (node (lf 1237015) (lf 8855274910680699322396) (lf 1237015) (lf 1237015)) (node (lf 1035941177349128326) (lf 129749620351026) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250187) (lf 91267250225190) (lf 16846250187) (lf 16846250187)) (lf 3260741)) (node (node (lf 1319055) (lf 102266795671606) (lf 1319055) (lf 1319055)) (node (lf 1728595) (lf 7674476113383164837896) (lf 1728595) (lf 1728595)) (node (lf 8255348851) (lf 129757942218856) (lf 8255348851) (lf 8255348851)) (lf 3277173))) (node (node (node (lf 13355901063) (lf 981891933365026870) (lf 13355901063) (lf 13355901063)) (node (lf 1053937981860438154) (lf 1826879) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14698504347) (lf 9396191244) (lf 14698504347) (lf 14698504347)) (node (lf 2056431) (lf 1062963869054238800) (lf 2056431) (lf 2056431))) (node (node (lf 5301723143) (lf 123154966773776) (lf 5301723143) (lf 5301723143)) (node (lf 68723570860061) (lf 12819185706) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241477) (lf 15838576660) (lf 15638241477) (lf 15638241477)) (lf 3375389)) (node (node (lf 48929945329673) (lf 8855392004271011168284) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663173) (lf 12818743356) (lf 1663173) (lf 1663173)) (node (lf 15906726061) (lf 882798990016790570) (lf 15906726061) (lf 15906726061)) (lf 3260753)) (node (node (lf 6509830173) (lf 116560715481146) (lf 6509830173) (lf 6509830173)) (node (lf 1744981) (lf 7231871349203642138632) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798484) (lf 1062958370958917682) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3359103))) (node (node (node (lf 6198790635083801870468) (lf 15033983072) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 131403384971431) (lf 1062972116733624328) (lf 131403384971431) (lf 131403384971431)) (node (lf 1135030266031145116) (lf 76973599064076) (lf 1135030266031145116) (lf 1135030266031145116)) (lf 8658034753)) (node (node (lf 44532435656713) (lf 7084387477402337886232) (lf 44532435656713) (lf 44532435656713)) (node (lf 1564855) (lf 13289119814) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 891820483057057812) (lf 16577781959) (lf 16577781959)) (lf 3359023)) (node (node (lf 10537361547) (lf 9298023796645367906344) (lf 10537361547) (lf 10537361547)) (node (lf 1695823) (lf 1004417079401119814) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 13556596796) (lf 16175194343) (lf 16175194343)) (lf 3408225)) (node (node (lf 15101075617) (lf 9150539929242110165056) (lf 15101075617) (lf 15101075617)) (node (lf 65426915254343) (lf 909801896486076424) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440393833) (lf 909835981346619452) (lf 66528440393833) (lf 66528440393833)) (lf 878294296514854936))))) (node (node (node (node (node (lf 90117) (lf 963877532842246168) (lf 90117) (lf 90117)) (node (lf 1417385) (lf 9298276011418640646208) (lf 1417385) (lf 1417385)) (node (lf 119311441748167) (lf 1062924286098374664) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130793) (lf 108859436351548) (lf 16712130793) (lf 16712130793))) (node (node (lf 1138699) (lf 963883583041880142) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 1004393985764278284) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778319) (lf 7969876222341210996748) (lf 778319) (lf 778319)) (lf 17249050865)) (node (node (lf 88520417976457) (lf 9298023787849274884120) (lf 88520417976457) (lf 88520417976457)) (node (lf 11806492703664705601568) (lf 13959299135) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642343) (lf 1044942872669356052) (lf 66528037642343) (lf 66528037642343)) (lf 3277107)) (node (node (lf 12550627467) (lf 131952670539816) (lf 12550627467) (lf 12550627467)) (node (lf 61028197523471) (lf 122608835002438) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040911055) (lf 15838576700) (lf 16040911055) (lf 16040911055)) (lf 3539297))) (node (node (node (lf 873778601320824964) (lf 878301994170105896) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1035927981128999046) (lf 136353804124246) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 66526963769429) (lf 1062924286635638792) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846250171) (lf 1062977062656868412) (lf 16846250171) (lf 16846250171))) (node (node (lf 1155085) (lf 1080987068958376032) (lf 1155085) (lf 1155085)) (node (lf 16711688375) (lf 1564692) (lf 16711688375) (lf 16711688375)) (node (lf 942181) (lf 8560235083095773691916) (lf 942181) (lf 942181)) (lf 3293443)) (node (node (lf 14161240211) (lf 7084306414808068325404) (lf 14161240211) (lf 14161240211)) (node (lf 11953940565910645915652) (lf 1826932) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 107763280150566) (lf 1925227) (lf 1925227)) (lf 3350935)) (node (node (lf 87971467575436) (lf 131952938975276) (lf 87971467575436) (lf 87971467575436)) (node (lf 1513271053890756624) (lf 1062968266563772504) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 141303419347177) (lf 115462680232016) (lf 141303419347177) (lf 141303419347177)) (lf 3342701))) (node (node (node (lf 4764803079) (lf 1135001672419213347) (lf 4764803079) (lf 4764803079)) (node (lf 15637749897) (lf 9298239990318203011150) (lf 15637749897) (lf 15637749897)) (node (lf 1117012018962530456) (lf 93467883945996) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 1056863) (lf 8707908145663846449220) (lf 1056863) (lf 1056863))) (node (node (lf 95118293082253) (lf 95667175669776) (lf 95118293082253) (lf 95118293082253)) (node (lf 94905178124558541550600218) (lf 14966636582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 1044928579017981972) (lf 1925315) (lf 1925315)) (lf 3178773)) (node (node (lf 10268893319) (lf 8265006121918684200988) (lf 10268893319) (lf 10268893319)) (node (lf 12175256455500754599946) (lf 111063492804668) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129722712109) (lf 7969885243834116915238) (lf 62129722712109) (lf 62129722712109)) (lf 3227975)) (node (node (lf 1564827) (lf 123157516910646) (lf 1564827) (lf 1564827)) (node (lf 102158438020455122562727954) (lf 765686706262409224) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 111055640952882) (lf 7718199347) (lf 7718199347)) (lf 3424633))) (node (node (node (lf 22541129293831) (lf 13087752250) (lf 22541129293831) (lf 22541129293831)) (node (lf 59927477723179) (lf 122604673466376) (lf 59927477723179) (lf 59927477723179)) (node (lf 1794261) (lf 936825693676126220) (lf 1794261) (lf 1794261)) (node (lf 2023615) (lf 1062977063193772136) (lf 2023615) (lf 2023615))) (node (node (lf 13892722831) (lf 8265096187314162008080) (lf 13892722831) (lf 13892722831)) (node (lf 11658630518499585654812) (lf 1004421475568648234) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7449944167) (lf 114354578407444) (lf 7449944167) (lf 7449944167)) (lf 3408159)) (node (node (lf 14563877015) (lf 9298275991627431346204) (lf 14563877015) (lf 14563877015)) (node (lf 1712325) (lf 936856481008582724) (lf 1712325) (lf 1712325)) (node (lf 16175177901) (lf 1044928579823796266) (lf 16175177901) (lf 16175177901)) (lf 3359063)) (node (node (lf 6509830161) (lf 9298167921729048674362) (lf 6509830161) (lf 6509830161)) (node (lf 64327403610181) (lf 118756383326216) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986798647) (lf 1062964968028782642) (lf 7986798647) (lf 7986798647)) (lf 3539327)))) (node (node (node (node (lf 155655) (lf 1116999920173121560) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 123159127523406) (lf 1368103) (lf 1368103)) (node (lf 9076798002144061571270) (lf 7674728314962298044424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712016089) (lf 945870276460675132) (lf 16712016089) (lf 16712016089))) (node (node (lf 5033271307) (lf 1080977173353726030) (lf 5033271307) (lf 5033271307)) (node (lf 1499191) (lf 122604942147596) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 7453376395475658784780) (lf 1827023) (lf 1827023)) (lf 17249018081)) (node (node (lf 7674566190327676371080) (lf 123155503644696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 565315) (lf 14966997074) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 972891874627551252) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3424567)) (node (node (lf 1286173) (lf 9298113868637915480104) (lf 1286173) (lf 1286173)) (node (lf 8781650092566125297862) (lf 1062960569982378058) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 115461874925636) (lf 62129856946281) (lf 62129856946281)) (lf 3309923))) (node (node (node (lf 1409392645) (lf 963877533915988008) (lf 1409392645) (lf 1409392645)) (node (lf 162730472685576) (lf 138553095848026) (lf 162730472685576) (lf 162730472685576)) (node (lf 12691900407449987498068) (lf 76969840640012) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727732084845) (lf 8560181070686570725444) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9887580933094851559428) (lf 1135043458626453624) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 2040001) (lf 107758515421204) (lf 2040001) (lf 2040001)) (node (lf 942187) (lf 8707836057283482812428) (lf 942187) (lf 942187)) (lf 3211529)) (node (node (lf 46731190542357) (lf 94568469331996) (lf 46731190542357) (lf 46731190542357)) (node (lf 1630279) (lf 122608834625586) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 129753513033766) (lf 7315742763) (lf 7315742763)) (lf 3473729)) (node (node (lf 221207) (lf 9298239971626505338924) (lf 221207) (lf 221207)) (node (lf 132506252353743) (lf 129755190820972) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153054011731837160) (lf 13959594064) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3457393))) (node (node (node (lf 9597689991) (lf 927848737299611694) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 9150593983432754987092) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033349713947) (lf 108861046964236) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138689183988937637950) (lf 972886378948526150) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6346382602072256233604) (lf 7822257235954015617040) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 137451705688218) (lf 1004411579695415334) (lf 137451705688218) (lf 137451705688218)) (node (lf 7315726437) (lf 13153894420) (lf 7315726437) (lf 7315726437)) (lf 3293461)) (node (node (lf 14429642899) (lf 116558702215196) (lf 14429642899) (lf 14429642899)) (node (lf 15772278987) (lf 122609505796156) (lf 15772278987) (lf 15772278987)) (node (lf 13429734148749317144620) (lf 1062940779310055462) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3195211)) (node (node (lf 1826967) (lf 105565599039546) (lf 1826967) (lf 1826967)) (node (lf 133604958691475) (lf 882780298318872584) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727597867123) (lf 127550328635442) (lf 68727597867123) (lf 68727597867123)) (lf 3187075))) (node (node (node (lf 9740061023700435124228) (lf 1008913531397734458) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15906218155) (lf 14966390792) (lf 15906218155) (lf 15906218155)) (node (lf 1843413) (lf 1062926485121548300) (lf 1843413) (lf 1843413)) (lf 2105473)) (node (node (lf 13892706439) (lf 85772107743256) (lf 13892706439) (lf 13892706439)) (node (lf 11658900736126696652828) (lf 516156) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 6912794663) (lf 129749620244500) (lf 6912794663) (lf 6912794663)) (lf 3522847)) (node (node (lf 1269787) (lf 100066832859176) (lf 1269787) (lf 1269787)) (node (lf 1712269) (lf 1004421477313478724) (lf 1712269) (lf 1712269)) (node (lf 1957999) (lf 14093533234) (lf 1957999) (lf 1957999)) (lf 3359067)) (node (node (lf 12953329821) (lf 116561118134336) (lf 12953329821) (lf 12953329821)) (node (lf 14564368595) (lf 74770817630216) (lf 14564368595) (lf 14564368595)) (node (lf 16712130775) (lf 891820483057057852) (lf 16712130775) (lf 16712130775)) (lf 878296495001272336)))) (node (node (node (node (lf 1138821) (lf 878304192388087836) (lf 1138821) (lf 1138821)) (node (lf 56628540137479) (lf 119860995244116) (lf 56628540137479) (lf 56628540137479)) (node (lf 9076798001593970114710) (lf 882780301540491272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 114356994572348) (lf 8255135803) (lf 8255135803))) (node (node (lf 80396297311661228071944203) (lf 981901280086278228) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12282290327) (lf 891789698409218060) (lf 12282290327) (lf 12282290327)) (node (lf 12987084341976450662432) (lf 8707754992490189996044) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 17248821441)) (node (node (lf 936836693155217544) (lf 8043708241229526974488) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1614019) (lf 15570821224) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 1044953867785797652) (lf 136905372803303) (lf 136905372803303)) (lf 3391803)) (node (node (lf 18143888187405) (lf 102266124582956) (lf 18143888187405) (lf 18143888187405)) (node (lf 8781650092016033906830) (lf 1062972121565462608) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991999184976) (lf 13154287684) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3228009))) (node (node (node (lf 1122437) (lf 1116999921246863400) (lf 1122437) (lf 1122437)) (node (lf 11342766217) (lf 136355548954736) (lf 11342766217) (lf 11342766217)) (node (lf 123709622509721) (lf 972854491231715340) (lf 123709622509721) (lf 123709622509721)) (node (lf 70926889492541) (lf 8707773037675025088580) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 9887652997286160605188) (lf 7822104113566684741648) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16711688345) (lf 122609505796116) (lf 16711688345) (lf 16711688345)) (node (lf 1892581) (lf 1062926485658894348) (lf 1892581) (lf 1892581)) (lf 3457291)) (node (node (lf 10182981044251920580612) (lf 102265050841116) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 127008023109831) (lf 122609640030258) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726059) (lf 882796790993616934) (lf 15906726059) (lf 15906726059)) (lf 3178821)) (node (node (lf 86441664369572614215221262) (lf 117659421818926) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16174948497) (lf 630578717978099720) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011597586640) (lf 127557845188696) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3178869))) (node (node (node (lf 11208351879) (lf 927848737836482614) (lf 11208351879) (lf 11208351879)) (node (lf 102815948431499) (lf 9150593984532266614870) (lf 102815948431499) (lf 102815948431499)) (node (lf 16846119123) (lf 118756651761676) (lf 16846119123) (lf 16846119123)) (node (lf 2105567) (lf 1044946172009840714) (lf 2105567) (lf 2105567))) (node (node (lf 3154255887) (lf 9298023783451228373008) (lf 3154255887) (lf 3154255887)) (node (lf 68723839311931) (lf 1044957720237375526) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 14093533204) (lf 7315693637) (lf 7315693637)) (lf 3473689)) (node (node (lf 1253401) (lf 136349911810076) (lf 1253401) (lf 1253401)) (node (lf 14027415749) (lf 129755190755388) (lf 14027415749) (lf 14027415749)) (node (lf 16175177963) (lf 118758665027626) (lf 16175177963) (lf 16175177963)) (lf 3178833)) (node (node (lf 2214830105) (lf 9150449853951027707962) (lf 2214830105) (lf 2214830105)) (node (lf 8929188018558074372242) (lf 1062924286098046984) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250681444) (lf 936856480001851442) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3416479))) (node (node (node (lf 84122371432581) (lf 14228676692) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026049777679) (lf 1004410478170505224) (lf 61026049777679) (lf 61026049777679)) (node (lf 2072789) (lf 972854491232043020) (lf 2072789) (lf 2072789)) (lf 8658067521)) (node (node (lf 44531361898509) (lf 94568200896536) (lf 44531361898509) (lf 44531361898509)) (node (lf 516143) (lf 13154902084) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 127550328635412) (lf 15638257831) (lf 15638257831)) (lf 3457321)) (node (node (lf 3959644171) (lf 9297996775047603634216) (lf 3959644171) (lf 3959644171)) (node (lf 15906414733) (lf 122608700784708) (lf 15906414733) (lf 15906414733)) (node (lf 7449927727) (lf 950322) (lf 7449927727) (lf 7449927727)) (lf 3539291)) (node (node (lf 15100813465) (lf 136352327729216) (lf 15100813465) (lf 15100813465)) (node (lf 118761551708356) (lf 1062924286098292744) (lf 118761551708356) (lf 118761551708356)) (node (lf 16577781943) (lf 1044942872669356092) (lf 16577781943) (lf 16577781943)) (lf 963877532305375248)))) (node (node (node (node (lf 1204359) (lf 1008913529384468508) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 138552693194836) (lf 127005875364007) (lf 127005875364007)) (node (lf 48934106603545) (lf 8707809033486695284744) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980598971) (lf 115456506216508) (lf 16980598971) (lf 16980598971))) (node (node (lf 11476787339) (lf 1008923977362178134) (lf 11476787339) (lf 11476787339)) (node (lf 1499305) (lf 1004421473555382284) (lf 1499305) (lf 1499305)) (node (lf 15101272225) (lf 7969930265536739541004) (lf 15101272225) (lf 15101272225)) (lf 3219847)) (node (node (lf 3422724115) (lf 8265105198911463276568) (lf 3422724115) (lf 3422724115)) (node (lf 1613893) (lf 15838576735) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 129750157590548) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3178813)) (node (node (lf 10477894764999764770828) (lf 116559775957036) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 62127843434513) (lf 1044950569250971730) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323209296) (lf 13288505414) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3195245))) (node (node (node (lf 1105927) (lf 13087637548) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 9150539936938691559502) (lf 128104447402121) (lf 128104447402121)) (node (lf 136904298930329) (lf 91268860657676) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980599021) (lf 8560235113882099269700) (lf 16980599021) (lf 16980599021))) (node (node (lf 11610988683) (lf 85771570872336) (lf 11610988683) (lf 11610988683)) (node (lf 33539064487963) (lf 129749620613140) (lf 33539064487963) (lf 33539064487963)) (node (lf 1925351) (lf 972868784883023892) (lf 1925351) (lf 1925351)) (lf 3293453)) (node (node (lf 3691192343) (lf 9150422815860589019164) (lf 3691192343) (lf 3691192343)) (node (lf 1035945575395639430) (lf 129757338239026) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250155) (lf 7453367402570055188518) (lf 16846250155) (lf 16846250155)) (lf 3293509)) (node (node (lf 1564833) (lf 105565330604086) (lf 1564833) (lf 1564833)) (node (lf 50033618231379) (lf 7969624018563054534664) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 15570206824) (lf 7852679251) (lf 7852679251)) (lf 3309941))) (node (node (node (lf 13356032135) (lf 1008913531129298998) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578930204810) (lf 14965792828) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16846119067) (lf 76969840885772) (lf 16846119067) (lf 16846119067)) (node (lf 2056415) (lf 1044950570056351826) (lf 2056415) (lf 2056415))) (node (node (lf 5301985295) (lf 131951059927056) (lf 5301985295) (lf 5301985295)) (node (lf 35738221912093) (lf 14966669354) (lf 35738221912093) (lf 35738221912093)) (node (lf 1908965) (lf 950292) (lf 1908965) (lf 1908965)) (lf 3391773)) (node (node (lf 84628054144109948558278664) (lf 9150539909450900865052) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 13624713357) (lf 14966227004) (lf 13624713357) (lf 13624713357)) (node (lf 16175177957) (lf 7453367404769078444074) (lf 16175177957) (lf 16175177957)) (lf 3293521)) (node (node (lf 2214797329) (lf 123157785346106) (lf 2214797329) (lf 2214797329)) (node (lf 64327403610195) (lf 93467615510536) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724936103172250566740) (lf 1062960569982206002) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3383707))) (node (node (node (lf 756683911430455428) (lf 16107724912) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384938639) (lf 122604674252808) (lf 131403384938639) (lf 131403384938639)) (node (lf 1826911) (lf 7305793435686459179020) (lf 1826911) (lf 1826911)) (lf 8657969249)) (node (node (lf 10035389081661512728588) (lf 102264782405656) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1564847) (lf 14966898758) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 909834881834975252) (lf 16577781927) (lf 16577781927)) (lf 3408175)) (node (node (lf 12550643867) (lf 113260972589096) (lf 12550643867) (lf 12550643867)) (node (lf 44535523139655) (lf 1004418178912763974) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 13959299132) (lf 16175194319) (lf 16175194319)) (lf 3440993)) (node (node (lf 8265006124671490523280) (lf 9298113881832055013440) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 65426781003847) (lf 936823494652952584) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926621122665) (lf 945864778902454332) (lf 70926621122665) (lf 70926621122665)) (lf 878301993096364056))))) (node (node (node (node (node (lf 155653) (lf 981891931351760920) (lf 155653) (lf 155653)) (node (lf 1417349) (lf 116562057658446) (lf 1417349) (lf 1417349)) (node (lf 119311441748119) (lf 74774575808520) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130777) (lf 945866977925742652) (lf 16712130777) (lf 16712130777))) (node (node (lf 1006739467) (lf 981897981551394894) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 12818939916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843423) (lf 8560172032700990390284) (lf 1843423) (lf 1843423)) (lf 17249050849)) (node (node (lf 114908697043081) (lf 113259898847256) (lf 114908697043081) (lf 114908697043081)) (node (lf 1441222253865320480) (lf 13960208464) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 62129454243881) (lf 1062957271447273492) (lf 62129454243881) (lf 62129454243881)) (lf 3309875)) (node (node (lf 14698111115) (lf 136350717116456) (lf 14698111115) (lf 14698111115)) (node (lf 100949364644900102929465358) (lf 1004417079669555274) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 950332) (lf 16040911023) (lf 16040911023)) (lf 3162467))) (node (node (node (lf 872488965) (lf 878304193193394216) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 138552827412566) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53332287332377) (lf 765688905285664780) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846119099) (lf 127551134302268) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944059559947) (lf 1117015865977405536) (lf 15944059559947) (lf 15944059559947)) (node (lf 16711606425) (lf 1826836) (lf 16711606425) (lf 16711606425)) (node (lf 876647) (lf 8707809035685718540300) (lf 876647) (lf 876647)) (lf 3318163)) (node (node (lf 115459056910483) (lf 92369446043676) (lf 115459056910483) (lf 115459056910483)) (node (lf 11953940565910645915652) (lf 12818284594) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449976939) (lf 108862791794726) (lf 7449976939) (lf 7449976939)) (lf 3375425)) (node (node (lf 270363) (lf 136350985551916) (lf 270363) (lf 270363)) (node (lf 15101206735) (lf 1062972122102333528) (lf 15101206735) (lf 15101206735)) (node (lf 132507057856721) (lf 118761215164496) (lf 132507057856721) (lf 132507057856721)) (lf 3285391))) (node (node (node (lf 2617368583) (lf 1135001672419401772) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 8265105231896812109908) (lf 1400875) (lf 1400875)) (node (lf 1117015867454570648) (lf 9395650572) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 974959) (lf 1044942873474957380) (lf 974959) (lf 974959))) (node (node (lf 10537279629) (lf 100065222246416) (lf 10537279629) (lf 10537279629)) (node (lf 138001260044443) (lf 122606686978086) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990851) (lf 1062942977795899412) (lf 1990851) (lf 1990851)) (lf 3195157)) (node (node (lf 12282175639) (lf 8855301932278463594524) (lf 12282175639) (lf 12282175639)) (node (lf 12175328513094792527882) (lf 111057050353724) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68726792478765) (lf 8560199068592405823526) (lf 68726792478765) (lf 68726792478765)) (lf 3260743)) (node (node (lf 1826971) (lf 131953610063926) (lf 1826971) (lf 1826971)) (node (lf 120410953392339) (lf 9126969352) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 114354578489394) (lf 16577880275) (lf 16577880275)) (lf 3449251))) (node (node (node (lf 22541666164743) (lf 927848738104918074) (lf 22541666164743) (lf 22541666164743)) (node (lf 59926403964941) (lf 1004393985495842824) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698586269) (lf 945832893065084940) (lf 14698586269) (lf 14698586269)) (lf 1958111)) (node (node (lf 11745222795) (lf 9298113855443775946768) (lf 11745222795) (lf 11745222795)) (node (lf 11658900736126696767532) (lf 122606955954218) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7986815079) (lf 115454224252948) (lf 7986815079) (lf 7986815079)) (lf 3440927)) (node (node (lf 10805780617) (lf 94569274638376) (lf 10805780617) (lf 10805780617)) (node (lf 15906513093) (lf 1004417079266902084) (lf 15906513093) (lf 15906513093)) (node (lf 15906676909) (lf 491570) (lf 15906676909) (lf 15906676909)) (lf 3424599)) (node (node (lf 6510092321) (lf 9298239979323086733370) (lf 6510092321) (lf 6510092321)) (node (lf 48933972254741) (lf 127552476479496) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 115456506216498) (lf 7986667575) (lf 7986667575)) (lf 107212852977692)))) (node (node (node (node (lf 155659) (lf 1135014318682636312) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 131955220676686) (lf 30239724216359) (lf 30239724216359)) (node (lf 8191327264458147414166) (lf 7748515291257270468616) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315186392) (lf 972891874627551292) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2885804043) (lf 1117005970372755534) (lf 2885804043) (lf 2885804043)) (node (lf 30239992635415) (lf 105012756185100) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 7674737324360576057356) (lf 1843297) (lf 1843297)) (lf 17249018049)) (node (node (lf 936828446616682632) (lf 131951596797976) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 581699) (lf 14497079384) (lf 581699) (lf 581699)) (node (lf 13282160193960349040680) (lf 1044949469739221012) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506487)) (node (node (lf 15944730714125) (lf 9298239969427482083368) (lf 15944730714125) (lf 15944730714125)) (node (lf 8191291231262545068174) (lf 122609103437898) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946257) (lf 118760409858116) (lf 62129856946257) (lf 62129856946257)) (lf 3342691))) (node (node (node (lf 4630618117) (lf 981891932425502760) (lf 4630618117) (lf 4630618117)) (node (lf 1333122667058085896) (lf 131956428636256) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 123709622509781) (lf 882782497342128140) (lf 123709622509781) (lf 123709622509781)) (node (lf 68727732084797) (lf 8707755023276515573828) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 9887652990688889487364) (lf 5756068777307456864272) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1384601) (lf 122608700391444) (lf 1384601) (lf 1384601)) (node (lf 876611) (lf 972854493111320588) (lf 876611) (lf 876611)) (lf 3293449)) (node (node (lf 10182728842672787832836) (lf 7822194192156302082076) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12027736550504854511682) (lf 122609103093810) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 11141021734) (lf 7181262891) (lf 7181262891)) (lf 3506497)) (node (node (lf 221199) (lf 105564793733166) (lf 221199) (lf 221199)) (node (lf 132505178595473) (lf 129757338304620) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919587536) (lf 118761349382226) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3482023))) (node (node (node (lf 10134560903) (lf 1116999921649516590) (lf 10134560903) (lf 10134560903)) (node (lf 102816082665643) (lf 9298239993616737894484) (lf 102816082665643) (lf 102816082665643)) (node (lf 12765696389844703002650) (lf 111060070252556) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105595) (lf 1062958371496099910) (lf 2105595) (lf 2105595))) (node (node (lf 1171471) (lf 105562780467216) (lf 1171471) (lf 1171471)) (node (lf 1126004372998013082) (lf 1004413778718703654) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852597349) (lf 13288128532) (lf 7852597349) (lf 7852597349)) (lf 3326229)) (node (node (lf 12282159239) (lf 117658213859356) (lf 12282159239) (lf 12282159239)) (node (lf 15772377291) (lf 122609640030268) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314407980) (lf 11408998442) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3244363)) (node (node (lf 1564815) (lf 7822284280641524072506) (lf 1564815) (lf 1564815)) (node (lf 133605361377491) (lf 936823494652624904) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306159701) (lf 129749620326450) (lf 66528306159701) (lf 66528306159701)) (lf 3219847))) (node (node (node (lf 9740061028098481635332) (lf 1135014320964337722) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130303739125901) (lf 122604673712136) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101239453) (lf 882782497342455820) (lf 15101239453) (lf 15101239453)) (lf 8658067577)) (node (node (lf 13892968591) (lf 8264843990133075312664) (lf 13892968591) (lf 13892968591)) (node (lf 532543) (lf 1564732) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 7785037844) (lf 16040927463) (lf 16040927463)) (lf 3162407)) (node (node (lf 1946378251) (lf 7084387486198430908456) (lf 1946378251) (lf 1946378251)) (node (lf 15906513037) (lf 1044942878508122180) (lf 15906513037) (lf 15906513037)) (node (lf 7584211023) (lf 14496235570) (lf 7584211023) (lf 7584211023)) (lf 3391835)) (node (node (lf 15100813469) (lf 117660629778496) (lf 15100813469) (lf 15100813469)) (node (lf 119311307530437) (lf 882780298319118344) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880279) (lf 909834881834975292) (lf 16577880279) (lf 16577880279)) (lf 878297594512916496)))) (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 123159530176596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1777753) (lf 909801899304763400) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 972892974139195452) (lf 16980599027) (lf 16980599027))) (node (node (lf 9597722763) (lf 1008922877850550356) (lf 9597722763) (lf 9597722763)) (node (lf 16577388711) (lf 1004411577950584844) (lf 16577388711) (lf 16577388711)) (node (lf 12987084341976450596896) (lf 891789699818504204) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 9482761497348356702400)) (node (node (lf 1204243) (lf 8265096191712208519192) (lf 1204243) (lf 1204243)) (node (lf 1630403) (lf 15570108511) (lf 1630403) (lf 1630403)) (node (lf 136905372803301) (lf 1062968266563715092) (lf 136905372803301) (lf 136905372803301)) (lf 3440955)) (node (node (lf 33537319477269) (lf 105564659515436) (lf 33537319477269) (lf 33537319477269)) (node (lf 1712209) (lf 114356994695248) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323242088) (lf 114362497499206) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 878297596391964716) (lf 13221568645) (lf 13221568645)) (node (lf 15637749927) (lf 138554572243056) (lf 15637749927) (lf 15637749927)) (node (lf 136904298930389) (lf 1044912086343385100) (lf 136904298930389) (lf 136904298930389)) (node (lf 68727329366077) (lf 7748569367438147846212) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86321394720907) (lf 6198808649475800924176) (lf 86321394720907) (lf 86321394720907)) (node (lf 1116998272919339160) (lf 115455096930324) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 1925349) (lf 11140382740) (lf 1925349) (lf 1925349)) (lf 3178765)) (node (node (lf 10182981046450943836164) (lf 7822257242551085383708) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1035945575865442498) (lf 122610042732594) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943819) (lf 909818389160493094) (lf 16040943819) (lf 16040943819)) (lf 3195205)) (node (node (lf 1319067) (lf 123156980039726) (lf 1319067) (lf 1319067)) (node (lf 132506252353681) (lf 630578718649188360) (lf 132506252353681) (lf 132506252353681)) (node (lf 1990771) (lf 129756868477016) (lf 1990771) (lf 1990771)) (lf 3195253))) (node (node (node (lf 13355835527) (lf 954870335600754742) (lf 13355835527) (lf 13355835527)) (node (lf 837765199746654346) (lf 9298167937122211463254) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14698569883) (lf 127552744914956) (lf 14698569883) (lf 14698569883)) (node (lf 2105535) (lf 1062960570519355466) (lf 2105535) (lf 2105535))) (node (node (lf 5301739535) (lf 113259361976336) (lf 5301739535) (lf 5301739535)) (node (lf 33539064438813) (lf 1062972118746890278) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564549) (lf 14496235540) (lf 7852564549) (lf 7852564549)) (lf 3490073)) (node (node (lf 13745439023113) (lf 138548935098396) (lf 13745439023113) (lf 13745439023113)) (node (lf 1712331) (lf 129749620613180) (lf 1712331) (lf 1712331)) (node (lf 132507057873069) (lf 127554758180906) (lf 132507057873069) (lf 132507057873069)) (lf 3211601)) (node (node (lf 2214830097) (lf 9298023806540972556346) (lf 2214830097) (lf 2214830097)) (node (lf 8929206032956583854226) (lf 74774575480840) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936103172250681428) (lf 1044942872669356082) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3506557))) (node (node (node (lf 92918464454789) (lf 14362894422) (lf 92918464454789) (lf 92918464454789)) (node (lf 11142328850567594852366) (lf 1004411577682149384) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1745053) (lf 1044912086343712780) (lf 1745053) (lf 1745053)) (lf 8658034801)) (node (node (lf 44531361898505) (lf 7822203197156533583896) (lf 44531361898505) (lf 44531361898505)) (node (lf 1581247) (lf 13154115652) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 129749620326420) (lf 16040911047) (lf 16040911047)) (lf 3162411)) (node (node (lf 6107389979) (lf 105564391079976) (lf 6107389979) (lf 6107389979)) (node (lf 1941645) (lf 909835982755938374) (lf 1941645) (lf 1941645)) (node (lf 7449731119) (lf 13153894460) (lf 7449731119) (lf 7449731119)) (lf 3318163)) (node (node (lf 12953329809) (lf 138551351017536) (lf 12953329809) (lf 12953329809)) (node (lf 1761367) (lf 74774575726600) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1062957271447273532) (lf 16577650871) (lf 16577650871)) (lf 1116999919636250640)))) (node (node (node (node (lf 1597575) (lf 1080971123422527516) (lf 1597575) (lf 1597575)) (node (lf 819750800968704134) (lf 119861129461846) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 66526963769431) (lf 945830696323792904) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315739) (lf 1044953867785797692) (lf 16846315739) (lf 16846315739))) (node (node (lf 11476885643) (lf 1117010368419266646) (lf 11476885643) (lf 11476885643)) (node (lf 1499289) (lf 1062926485121916940) (lf 1499289) (lf 1499289)) (node (lf 9445746397715736690848) (lf 8560226075896518934540) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3227907)) (node (node (lf 5570207763) (lf 9150548914451132366872) (lf 5570207763) (lf 5570207763)) (node (lf 1459221260487139394) (lf 15839518828) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1117020816129425576) (lf 93469628776486) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3244349)) (node (node (lf 10478020867438799962132) (lf 117659287601196) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 62128917192721) (lf 1062964968028889170) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132188991568) (lf 114362765934666) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3244397))) (node (node (node (lf 1006706695) (lf 963877534184423468) (lf 1006706695) (lf 1006706695)) (node (lf 1384585) (lf 8265105228598277226574) (lf 1384585) (lf 1384585)) (node (lf 1117015867454570708) (lf 7231871351402665394188) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 17249050861) (lf 8707809066472044118084) (lf 17249050861) (lf 17249050861))) (node (node (lf 86321394720901) (lf 7600761199080276983824) (lf 86321394720901) (lf 86321394720901)) (node (lf 67624059232307) (lf 14966226964) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990887) (lf 11408850964) (lf 1990887) (lf 1990887)) (lf 3326221)) (node (node (lf 5838675991) (lf 9297996768450533867548) (lf 5838675991) (lf 5838675991)) (node (lf 8486466157489704943750) (lf 14966226994) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 7674728331454972461094) (lf 15772246187) (lf 15772246187)) (lf 3342661)) (node (node (lf 1826977) (lf 113261912113206) (lf 1826977) (lf 1826977)) (node (lf 63228026183699) (lf 8559919828922833928200) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679219) (lf 15838642284) (lf 7852679219) (lf 7852679219)) (lf 3342709))) (node (node (node (lf 7305658333200028598407) (lf 1080971125167358006) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944579064422538) (lf 122608834625599) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 138003407855771) (lf 882782497342373900) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056383) (lf 1062964968565866578) (lf 2056383) (lf 2056383))) (node (node (lf 9731956875) (lf 136349106503696) (lf 9731956875) (lf 9731956875)) (node (lf 68723839311917) (lf 122606955413546) (lf 68723839311917) (lf 68723839311917)) (node (lf 1941733) (lf 107756703334420) (lf 1941733) (lf 1941733)) (lf 3440925)) (node (node (lf 10330573015638421454868) (lf 9298113862040845713436) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1941707) (lf 1004411581708681284) (lf 1941707) (lf 1941707)) (node (lf 132507057823917) (lf 7674728333653995716650) (lf 132507057823917) (lf 132507057823917)) (lf 3162451)) (node (node (lf 4362346521) (lf 131953878499386) (lf 4362346521) (lf 4362346521)) (node (lf 64327135158341) (lf 9127215112) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 1044949469739221042) (lf 2023543) (lf 2023543)) (lf 3408255))) (node (node (node (lf 756688309476966532) (lf 16644595832) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 855780147877691534) (lf 105012755857420) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 794719) (lf 7453367388276404027404) (lf 794719) (lf 794719)) (lf 8657969217)) (node (node (lf 10035389081661512728584) (lf 9297996766251510611992) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1581121) (lf 13557555274) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 936856480001851412) (lf 15503777959) (lf 15503777959)) (lf 3440943)) (node (node (lf 14698127515) (lf 116559507521576) (lf 14698127515) (lf 14698127515)) (node (lf 44535523106831) (lf 1004421477447696454) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194287) (lf 14093533244) (lf 16175194287) (lf 16175194287)) (lf 3473761)) (node (node (lf 319523) (lf 9150593972437638709312) (lf 319523) (lf 319523)) (node (lf 47834326425623) (lf 945830694041911304) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077785) (lf 972886377069330492) (lf 66528306077785) (lf 66528306077785)) (lf 878304192119652376))))) (node (node (node (node (node (lf 286725) (lf 1008913529116033048) (lf 286725) (lf 286725)) (node (lf 1876141) (lf 117661569302606) (lf 1876141) (lf 1876141)) (node (lf 135804250415303) (lf 7305793433487435923464) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249018089) (lf 972888576092618812) (lf 17249018089) (lf 17249018089))) (node (node (lf 1812045835) (lf 1008919579315667022) (lf 1812045835) (lf 1812045835)) (node (lf 11289920813158002606098) (lf 9396019212) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827035) (lf 8707745985290935238668) (lf 1827035) (lf 1827035)) (lf 17249050817)) (node (node (lf 114909770817673) (lf 116558433779736) (lf 114909770817673) (lf 114909770817673)) (node (lf 140750441922720) (lf 13959422032) (lf 140750441922720) (lf 140750441922720)) (node (lf 66527500754985) (lf 936859778536783892) (lf 66527500754985) (lf 66527500754985)) (lf 3326259)) (node (node (lf 14698373275) (lf 138549740404776) (lf 14698373275) (lf 14698373275)) (node (lf 131405532717255) (lf 945866978798223434) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 111063828348996) (lf 16040714415) (lf 16040714415)) (lf 3228003))) (node (node (node (lf 1409359877) (lf 13087604776) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 123159932829786) (lf 1384489) (lf 1384489)) (node (lf 66526426865689) (lf 9395404812) (lf 66526426865689) (lf 66526426865689)) (node (lf 9298289549712696230074) (lf 129750157590588) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 24740957888523) (lf 1135030264486920288) (lf 24740957888523) (lf 24740957888523)) (node (lf 1581225) (lf 14965686292) (lf 1581225) (lf 1581225)) (node (lf 942183) (lf 945832895347048460) (lf 942183) (lf 942183)) (lf 3326211)) (node (node (lf 15944596496403) (lf 7822176177757792567324) (lf 15944596496403) (lf 15944596496403)) (node (lf 14295801989) (lf 14965768242) (lf 14295801989) (lf 14295801989)) (node (lf 8255283307) (lf 114360350015526) (lf 8255283307) (lf 8255283307)) (lf 3408193)) (node (node (lf 270351) (lf 138550008840236) (lf 270351) (lf 270351)) (node (lf 16174948559) (lf 122610042962008) (lf 16174948559) (lf 16174948559)) (node (lf 141303419314385) (lf 127557308317776) (lf 141303419314385) (lf 141303419314385)) (lf 3375473))) (node (node (node (lf 4764852231) (lf 878301994572759086) (lf 4764852231) (lf 4764852231)) (node (lf 32438747504683) (lf 9150548947436481200212) (lf 32438747504683) (lf 32438747504683)) (node (lf 1117015867454554264) (lf 9395732492) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 974943) (lf 1062957271984472132) (lf 974943) (lf 974943))) (node (node (lf 11611021453) (lf 7084387473004291375120) (lf 11611021453) (lf 11611021453)) (node (lf 104466155389082) (lf 122606687060006) (lf 104466155389082) (lf 104466155389082)) (node (lf 1089999768121016514) (lf 409620) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3227925)) (node (node (lf 14429659287) (lf 9150449837458353291292) (lf 14429659287) (lf 14429659287)) (node (lf 12175328519691862294538) (lf 122609103093820) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930605) (lf 8560226090190170095654) (lf 68727060930605) (lf 68727060930605)) (lf 3342663)) (node (node (lf 1237135) (lf 136351656640566) (lf 1237135) (lf 1237135)) (node (lf 133605092925651) (lf 74770146295816) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 115454224334898) (lf 16846315731) (lf 16846315731)) (lf 3506553))) (node (node (node (lf 22541666230281) (lf 954870335869190202) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477723149) (lf 1004396184519131144) (lf 59927477723149) (lf 59927477723149)) (node (lf 2072795) (lf 972854491231961100) (lf 2072795) (lf 2072795)) (lf 1958079)) (node (node (lf 13892706443) (lf 6862891440528599253016) (lf 13892706443) (lf 13892706443)) (node (lf 11658900736126696767516) (lf 1564722) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7047274567) (lf 118753161789460) (lf 7047274567) (lf 7047274567)) (lf 3473695)) (node (node (lf 14563877001) (lf 8855211866882985787432) (lf 14563877001) (lf 14563877001)) (node (lf 14027366541) (lf 945863680263340100) (lf 14027366541) (lf 14027366541)) (node (lf 16980484269) (lf 13153894450) (lf 16980484269) (lf 16980484269)) (lf 3211609)) (node (node (lf 10805813401) (lf 9298276008120105762874) (lf 10805813401) (lf 10805813401)) (node (lf 64327403610133) (lf 129751499767816) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130803) (lf 1062968266563715122) (lf 16712130803) (lf 16712130803)) (lf 107214061027363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878294296783290396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239321546759) (lf 138552290541646) (lf 30239321546759) (lf 30239321546759)) (node (lf 9076798002144061571222) (lf 8560172030501967134728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615707) (lf 1044949469739221052) (lf 8389615707) (lf 8389615707))) (node (node (lf 5033287691) (lf 1135020368882270286) (lf 5033287691) (lf 5033287691)) (node (lf 11437512784544503578646) (lf 76972189777932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12987084341976450662480) (lf 7748524300655548481548) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 17248952545)) (node (node (lf 936836693155233932) (lf 136349643374616) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 614467) (lf 14496292952) (lf 614467) (lf 614467)) (node (lf 13282196222757368004648) (lf 1062963868517138452) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3522871)) (node (node (lf 33537051025429) (lf 95669054717996) (lf 33537051025429) (lf 33537051025429)) (node (lf 8781650092566125297806) (lf 1004418179583852624) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084186217) (lf 127556503011396) (lf 70926084186217) (lf 70926084186217)) (lf 3178857))) (node (node (node (lf 4630683653) (lf 1008913530189774888) (lf 4630683653) (lf 4630683653)) (node (lf 162734700568584) (lf 136354475212896) (lf 162734700568584) (lf 162734700568584)) (node (lf 136903762043093) (lf 909804095509004300) (lf 136903762043093) (lf 136903762043093)) (node (lf 70926889558125) (lf 7674755369545411149892) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 9887652997286160605194) (lf 7084234350616960499728) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 2039977) (lf 111057050353684) (lf 2039977) (lf 2039977)) (node (lf 876579) (lf 8707908114877520871436) (lf 876579) (lf 876579)) (lf 3326217)) (node (node (lf 83418980732527781374738436) (lf 100066027552796) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12027736546106338197510) (lf 114355585286194) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 882796790993535014) (lf 16040960235) (lf 16040960235)) (lf 3522881)) (node (node (lf 188431) (lf 113261375242286) (lf 188431) (lf 188431)) (node (lf 16175079633) (lf 630578715964833800) (lf 16175079633) (lf 16175079633)) (node (lf 1153054011731837136) (lf 127557442535506) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3506545))) (node (node (node (lf 11208302727) (lf 878304194132918326) (lf 11208302727) (lf 11208302727)) (node (lf 96218878664843) (lf 9298276022413756923988) (lf 96218878664843) (lf 96218878664843)) (node (lf 12765696389844702937114) (lf 114358605185036) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105591) (lf 972888577971781706) (lf 2105591) (lf 2105591))) (node (node (lf 1140973579) (lf 7822284257551779889168) (lf 1140973579) (lf 1140973579)) (node (lf 35738222026797) (lf 1004418176765280294) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047258181) (lf 13556596756) (lf 7047258181) (lf 7047258181)) (lf 3408153)) (node (node (lf 14429642887) (lf 123155772080156) (lf 14429642887) (lf 14429642887)) (node (lf 129207314800843) (lf 122610042732604) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788191944845590572) (lf 107763548586026) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342667)) (node (node (lf 1826959) (lf 8265006138411358617658) (lf 1826959) (lf 1826959)) (node (lf 8929206034056162730178) (lf 945830694041583624) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867109) (lf 891820483057057842) (lf 68727597867109) (lf 68727597867109)) (lf 3375485))) (node (node (node (lf 84122371432583) (lf 13087801408) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906218125) (lf 74773166522376) (lf 15906218125) (lf 15906218125)) (node (lf 2072801) (lf 909804095509331980) (lf 2072801) (lf 2072801)) (lf 8658067569)) (node (node (lf 1187857) (lf 9297861658262689251352) (lf 1187857) (lf 1187857)) (node (lf 516155) (lf 778300) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 107756703416340) (lf 16577798375) (lf 16577798375)) (lf 3309863)) (node (node (lf 3959660571) (lf 102265856147496) (lf 3959660571) (lf 3959660571)) (node (lf 1941701) (lf 1062957271447494724) (lf 1941701) (lf 1941701)) (node (lf 7584210991) (lf 15570108466) (lf 7584210991) (lf 7584210991)) (lf 3440987)) (node (node (lf 10805780625) (lf 123158187999296) (lf 10805780625) (lf 10805780625)) (node (lf 14295916741) (lf 936823494652870664) (lf 14295916741) (lf 14295916741)) (node (lf 16577880247) (lf 936856480001851452) (lf 16577880247) (lf 16577880247)) (lf 878301992559493136)))) (node (node (node (node (lf 1597573) (lf 927848736091652124) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 131955623329876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53332287348821) (lf 8707800026287440527368) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980599019) (lf 1044950569250865212) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403029131) (lf 1080980471888609364) (lf 10403029131) (lf 10403029131)) (node (lf 1107989974220062870) (lf 1004417075508805644) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 106390194929471083827036192) (lf 909804098328018956) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3162371)) (node (node (lf 1543675923) (lf 8855392002071987912728) (lf 1543675923) (lf 1543675923)) (node (lf 1663171) (lf 15571083368) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465828) (lf 1062977062656868372) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506491)) (node (node (lf 33537319477261) (lf 7822284272944942678060) (lf 33537319477261) (lf 33537319477261)) (node (lf 62128917192783) (lf 122609506091088) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992464) (lf 118760544075846) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3342697))) (node (node (node (lf 1155205) (lf 878301994438541356) (lf 1155205) (lf 1155205)) (node (lf 11342766217) (lf 8043735292514105196622) (lf 11342766217) (lf 11342766217)) (node (lf 123709622493337) (lf 1062926485121302540) (lf 123709622493337) (lf 123709622493337)) (node (lf 14020102025499227619388) (lf 7969930296323065118788) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 95117487743115) (lf 6862891436130552741904) (lf 95117487743115) (lf 95117487743115)) (node (lf 1531963) (lf 122610042732564) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 91262820859924) (lf 1990885) (lf 1990885)) (lf 3244301)) (node (node (lf 10182981046451145187332) (lf 8264979100320919928860) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 963883583311200390) (lf 127550328660018) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943787) (lf 972868784883204134) (lf 16040943787) (lf 16040943787)) (lf 3227973)) (node (node (lf 1319063) (lf 136351119769646) (lf 1319063) (lf 1319063)) (node (lf 1080987069898670224) (lf 7231754255613330292744) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986913395) (lf 14496464984) (lf 7986913395) (lf 7986913395)) (lf 3228021))) (node (node (node (lf 11208417415) (lf 963877534855512118) (lf 11208417415) (lf 11208417415)) (node (lf 1053944579064430763) (lf 122606687084582) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16846119115) (lf 129751768203276) (lf 16846119115) (lf 16846119115)) (node (lf 2056439) (lf 972891876506665040) (lf 2056439) (lf 2056439))) (node (node (lf 5301723147) (lf 116557896908816) (lf 5301723147) (lf 5301723147)) (node (lf 68723570860077) (lf 122606687518758) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906709733) (lf 15570108436) (lf 15906709733) (lf 15906709733)) (lf 3522841)) (node (node (lf 18143619751945) (lf 8043708243428550230044) (lf 18143619751945) (lf 18143619751945)) (node (lf 15906513099) (lf 129757338239036) (lf 15906513099) (lf 15906513099)) (node (lf 139104127639725) (lf 129753781469226) (lf 139104127639725) (lf 139104127639725)) (lf 3244369)) (node (node (lf 4362346525) (lf 113262180548666) (lf 4362346525) (lf 4362346525)) (node (lf 8929206034056095482002) (lf 91268592222216) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724918087124272316500) (lf 1062957271447273522) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3539325))) (node (node (node (lf 92919001391241) (lf 14631329882) (lf 92919001391241) (lf 92919001391241)) (node (lf 11142328850567594819598) (lf 1004418174752014344) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2072733) (lf 1062926485121630220) (lf 2072733) (lf 2072733)) (lf 8658034785)) (node (node (lf 44531361882121) (lf 100065759117336) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564859) (lf 14966882372) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 7785119764) (lf 16040911015) (lf 16040911015)) (lf 3244331)) (node (node (lf 10537361555) (lf 7822284270745919422504) (lf 10537361555) (lf 10537361555)) (node (lf 1062963874826322060) (lf 1004413780866187334) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16175194347) (lf 13288128572) (lf 16175194347) (lf 16175194347)) (lf 3375457)) (node (node (lf 15100813457) (lf 8855392024062220468288) (lf 15100813457) (lf 15100813457)) (node (lf 48934106587207) (lf 882780298319200264) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 107759924707388) (lf 2039929) (lf 2039929)) (lf 878287699444989976)))) (node (node (node (node (lf 1204363) (lf 1116999920441557020) (lf 1204363) (lf 1204363)) (node (lf 1035927981531660455) (lf 123159664394326) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 53332287348761) (lf 8707836055084459556872) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846315707) (lf 1062968266563715132) (lf 16846315707) (lf 16846315707))) (node (node (lf 13624500363) (lf 1117012567442522202) (lf 13624500363) (lf 13624500363)) (node (lf 2039991) (lf 122604942688268) (lf 2039991) (lf 2039991)) (node (lf 843877) (lf 8707800028486463782924) (lf 843877) (lf 843877)) (lf 3260675)) (node (node (lf 5570453523) (lf 9150593950447406153752) (lf 5570453523) (lf 5570453523)) (node (lf 1459212463387459588) (lf 1564788) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1117024664621465768) (lf 11140481062) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3309885)) (node (node (lf 10478020867438799962124) (lf 119858310889516) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1513271053890756686) (lf 1062972121699680338) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507192107241) (lf 118760812511306) (lf 132507192107241) (lf 132507192107241)) (lf 3260781))) (node (node (node (lf 1543577607) (lf 1080971124496269356) (lf 1543577607) (lf 1543577607)) (node (lf 1908905) (lf 9150566958536455831630) (lf 1908905) (lf 1908905)) (node (lf 1008925627905638552) (lf 7305658327697637818380) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 140754468946156) (lf 8560262135479863541828) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 95117487743109) (lf 92368640737296) (lf 95117487743109) (lf 95117487743109)) (node (lf 67623924949035) (lf 1004396186532397094) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 882798990016725012) (lf 1892547) (lf 1892547)) (lf 3457297)) (node (node (lf 5838921751) (lf 105563585773596) (lf 5838921751) (lf 5838921751)) (node (lf 1663051) (lf 122608700391484) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 7969876236634862157862) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162439)) (node (node (lf 1269911) (lf 116560447045686) (lf 1269911) (lf 1269911)) (node (lf 102158438020456222141603906) (lf 8707493781512778776584) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896979) (lf 107756703416370) (lf 7986896979) (lf 7986896979)) (lf 3252619))) (node (node (node (lf 1122313) (lf 1116999922186387510) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 122609640030271) (lf 1417261) (lf 1417261)) (node (lf 9224371956382669815962) (lf 891789696731332620) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 1044953868591235160) (lf 2023663) (lf 2023663))) (node (node (lf 9731956871) (lf 138548129792016) (lf 9731956871) (lf 9731956871)) (node (lf 68723839311901) (lf 1004413778987139114) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876165) (lf 108856349179924) (lf 1876165) (lf 1876165)) (lf 3490077)) (node (node (lf 10330573015638421454856) (lf 9298167905236374257692) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1663117) (lf 1004413780731969604) (lf 1663117) (lf 1663117)) (node (lf 16980517101) (lf 8560172049193664806954) (lf 16980517101) (lf 16980517101)) (lf 3277139)) (node (node (lf 6509830169) (lf 138550948364346) (lf 6509830169) (lf 6509830169)) (node (lf 46734814781461) (lf 9127297032) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 1062963868517138482) (lf 8121147479) (lf 8121147479)) (lf 3441023))) (node (node (node (lf 756688309946753158) (lf 16913031292) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1071961176664260774) (lf 76972189450252) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778331) (lf 7674728317161321299980) (lf 778331) (lf 778331)) (lf 8657838145)) (node (node (lf 79724190736521) (lf 105563317338136) (lf 79724190736521) (lf 79724190736521)) (node (lf 1441187619047702560) (lf 13556768842) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 9076870068535266164902) (lf 945863679390810132) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162419)) (node (node (lf 12550627475) (lf 117659019165736) (lf 12550627475) (lf 12550627475)) (node (lf 61028197556295) (lf 1062958370959122502) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943823) (lf 14496235580) (lf 16040943823) (lf 16040943823)) (lf 3490145)) (node (node (lf 352291) (lf 9298167925027583557696) (lf 352291) (lf 352291)) (node (lf 103367511432038939215151126) (lf 972852292208787464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710259515480) (lf 1044943972181000252) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 13087473688))))))
set_option maxRecDepth 524288 in
private def p22086 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0a226c47f08990ffe24083fe880312042004343861e0d0a1a3c30f068d0d06187834087870c441e1449388fa124a247c47d091d124623e849099ff079467f4f5584663d527a8c2351ea13d2617b8f4886530c4c1944f2585ee3c9277bc1e31ded3b0633f8ec09e0f14b47834e9b86163a6a75ac30d1d691c2617d87089d170bdc745427f85f609fa142c2fb05090e4e245839286a30c5c1a8438d89160e321c5c48b07150e462458390852f0be414b43cf86320f3a164c2f705910b1e17b82c687af0c641eb43d186320f4219dc3150675104e244841288231224208440f8912103a19ec31506790ce618a8338866b0c5419a4337862a0cda1eac31907a9102e244840a881b1224206445f890e117a69fc3151a7d3cce26e8f329e530c647944f7383d63be2777c11b050e3bbc09a4f718222014c1104f6f82ba3db63bd86d18f8a1b42140c21d044613dc140407984fa03a407080788dc71b8c0d94f6b805e0c8a7b4c1351ecf3c1419146f18f8a1bc2385c7c50e1516ae2be85aa9ecb09341634f6383de04427b0c06717bd3d7e2eb83231ebb1cec3dd4f5b82363cfa7acc1eb060d07c60f883069c731b2c3dd4d3f80b613f419e4d1181d20394011432386160c8a680c0170972082267fc47d0cfe124a65dccbb07b60f9c1f18cfe997732ec1f083dd1a0132ee68883e91c7132e665c8d3f07d232ea65cc3e707c632e27abc2fb01c21c227aac0331e563d4e25982089ea313cc771801104453d3e0c280dd03a13d3626b851c9e6f079479b4f4b82ea184c1dd844c9e93186c164449788fa125a194c03506513d1e279851c9237109c211841912353d162bc8577098d3d0e3bd87c38f8a1f0a7a0c47d03b2124a5decc01177a06645e8451989e61462781c4df1e053cfe185802f02663c141914f3d86320c4c1f94f3b957a2e841ef8b729b63364c66d83df1b613ce6487806711b93cde23e867f09263b1403a4f35862e14f42634f33806e09bc1044f31897e007411142cb85ee0b2a797c017003a01e2796c489090a1102795c04f04453ca62438489079d3c9e27d84f70cd10a1e10082869e4b186c1654ebd8d063af21e9c31907a53c8e3ca86ad8eea1ab2790c31509e20ce278fcd9b1b420dec6d54f1d992a325c1bd8ca08f4f13cc10f46f98f4e1be278dc0d304ed0b3617b82cc9e3307a4061810e85070bec1414f179886311c1318c569e2b133c2874f1384fe3c462c28581098d0c7e185831e9e1f108420f8a2e9e1b133c1914f0b805a0c92784c1b5037e05a2783c1ff0122092a192c4d306491cee3ba873a8d971dd43654f058e7a1b3639186cc9e0700e41044f01897612f43134e6f89fa39ba77fc42309251a4e34981f9060d3bf62b782f301a609d277dc0e1021d3be63438306860319cc1804ef788fa19ec1ce84949deb07d41834ef38616134c1904ef181123ab2742c4d11d093bbe08986c29ddb185434086689dd70c54245848906791276349849c9dd3180c30386689d1f05641f381328dff16f41f3811b0bb23a3c14441138f961bfa086c11303720432773cccb02b2363224ec48503f21272147c2f1051d3b96014832100d21aae35587349dc7136c1044ec185da3b02770c02906413b7e26d8edd84d23b6e01b82089db31c9476bc7db0df13b560dd81cd02153b4e3bc86db8fa61b6a30ac6170c2a131a768c1f51d9f03840884ecd83ea044a227c171089d3b2e2b7859a9d9315bc1068276871f122c076838e9d8f11f40f28ec1092a3b16396877f8f021dfa761c2f11d8307941824ebf85ee188c75ec5770cd13aee0708eb983ea0422754c4b11d52153a75bc3e9023604d275ac4eb00920cc2759c09d097e12ec12e817f00451aae3e686aa9d631524757c4ab0bb13ab601280f701593aae2588ea98f321f2c3c24ea78b223a96294854a8d9314ac132854a8d431ce435086c902693a8e190854f1d431cdc3cec7bf0f393a7e31a85d89d3b1a843dc85d88e931d243e587329d37135401783e906493a662d1859f0cd13a5e1f0811d02693a560ec81b309261b843ed87769d271e9436446b58e921f2c35a4e91827a177c0af86010f8f1b543c087c68f830e9c3dac57b0b5d1c262be82828b670bc409d85e10522180438487db0f81020604c80ca80ff0204008807e8aa3121424e429389e608e4149854d80ae088a250c551094215322d6c5ad0ca216ca352c5290a9d1a6e26686ab0d5a1a6c35287b50f2a175c253850e9d17188c1644007800e00147454e8f8dfe1f2c3d9438f8b0e0e3a746c2fb050139f624585870725002600480031cf93a2e2de82869cf3122c1c746f59cf21bd23d3c7db0f4d1cfe3e587488d331a6439f4e7f800e001473f4e898f961bd2743c7410e953a1631a854e9d0714ac2948d5a8ebf1a843af400180120004740c4e7065d1e4634d87909cff0ae42de82888e071a8438147418d361d0273ec529068939ee2a787491cf31f2c3cc427d85f609f2376c7cb0dd939de18983288def1c043df86f69ceb1df435fc7ad0d7d39ce0a5814f004505360a68149004505060a1814100450c1e17a83069ce3034c07e4e6f80b6088a181c7110fb61f3a03ac2ed060501c60388075004524762128423082e2472736c6550c9a05ec1654e6b9b0616446c04e699ae216446b74e678caa194c029805703a1399613382631885) (ReplayFast.packedGroup 6 0xa4036901d8d560c7a0bcc0dd01be008a0bbc17902ee402e039806f004540162f982969ff7179409f82908183038480580c11ff640127c3c13d0bbe0ffa733c70b0e2919167c3870c8a4305bc16c85211f5d030680580c70181164e3bd877d0f861eac2c986008183402c06081f5060e0a9c070900b0132406414c8f311cce40740bf8023009e40122c9c6450b2540760fa80e12016026415390190532096c25d8f2b200b0dac7684e678c9a399c11182cb2009406e80a870f8e1e1e0a80cc2830ca20c1a80bc1d902e23b4e7698492a0170a9c80550158276178414850138842109c52250119216403e7878a1ea0034004487500b9d763bd407082a9201540360a88412a0171944141804f006601f2388c1df0e2140260ef815ea00f401c51184291211401e20e841f121d3ff609d8ffca00b12ec12d4121824604840e85003884a2862800c423120d3ffe009801900f93ff633b81df08521c427fdce8d04fa161415382991e553fe617b817b03a13fde0bd82cc9feb161c07683909fe70b0c03a8ff18e261c9a7f2c0991f2314cc12c4efd83ca3e4273ac1e11dfa19f476b8725060914867f2819e8a3f147c259852081f739d407d42178082085a7f3c5871fcd3fbe30786388d9f1c4c3674fed8192068a7f5c15108213fa60a384108c971c3c3254f1b8ce23c6a7f3c0ed050506060c081d09fcb1b7c38b4fe38da21aca7f0c4cf06411a8e02084e90d453f7e0338efe849f093c7464fdd89fa016c19d4f7981da3de27edc02d06423f6605686bd0e7937c63c8873499e3388467883e91be13c4e78984929faf07040884fd587720fca7e9c5610b5d3e3e0f28f8e9fa303740874fcf896a09627e6c12b03353ed63b6877881fb019c07e4fb19f6a093418381b503723ec23b1c7630eee125a7d6c6911de93b260b78fac8df315bc76486f90b313f2e0bb817900453eb616c8fac9df307d477c4fc98d7a1e8a7e3c2471a993f162f686689f8707ac7e0c691060d3efe31a8c589f7b1cb43bf84969f7700b40584fb985be0c02124c2d904913ede338849483e31a1c0f84fb5849a193432882cd03823e827d9c2451df93ec67d0865905993ebe0b78fad8c220b0a7d5c53304ad3ea634885b09d1f01d431c87b90e4d1c4624b8f6d02bd160613e82830b02096a2f1cf8102bd15ce312845e817f157426340b7817e02dc0114401827e1002160c5630b590926308816f05de19c40ec847d0eee1de438886db0f720b0c160819d033e18e431b8e8f011214ac2de811b0a961e6474481130dd6092414385e30ae61e1a7d3c1ef02113e961ce8f8e9f2b15bc7ca4fa381c23e861268e8c9f2b3e543d885989f3f1b6c3714f9d81c23c627cdc1b9038e05a27ccc04f04413c6e78d84949f2f15f42d443858ada0e1236bc65f08211906063810e8b3b1b5c3b945978b3a19042cb4f9583ae3e4e33e80749f2319fc03a4ed39da6067a7bdc0e11ef53e3e33f80751d8a12527c6c7ab0b353e2e7ae831c9f133d742ed4f878dbe067a3d8c72f0f613e1634b87329f071b6c3674f818daa1cb27bfcee500f50eee0b8860f077611327bec4950f5f1dfc3d74f7b8afa3a327bcc5871d193dde2ba82769eeb1364278851c9ecb32ec6d846c181fa1b042cd4f4f8ebe1ce27a5c60f08993c6e31c8f138f721de2786cef71dff39d407e46e78e761b9a778c7870eed3b96025804d03a11a8e35186e69dc306cc3c546c18d821ec2763c57b07213b0e26a8f5e9d7b1e94258444f8c1e113a75bc3dd19953a8e0178f5e9d2b15f413f4e918e321e0a747c63709a218e2740c47d1d2939c61858ea28fc70bec78946ff84021bfa3f0c30b1dc91f7e2108e908fbb009c74747db8cee3bfa176c2ed1d8d1f6617b8f648fa7121c7a747d188fe3d2a3e6c0291e19185e30b8ebc8f970bcc78d430185da0c02192c30b06491f161858ee08f7f099477847ad8d2216ba227c47f089d1e061868e808eeb19fc7614771805e3ada182c2ed060909d61798274849707fc125424983fe0922398c1e11ce1125623e8494865b0c341964331861a0cc2148c2f10521085e0fe8216842b07f410a427785e609da1a2c30f06890a26100828885ff0bb417f432186160c8218ec30b06390f0618883c0865f0c3419743bf86220efa1c2c48307091b8639886e08e5f1cc439747198e621c62387c7310e1d1b5e39886d68d831cc436041b38f0206ca36fc7810dbd1c8e3c087708dab1e0436a400f8e46003a390c7230e411af639186bc8d5f1c8c35747078e461c1a351c7750d451d6e3ba875a8d771dd435d46a78f5a1a9a3d5c7ad0f551bce3d686f28ecb1f143b240938fa6024a3dcc7d30fa11db63e9876c8e271f4c38947878fb61e1a358c7db0d611dae3ed876a8ec71f6c3b147518fb61d42388c7db0e211e963d287b88ed31e943b447578f7e1d5a3a6c7bf0e991c763df871c8d6f1efc35b47678f9a1d9a3aac7cd0ea91bae3e586ea8d2f1f2c34b475d8f961d72325c7e30c951e363ee864a8f171f8432547898fbe192a3c3c7d90c9512c63c484b08f0b1e1c25846eb8f0a12c2374c78d09611b9e3c584b083671ba40d946e58dce06ca370c6eb03651ace37281b28d631b840d940938d62024a353c6b30125003e353800e8d471a8c007469f8d3e003a34ec69d001d1a5e34b800e85830bbc16042c385de)) (q (ReplayFast.packedGroup 6 0x1106111829d053e11021adc4e909ce127c857835b215a0fc424f9045215d127e27384e9154a127c1f490aa893f139c27490ab154a00bc27384e909ca138c24f84a709c212242458f5f0bf6430401783230e721e942ec8f5f1232122423d848b1a7e295c3c4870b1656299601783230e66044c08d8287202a3cfa52bc48b091234fc3168b40923312242458a5d1a7e295a1adc4e709d22dec855835b215e4314552435b954a427427384e9215617f420a86610a02194c3068b7b09c20d6c53283ef123129960e581bd02d20ab414e90991e562b2a1adc313213a139c27490ab0bfa2dec24f84a70bae1eec36584e10cca196c3308a750b9204743ee813314ca00ac26f823d2136131c76e8f3306b614fa84ecaa509ce13a485585fd16f6127c25385d70f66044c270815914ca42645658b2b046e046c84e50c58bfa127c2538ea2a1871cdc3ce854896f7139c27490ab07ce2a9253ac48909162b3c69f8b7a94cb12242458a751a7e299284dc4890916426a860c335159508de11b8f2aa17f026412c50bd8b22152282cc1ff0996416256fc083216e2b7a024c37b00912b7e045808915bd42ee0c5862908f142e627480410452085285bc53304b53b160f28cff8cfe0c147628cfea16b1214244816708890ef634b83bd0dd542ce0778589076d39de244848707da39da0adcfe302b542c62428489088942be244848b09d2139c5aecac91a7e2d72856c48909162b4469f8b7ca15712242458ad71a7e2e0a823c02d01621af439e8320a02714cc2b447af8f5e1662350c6a1063d291e3e18788865f0cbc2428489148e107c525432f890a1224214901280930124275832e9f5f16ec8518e969e87411c3db476f83be170633b84931e861802022c5bd0d9a13541858771023617642eb81d302e217041448287089a0b6409d876f0ee61c2c38c86e1202a01147d75051890a1224243842120a142a62fb84449dd7014477550a780821a5a73bc3d11e52005425b8e76a133122424590989d3b3a7439c5077890e122c29ec09f0a7a0d421fece930e720c7a097c02b023a0c441ef812f1e150fee01790771d350e061fe83fb07020dfc77050a58032032a06cc485091210fa06bc0d701b21a5a851ce390bb141de83b873c825f3c1409747678ece1cd2395c67d0ada07841cd872b0609166e33d839d1dee1ebc2cd469d8d6e1a727c6c0410fc11cae7c6872aa01f17dc24284890852403a850c04f00f9427e08d8a8aa13b0a2c143509b952a34fc541509980a20cda47cc2df05b223e2747c6730c1e3a3a74fc52909a63a7a2e0c5c10c220a226f8cdf10a19412e266904aa12f0adc12d50958a3614742bd8ee8a127182c28e5091826a1ae674986b8a11f0dec83e508d8bfa10aa845c1991d2d42262fe850aa10f02140d9508581ee02ca841c08b015942060be845ea0fb022c83e507f89ce010c197507d8a520d12112c4e7044941ee5b681990f761b2c74b421789d2085a83cc4e70a1d41de3668132a0eb195c327863ea01b17d48064e7b811614a473d834484a7094c0c182c6a0e70a243b8907185b2176238ac6010f861c5236ec7c30db941be0ac806ca0db00341445067855a111a831c52b0a9d1f2639787c8a0731e5439d831c811b0a2438386e8808b07f40468045001d40de34b86c2a06713a43734f2384d240da74fc3231d42152a743c52b0a9e0b647834b6d87c216ec74f459d8b3a057a589c3df0645089602182249583139c534c5910a191e9e0358f230a1908961bd832e80132b048318b1314d22c4c004802920ce2b02004c7a706be2b041128afd15f22db45898001160a0d9c579400186f60024743800096db2c4c5b68ac120c629a6534802515092db65608b6d0052419a5b6caf306e62c62589cb1304622b02589cb1316d93d4e743834496db2db45608f5305f60be417b821f0976087400c825d04e20dbc5794b6d86e22bca589cac120c62db455147a78f4e2c4a5b6cac106361e9c5b6903314d21f14399811305ee0bec17c8227043e12ec10e801904ba2b64573811b163e2bb42de9038a06729a4560831b0f4e2db411287c50e7a1abc819804315f140ce560822515f201b40a98ac106361e9c5b687c50e6a1e4417c82f504620ad42fb903316251e9e56082f905f608e43d3506b89820972834c02906461aac0354f5385f20bec10e80111ea5419e8318a689ea70be417d8f53043d4196008820896db41945b684d5175141962678af2a0c708cc81550618e161aca82fc7c702b93d6e1f48f5aa0bb0224056505b8a7a027c12e50598a561baa82bc52d0689415608d904f20a738e43ee505188522942827c4cd209d1d163af8744a09f16f4825422585f20bec27e805b04494136273832c9d5b022c756504b8bfa0f9c2eb50498932111a823c79d0a9d40de17b82fb206d411601c84df1ced410e01c8e76a0830bdc17d8faaa07f04cc71c85d6a07b0ecc087503b811202c281cc2b9051140de04c8254a06b139c0218330a067139c78a50318b86047c1e0502f8b7a175a816c4d9065140ae17c82fb2047013c10e43ab8756408a763c3ad1d8d3e1e2108f86a0530bbc30887869fdb06e40e08fec91ab40a446a8a0b0736236246ac39d072e2352814c8db141a0e6451650278c2218e2127c0231a22093a812c1f7076a408e3478550a04306fc22f501f8082) (q (ReplayFast.packedGroup 6 0x231e3368429092522e645b88b905b2231a0d5c1ab1d913dbe89a9006916f0b4c16f88b68923079424b419b83be12440cd8f6ea213178488451578bc22312897c46307ae0fca801c1532002400c2138a14a023196432f912e93ff455c4854071830601c24e7c09d2021250e4a189cf05b227fa8b2c2d31265458e071838ca21319e488450f389a643ca8b0c1e503b2077c474515f884e1084508490f920e242420c890ea02314dc12e4fbd9fd6401a500c1e90186042227ac4f5066927460db8fbc928b28044a282d913a1401e8039010a26b44fc89a5149836e45226a1c4e91a85457648081d31285294e48d900114a526ce20e89b2a2b7031c086409784e20b2c12e4095812e02540e8405580aa0ce28a3c09d03a13f5e0da8fd6a007400c517458180260962181c1b7228d06ae181902683371de40d586db033503a600c80e90b01417e82f8600a2b3387c24c8e10a2af0e5c4825155806e02028a9c6590ca20dd431f515189da146a36fc3cd0b910c060f18399092d067609581dd05be0c04394872d0da21b7c0ce514f836e103a8a6cedb041200cc086514b83060962888d1110d6545260e38110a28f071c08743c7878e103a2bcc5790a3945167b684928edb14bc2b4419d833a05722c1c76d0f1915fe2c1857ea28719b42e885fea28305ec792483d8cb2197c1e385c8906f0c6418a883d201a20da0a7c40f0816053c19c513f86320c54205513d86ea043289dc9a1072e2662420c841098d44e6018807ca26f184c0ba844ca26b39cc20851318ab644c20a5c4110296102a899c09b04b144c61d985aca25f117c0df8412a25b077c09d8f6ea2571c4c3714f139e26409a894c3ed08253dc67cc8f709edf3dbc248512782a20a5a072c0e50b013ff60338ffca24b01441c6464b85e217943258ffaa2470b7c79b414b82960f52388c13b0e210a3e09d828e891f19ec2475121885227ca7f1cfe302b9447e3158786a23b111c1e28444a237104c88cc18702fe0f5236ac6d502bd445e3b68726a22b07dc1d8810ea227182c28f419d83560672888c70b051d40e62fb851e9e2b40e478a510f888e11141f5841280e305fc038510d809a104a885c05b044143f64868a33085228b2072c0e521f9442603a87c98f921802879c04121e5400680190008d531aa40354a5394a6292a883c04f009a0a5a882c67703be10a424b50a580224292881c36702213bf60f28efca2031c2c7fd50ff8762111a87ec09904f93ef60e381089dfb19fc7de8efca1f712641db50f982420f5a059c5e10c0102be0598003015d43ce01490f28dcf1b9c74d50f780a23c8287ac2ab0a3d43ce03586ab0f8943c60bd82ca8f531f0c3d450ef81c209f281bd037026943b60da81c1021143ae0f481a2a1d300bc1f490e78b7a3b0a872c5bd02360a226f8cdf10641438e0168e9ea1c313a428650df8f421cec83d50dd826a003405850db82362b2a842c6590ca218fa7d7c3e11f5d39c62698e708f9707843e54b13805e2c4a534c4cb14d141ee01683209f2b134483d4025804a421248ec67d1f29246e48d891c81f7078c07d4763883a1d8a7b5c4cf1ed5422e015908aa1b300b41914ac189962b0286bc4d30d493a9e2658ea6a00710a48014fa583c63e923edc47d0fb5085e11482169f73075c7dc50c983b23eda785c30b1e151f3618587cc9fcb00cc8644ec784da3f92569c0e31d8d036606c8ad2a1ab06d40e0810ea1a7133c3e250d187ca0c8a867c4d5064543362c082549fd717d47f550cb89da13bc334428f8bc20a3a864c2411dc5431e32f86590b923d12862c53506a14306121807ea15f11d423483d4a15b01540e850ab9b4a3b665f180f718a51f2e17f8ed90f9542760f480df03a1426e11e807ea02f13a410a4fb58916038c0e848039006131a529c5f72021247e23e848114a5247648e891f123a106c529457f8afe131a07dc0d3073a03ec77b42ed8cfe0bb23e9c09904b506060f787d32016121c0c04f5f83ee0ed408746418752038c0fa864096f70f9c1f28b7295cb0ecc2d74ad582e22b523e8c4170fa23ed42484ad783b2067256ac1d9033d2b463c1872f1d812b3e5c6907715c92b2e2de82868ec719dc0ef87631f0d2b261fb9030958f047408d8b32958b284420f8a14950719dc80b4441846601ea06ccaa5158a2b5422080d915923d7c267832315962b3c56b873d0d9a0dd4541908b158d2b165658acf088229d406c8ac91ebe133c191873315ae16ec5688acd061a0d6c29486eb04022b12568ca75061a0d6c83b835d157e416456a40d996f62b441f88b7b15a2121424480d91a7f0ac421e4acb88822dec5688e771592133c7af8e7715921224562909b090a2b5c2de8acb1e7d2dee69f8ac916f62a9269fcaa51ebe133c22083230e721e9469f509b82362b1284bc23d00f93d7e0178aa49a7f2b148278ad696f7110453a84150ca6122433085010c1a2dec50c8a2307de0fdc5674b7b95ae17f4568444196822dec1ec84850912121c69f83e907ca3cec56b8ba707a23ca411884409a7f0f642428489090e2b245b98b6904620f9c1e88f2916d6110600d84bd08812dee5a083df07c22dca5aec1a30c7e11e25a0c3d920892b2e0a990a91ebd2b0e0ac8f3e94eb12242458afb1a7e2b0a52bc5f702a6111248cc48909162d7224fc11304021bac1448523212d) (ReplayFast.packedGroup 6 0x1446288834307e2410a288cb21099a0efc2c88b0f090611f41cf87550f3617f43ad87950a1612942a5825f0a22089c21587590ed23c0c3b383e7155510ae2c8874d153a1d5439a8e9b1de600b45578a7e877f2c8458d8a8716de0efc1f48aba877f13345b7842b1746120423e831d0e661a643ae904d077e2dfc5ce84030e8611841f58a44950f0dd454340cb806e032a543cb1b06ba2a1c57a8b21099a0fa457f908d14fd2a1e58d8af506ba444459084cd063a1ccc34c875d209a0efc5498a87090242345c383eb212d2a4e549908d16e944465878b1b164213342158af4a12f100c5084b1b86de2c6a846c02d234e1d241904f4f82ce2e2e0199096962b12942a44a9d890611f41a0839f0e971d543a54767890211f4846434389be0d0a3afc47f08fa11a42388a2686870d0c57a474d890611f4888474388fe120450e4343962a2c8425b84c9090611f41a1802d08563d3c19087330e6a1a6439f8755209a469c1cf859109ba2e745bf8b8b1746114420183eb079d0d0e59084c906860f741df875f0e720c721a1cb21162a2a741ba8b21162a2a7425b84c90906120423e8343209a10ac8d583e91d361cd43aa839f0b222e745d18b7f08060fac1e78461148910ae240847d07c617f418e876708550d0e264848308fe11f43a186990eae1d34399839f064216440018343235146ae241847d23560e7c2c88abaa3571324241847f0ea61d5439f87350642000c1a18aae953b120c23e84dd153a16441cf87550e6a3a6c53f51a7890611fc8d34aaf86be2aba58ac4db16293d3e1ee83231e9e0efa8d4ca9d06be2e2a1dfc47f090216ec1df4341890611fc2948340a09b120c240904ca34f022c1a151118b220e7a7c8c26b1f213e9622a83d507a217b47f4455585be3e9227ec119022e046c88844418066013c22040bf8aaa02fa02dc05b09f9469628a8513098d13f627e8338a34717c420851a1897612d428e449d875e12728cfc92500ce23aa8cec96f00ce23ea8cdc1db00ce1f7a8ccc2230e1117162e385c50cd1465e2f686690b8e104a860c1672181465679084f100aa016c3845193874646463ab8736a31f08e47a34f7781b63dda56bc2df15ad179e2f485e7098d463615882ad0a3d45f60e383908d6b420c35a907ca2f717ac2084ff389aa1dc42de90a29f27008c688804f050501d60f080749d6f3adc8be917a8e57281450c88d7142e27ac4be85090e551f2625984bb0ad11c4e03d804b00a20e4237dc05100f50b0e3e483048187070406190ea84eb39ac6bd41ad8cb219342d741a78a2a144c30a41a5859e091c33e856f034a09d40d381ad1fe5069637d8ed70e261c9416181a51f25462e0f9843b221b1a2c2a841378d1216c2098c137000a04c24bcc4f10a352486169892092db248c4bc82d912d925861698960928724dc4a1510b946227bc16f894ea1a3009c8684b6d89a22db27cac02b1f290f1e2f683c6a1e3187c87843bd89fa442a188c31107790e062418380811b0804046509589164252743c2631d0d1be617986f8a1e701448864f819f0243cc5178417144545862cf9160a3133a8418e5187802a006c03e5185806646027b6cf6d201133fe67f9084a307014403e50f39f02108c879515389da136428d4f81942a286420e8a109d6f45ec1f183e519b51bce37887288da71bcc3694cffa2a633fc019856723010bfe0af8f8105fd36c6027822099030f846404c1d89aa00bc1f48c1c9b17362c75b8db0a303137410447af8d7a1e8c250448f8cf61ebc2474f7d81c2042227bc4f7043d166633d8f7d0b311ec63d8916ca2a7454c842517789da45da89dd13b134545fe4e8816893ff27fc4865153a2a6452e1b4810ca0af17f487347b18f62452a7c4c09120ad30767c48320982704741ef8f3e844313dc1104c0d80523b0a5eac0430fc12f3e6068bcb179e0f745ea4c0d981a0fa41ef8c1c981b304c1f08c0ca2fb36dc1f48cd4a2f7364c6c683e71995362e6d883e107d2362a8bcc5bb0bb145de26d851aa2eb285c5028397142945ce2848a2ea2e32f8c6d982291a51458627684d70a3543ce20c8a1ea0cf287c20d890a92ff26144c0841d12fd400e4c2897d0846260267fc23d19fe400c83382af08e611bc077810d06c608c411390f299ff400c1019067055e11bc153916100ee041423990011b6a36947f285ad1b6616444f88cff1459458611882af20060dc4833847308de089c07790f3855a40045f18db51a5243cc6c6515f805e0fa4761506788de11cc6a3c2af20cd35166a3837b1a8945768af893f132a0b544e54e659a9a09946c14d5784c239946ab48ed91da45728afd15f05b60b444c9515f92560b3c499510983ae4422894c447225211128aed16122b933fe8b78cfe921f243c8af8a190836288a8b7c1e503ba242a56bc17115ad27a64f789e913e1400e1b48375047a0432800d0012006242a8b6c67d060945ae2089006a29719f42cc4eb79d6e334a4f4c39713d11ea621489ee8b2b1ea42ca49e38cfa16543d88f9292bf3d248a58f2491db45840ee81d711d924de4af82d305be24da4afc9e305a2257a8b4c0c706ed3dbe22383c908893a46063911493cf43247488ec892c710547b748d391a60b4c16f893a91a7258c16889e6917322e446945378cce199429b825d139e026c0e85167873227a24d7c399135d)))) (q (q (ReplayFast.packedGroup 6 0x39f606a82ef02de221444b890710aa19ec4488e808bbb200c3bb84130bba1e1a442c3130632362a3f9c315063221944438885100222043e8812b084a220c896900d10a51fbe3f7900d0fe5229673e88a50cf622a273ec6750cee228a417c82f114a228c403889b0a12466a733c42f1bc9255e25c84bf0d22158c4ab488b87320e7444548199022403440c4e5f8c9a0c1a71bc147081937962f5913e8b0f17ac218913e81db161c18a831701da0e4a6abc57b071522662388814912310a420f8d57113217ac4484855862a0c6409d813d10a9355e20a841f227e224268dc0ed1cf9215642a900d1121231e2e383ce8e1f077c463870f051d34667378fe69a27079c7fc4cf7a24223fa678cff11f7118f631e863b0cd133be1ae8e7899db46441d04ce58b8a0f525d1c5af0b6213c47a64b9d9c6e395c1f48d0a9737076478d4b8788a6189a5bfc1f7221914be29785310cd12dd6214813b201129365558306949306dc0e3901893ef15f452249e58aca1564263495992b227dc5249123149925862288478928b251449cc96112720b7c4f2496185a225825b7c1f7021d2d9e6788b6719de0f8c67b4b6787ca0f9c6fb4b21a1aa025a58dcb1b1a2a0f8c68d4b1b87ca0fa47304b0f8a760b2a57fc4ab05112bd63ce84a0957746242504ab98c6a307255ac5eb081d2abe55783e307d2344a557cd1907ca397a04dc53301352aae0dc8282953b07cc2a84a93805e0c82543c5bd051129fe0168a55899e13a46f84a458d0616c22f2c0c71db515ae13490be8893193c32f85b084970ae4836824a813742dc12b809b05051006070828286570cfc2f2840107fe0cac22483930ad61e1a520c1d9092909b6299826d0fa515360a2854c947f3d9c0984a3d9aae3c5a51cc9651182019c4794a378bea449a515c5150bcd28a609d9061051d1bd6131854f0dea3c1a50ec16f05b2067a109c11303fa16f408d86eb0d2e084c5654a0989820f524f1c4891f89255e28e85aa923f12f425b851c922707a4062903c8f831a3c2b183af0b5d1e8e2dd811d207d1da6178813b0dc11d7e1cc90c88eb301043a6c4cf20d11d0e73382908d73095404d91468d1b114c1e7464989a6133c26a8e628c87133c26a8e5e8c4b0bec347857d0cd118867e581a28c2f00ac0cc80b08b0b1af429fc7a31d09145e34485ae885b073c24281bd091610ae08788d4881309ac8c0440783fe022434b43cd84be3f921e1c6b902650efe1bd83ab87ee281a1c4cfd90f890e1e1ee90d91eba45e21a7c5bb07850d2e1a58ced07ba33921a5c3e907be37921a1c3bd01da016a199c2fb0b0a19a20f6cf450b6106c60618f18835313c419a4187830e1894165407583621184241847d141606c420383bf06862c84324847b0352190c23e839503da0c6451583c5079a28542bf834b08120ccc30e84c7069e0e3c73c89b5039a038c33488d9070e28b43af846714621744517868d13de442c4f180750a821c9429f8ed71f650e1e23d847d0c2e1a2451885d1145d0d2e2bf838b07220d3c0e391a3098d07b60d88349090211f40f681b1077e0d0c59083950c420d2c22f81c11cf215ec3a18a450ba21d3448f82af22a10d2e1ca81b1090211f40f6889b077e0d0c59086590c3a0e2c278874d08c629120f6c1b1080e0e540f6834b0cbe19641c39021081d0d2e1ca81b10696071c1c4434b872a101c0f681b1081e195c1a58389869239e21a5c1c10712117a0f6c40d0816071c32f839083631da4240847f143a11bc3ac8407077e0d0c590839503da0f640d88315085a10ac1998a390e9a145c1d5857b036e39e4207834b0a2110b688685eb229d07b60f68407072a1d6420781b7221a11bc590847f145107b61ca8407090611fc327865f0aa206e40f68e7908d628da0f6c4070eb20e543278551036e103418a85f10bd617b42378343164211ac21687c08363120c23f8a09036e06e40f981ed082245ec32f8391146e28fc48989570256109c0d84a09a21a154432786510d0a10448be87c08eb31da423587590ed2101c1ca8a3d14720d0c2a881bb036e120c23f847b0902287450485eb22f6290430683330cb20abc84a47598ed211bc590847f0eb1290618c85c5072239e41e78333085928f63b4846f164211fc34587589473101c590847f072a06e488685510d0a28a623587588f83120c23f842b146d10b61a584c6880f10b423f847d080e289a3cac6890f811d365cd83e115711886240847d08ce2952203c42d090211f450f874d14720e541a18a290c420c543ca83950e9a28a451c8621080e0c541a186590b9215fa51cc39506861d342168a29063228ac20183cd0afe0e2a515c48108fa287a514c48308fa10b45054573830e15ca3a1c48108fa11fc2318a50885b11843a18b21085a10c4237847f08c21d62215c48308fe10aa3cac38b1cf2100c19981c10c3a117a310d0110715187630e8621098d191e2bd8e788363191c0d481b10c86417a3b3c0e307211d3623f84810e9a2874241848108fa11841a48a3c8e9b1d34590847f0f2a10b43b347958e9a1da623f847d144d1d9e218846f0eb3284c51585d114511d36590874d08a2120c23e84610692118c51c83e907ba2ad23a6c4511642120c23e835908c20d242318b6714720f84555451189de17b4263442b947e174452043bf8a222c841df842b15e9) (q (ReplayFast.packedGroup 6 0x5ac0fc80cd035e023c06980d501a21f9c423884b001e1c3c1958761206107e60ec813f0ce2124c3c1847d0ed221420bac2fd015204fc33881d909261dec368877f0f0611f40ba82150fda07e43b48299108d085609f867103b2124c3bd86d10f0611f418a831905e608547408769027204f41398ef50c9e104c14c885684e70c5418c87ee82eb0bf405487eb02ea3eb441f4215827e1fc40fcc1af019a031c75c805f02bd07c617e80a9098a12e426184bf109a210417981f101b6034c44686410fe907c609f81d909261e0c23e831506323a043b4813d03f2217a0b9c13f0ce20764249877b0da205cc338813f03b2124c3bc86db15ae07c20bac83505e615bc3c585df0bc220da01ec03d08ea1fda01ec03d08ea207a01ec1df10fe19c409f914510fe0c5418c803d201a123409f8445049100f60ef8671027e124c3bd87c3007a2dd4139403d83be19c423e813f06121c2c01e817504e604ec2f0828f016640540ae85ff0402046c266822909d201040138e970d861bb408986eb0926405c10a87770ae240a2139c475102105d62df85cb0bfd00f6385813f03be00f40b9c15d0276214201ec13f03be19c423e83d9004e124c3bb8783007a046409a86c3022605cc43b817510a208562f0828f150e17fa0b9c309062e0c642b9846510261f944088173214e405201ec76b004e0f6409f831706323d2c43b857308ca204c1508811205218041478769202a09cc271811b007a08a410a81350d961bba1ddc48d08890e9609f912285430c5418c85df0bc2206209fc42710ea105409f84170541047e2e1811e827f04fc43c42a3862a0c5c1ca8397073a0a8a152c67b072e15b431b413f892a106c240846f08d611c4230887f10e6205443b83bb083205c43b9887d054a462c42883b1074a0bc409f87f110e2075406a86e0883711ac3ff841b10e5125643a8427882a12546f284270bba1ffa31bc78b0efe29022eec879085221f2213c46b10e610546f285dd084e21f22eec415092a1ffa2d5c2ab10dd166e30786730c6d125618a83191c6d120e0e28668823f047c15c82890dee3c1a22fc2a910dd112e1bd907b0e9241f2219c17b058d0e6e2fb851c870b19c476942a390e2458c3f842a19e7a21ca124c313063236dc65d83f310e507e6806889c82d70bc4179884681fb0e9c18a83171aad02a605480c110dd02a643780a902d603f47e1881481fb0a2c0fc87f101da09240ed80fd102e208440e866f054e203c03382a30556207a07ec7f1055604ec0ed815305e20a2c076801d097e0c5418b83190d263d6445282a70c9e19343288223210229241418413019a20bc23e888b092a1ddc3be87510d621afc07e88311ffa22a207ec0fd105220ac4168833070a112c3b140fd83b603f2124c7f101da0aac15488011012202c2b68693100e0a9c12487f883f30aa41508f7303f21fda150c687003a12fc18382a7037246620fcc7f101da1a1c18382a703f105ae054886f0fe20a841cd829902d50e6e14c839a83f3076c0f581f9102e203c40d881d01aa019c4458f0c8737076c076881110a621840f582ab10be19b4153882300ce0a8c7e0885c854703541cd856d0a121b02150c86f03e20aa43fd42498a12166a0f8c29910dd066e14a822282d73dcc40840a990de1fc40cd80a903e205ac124829910c109260a980ed04920b64151885305423cbc7b088288547092434982a30532216a151c2d90c2207541cc8b9b2192279c2a08779048a1b6c13880a3143909263498fb103aa03b4432884f10d603541508399104a3f7c864416b83e202a47d887f103aa03b400e84bf062e0c6414582f102761a4c151824910ca21ac24180d5073243243bb86b102d605c4434845f0c9a1964153830704462aaa124c13b05e2097c0ea80ed061205bc16c84330fd2221c33885ab1d02124c769824901e616246bd90fb1afd16ae2148425083e22344408e67110510ce16c816f02760bc414581d5003a12fc24180d50ed21ac40d987d70db21c5c50e8ec90146091413882030a82088c8138e950cde19c445142a383aa223c43688a7090603540b783990ed21e0c88282ab115507c63f880ed03e20354154880083e302a43f881f105520a643fd41f181da0a8c7d881f102de0aa43fe42a3862a0c6423e84810906221c4008883086638da0f8c0ed03e21e0c1548801101a1a4c3af880683e30bc41458fb103aa131400e84b9098612fc18a83190e321b8409c813f054e088c0f882a90ffa200c7648413048a08e632f827e83e30aa440640a990761a4c3f880ed10f221c40ea887f05c202a41cc90c90ef21b6c50e8ad5062e0c64431857310ed066e437819b054e34020cdc86f0d0e0c1c0dc819b0ac21c242d582391e620a8c4ab419b90de1a1c18381b703e23ec423787f103aa03b426284b9098612fc18a83191136028c2338473112a11f444587f301aa066c4028809120e1ff43e886130cf615b477b82ef0bb9066e0cd8893112e219c42a889102e219ec1778e80833704ac212819a912b0754443886b100e225424180d505de05bc78c8f9f1f99226e4378687060e06dc0f88fb108de1fc40ea80ed06260c5418b831908ce11cc2b38377072a1fcc24180d51cfa21ac403889505de05bc0958f191fc6105420d840d11353c6618a8319027604f442d900d113539f673e888510cd) (ReplayFast.packedGroup 6 0x1cbc0de81c503461374243835d162e121423c85671fc20824399873d1e4a004c36683d115be42dc3a2867114e229ec53681990ee11d1634b840704022b72085c1bd038a068c245835d162e073c5448b3f14e62d7c0cc836902162d9407b88b5117a1b06114837b123114661b38b11039606f40b486530cc218343a84367839606f436087630e8a05a41b787450cb6194c2428489037a0714243863f06ce068c23c83ef200e2e9c5a78a9b174a2adc7ca8b9886cf136c33281cb0ca606f43308367060e16bc15a8519052d1d8e0de86c109b6194c18387632162054c3bb4779967e2ab45488b711f2a2da23bbcaa515ee2c8c574877389aa3d6a3b1c1cb037a19840b482b5231e0a5a360c65b038a0b2c0de860b05620aac3b986c103462bc475b87628eeb233445b88de8d83199426d8edb1e66194c1b580c70d811dce1b881cf037a04241b786650ca60d8c36047638e5e17dc3b184a30ee60c8c39c87a50eea2cf455e8a7b174e046c5614775894616f42ed8aa714da2cd40ac86408ee72dcc2de8b288ec71cbc2fb87630ee62dac5568a9102b2066447547739d862cf455e8a9f0ed7046c0cc86a08ed32cfc7618b5a8ec729cc7618a7a8ebf2bdc7618b22825f06640974751890a1224803474987e241123a2c3f1090a1224305843c8e63133c58946ab962e29ac57b8b110082133c86886ab0afd1b062d786c08e5f1cbc017802914c51cbe556802714e50ff61fe81328dfb0fdc37e874520611c96279851a8e330d6c844470f805e28fa350c02f0d411bf61fb8eb48def03dc1c446ef8c161112373c4890dce107451246e7890a28c2370d00f0bad1b6e2ec84ab1d091b06242848b0d81192e32589548da32d6c8178b268d83235458446bf883e2892358c0c71d711a365968b3106f62caa343cd3f087d0f462448487022a0f4456346738b6a16ec2de8f29166519c6020804314e919463418fd28c97459449f464191f2239c16988e88c6f0b4c79b455b8aa6156c22f4625877a3faa311ca07083e2412310c5bd09a218d429585d90f663a24089824a8c3b08fc7814615823a0f7c1e043c5878a10322ffc059215917a6326865901da16a22f3c0c521d505c60b88f4b222e3ee22eec3bd071e016a2e7c05101f9172e1ce81e31e1916fe2c88d7a8b5713cc278805d0045166626a8ea28b0f105c77e457f804e41ba00bc01713c915ce00b8a2a8ae3005c30e4511802e1442263c0170c4107b600b81ec898b005c7c941a7802e069a261c0170bcd12fe00b91a4817f005c05f4071802e01c225cc0170afd060600b8180892f005c8634495802e402a0bbc01702ed093e00b824e82f3005c0bc4491802e3c4205bc017016d120e00b8f448903005c3f1447f802e3bb223ec0170c29053600b814c8283005c0a04465802e39ca011c0170045117e00b84c6889b171c22983d688970c2c83d802d1f0910ee382875b07410bfe08d85bd011907760ee82fe884f19642d8441b8386120a179c1d905e50e160ec83848833134c22543a58b8e1a32195c1e122d90c662428624862f01d4558431580ea2c1a189c07516c50c2603a8b2e860301d45ca42fd802e3442022c47f00890bce3388f128567120432542a389a61522150c075169107960f283970b310a3e16381b51cbe0b2213bc01703de09dc037900b016e3f4213bc017021a3d8c06f80b684e713cc11d8f2a8493100c7ee421585960b1c29d90be835f10bc8bd415d894a430a0a8c65f0ca2183209fc5e909fd03f601a807a81db005c30f86232349036e2b185ae815307640eb81d511a101964c4892712ee448c4c5402182a217d48878fea802f02a4032813f0492005c01088790b0e10ec21a88750ffe21cc09e81dd22da1ca4368815d02562262054c86f05560082032c0210b56005c15180fc802f005c1578020803b3e840e087d8802f21ec076882700ca00740d784bf0446005c010831510a21fc45698f5710e2212406d8575041a09dc37e8ed70e161c947fd877510ea161c43c4017803a12fc1118021002e02a4437885110920acc106807d17ad03b603280210b5604fc00b801d01de01ec124802106260c640768879086a2f3c43940fd827e04a2032c06505620082032c0fd027e092400e81af097e088c01083150c1621ec41387ff10a23d5c0328849041a34940d7885110f63d5c424820d062a2b4c4388317076609cc6a284cf042909ce18983171a760dec69e4215841a00842fb84e70a161e3c7bb86990dfa440419841af853e0082094c67f025103f63f8882700ce1ffa076c7f103c204fc07e867f092e06bc3be88710d7e03b4398884883f30ec48ad41f188c2189a0d7c0d507323bfc180417583823c920b9c5cf0b961b9a010c021110a21ca0b5ccff0b5d04a6568849081fb1fc41cc839d10e203f443d408f8cee3d02010c47308d621fc23a8815004221e409f912308bd0086010846b10f100f634783b50b5d00863ff887f007a00841d2886f08c6227c09f867103b2124c3bd87c30e161b4414c8859202a2dd40598229054e20b2010c13f0ce2076424987830e5e00847dc886e80430bf405481710c1e04fc33881d909261de43dc80210986023c12f82e104b23b4c31c82651a99023e17e80a902e604a4093860f027e19c40ec84930eee1dac0b8844d089e1dec3b2847d07b20c240f881750532))) (q (ReplayFast.packedGroup 6 0x18540e9844f027a16720b9cb01070e036401986650ca6042c1ca85a9039600bc58b8fe10e6e1e7439a8791099e0d6c0e282270616122c58e85911d4e14a42a4850b04be08242598eeb16462bec0b9837b11110e1e0e5802f162e3f8439e86bd038a089c06c8b011e664614544825f0116185c57841c5839600bc0e283871fc22c5a0e2c0d9038a0f421edcacd20ee2afa1e8c7350f22105c57d810b162e2b04399873f163a0364019810b06ba2c041bd823d1f12102456d438781b207167f2824103890cbe52e81cb07d2135439c87a50e7a1b343998113005e2df41888b2b0b7a1dcc022905122bd071608583950cca194c242848b130225ec1cb80db1305042e0e2810b01b242d4588431183960fa4017831b090a121c1dc8e9722f20fcc85d41c585620712152c02d1d8507160e285f70216072c06c805f090a122421f860b07b22c5c552835b099e00bc19187350f22142c155829f054a242c4f7916f0cfa0c143968a1f027a1b52152c10b01b2017c762867b11fe1c444dd41c59622042e0e5831b07b60f441fb82a506222c2c0e2832f005e042c0e5831b038a03642428489090e3c3c121851f123e16941eb81151e7e134c26a8bac865f072c18d81c506d6036433281cf090a12245408abd154e00b42de8ec30bee10741c3824304e6270c4bf8aa1041a0a0c4da431187a2072c5cb8b31156616f43b9842122bd0a9658b83db07a20fe41fb81cb06362a945bd8f6b0e7a1ce439a86cd0f4a1e44188842503960c6c5528b7b005e2c5c26784150ca6198430682a5167a046c0998135084210b2152c1cb06362dec01784cf082a121423d848b0bfa457c38c85b90b6a12bc1f98a5f065e28ec52582a5147d12be0e5831b16f600bc244848707ae045409a842d83321b42212ca9f209e2a2a188c1cb154a0f4420a8653090a1984306836b1e1e0c421edc3db082e2de41b58a94882f426406c43db882e036484c8b170396133c01683db06461ce43d28aa51706413c59544178396036424590f716f20f6c1b58a9506aa0da45bb8b8101163c2c0e584d3005a036424584850e7a1cdc35e879d1fca097c05690b31d490f462428489143e122424283d1200e0f4424284891f02288c23a84730dce253415489ed05be3e3a1edc1cb063607121e8c48509120aac50f82ed13d9072e57b836f15ee0d8c33286530b5e2bdc0e5837106c610b20e5caf706b20f6c1b18b9717262e145c884d10a52072c1e88b8e87b72bdc06c848509120fc40b3843e83972bdc1b18b970b760dc454b80d921322de41fb83db082e2c5c8168ab3023a00ac0e583c0882f105457b8363172e194c24486610a0217f43068a2287a30d8c06c909916f20c3473b83ef156619cc5988b91205a080458b835b1d7a412a1c3c48509120a7c14e9006870712f425b851a8703270c10689b486cf10744d9820d13810d1607b87e086232e5c3b98b30839704742dd83d90ec21d7436687b30dc204ca0e2cb7b157a2dec1f18aac82db419c20b84251211042e2fb8b230ebe16f457440d98216089c11f8aa5046203640e28b17099e00bc18d830b03fa0d6c23d8a6b14b21aac3388b2307d2433c83487330e7a1ce439a86ed0eba1b3435787a50f22405c10b806d0a1e14342b780d30bc2054c0ab81550bee17ec27e8f2d0d2e04d41f5816d16163b848bc860f069d071657b810b047e2a941b7822703960dc40e241cb96462c5c53586710396194c2428489037a19840b48b110c1a246c2fe869b0afd042e1a28311021614640e2c1c507e20fac3bc8b72868b0c440858367162e199432d865309160dc45b88b3f14e618fc5b9863506d60d7c2d48b6516be16444c686c114850c461b38b17154a042c18886530cb618fc1a283d90a320fac1c08415158e2c5c2678aa5005e194c32d863f068a0f6419187390f4a1cf436687330226028c18d830b0cca04d41b5835f0b520e0c5ab8b9f0b7641c41448b3a87071cdc3ce838317122d345c785290c6a42f21c1c73d0d9a04d439c87a50e661d741ad84850b762db41a78769168e2d2c54185290b2222843754381899e00bc53d8bad17422d6c3e6811d0e7a1cdc366879d026a0dac1af8b97171a1644753852905c215221a2c31b090a122424384790316032476d84b707a20f3c35083e91e750c460858311038b196c3298485037a07142438b5c86230d9c58b84cf154a14641ec83eb0622427c54f8a991e7e054c1c04311862241dc1b38b1702160c2c28c83eb07b20e0c39983870ce22a940178345023a101c56d438786b629ec53b8a7914ce16ec82c43838f9a3c2c53c431186ce2a9458b810b07b214641f583108703121424485bb2152457a1a2c51907d62c2a188c02f0e6219c43e687330e7a1b3435e8311033204d4006811d0c2e099c5cf43118eba1cfc267802f06b6296c5ab8b4716b62d3483e808b0a5216ec08e83871d2e0d3c30a831122be04cc336862b03a606340fe838114e9042e28c8367154a2c5c23d854106ba3ccc1b7872f1512042c18584cf0e8a0f641f587310ce21f34399873d0e7e1d74366875114b62d1c5ad8b4d011616ec08e83871d2e0d3c30a83fb22be1a5c336860f03a606347f781550bbe12bc0fe87d50f9e1e1c1a28a75070606ca3a8c199158e04d2398ca7114f629dc8458f050e611d161b38aa51e660dbc085830b1512) (q (ReplayFast.packedGroup 6 0x194e87690ea8c7b026410a825489f71374809419b89f6066a31cc6810c7d18ae0bf81728c47006c26245c58c2a171449f461585ba0b6c4aa460f8c1e0b7416d895c8c1f27ec17089408bff33b486945eb80b637aa21dc43b1595178e3ab87008bbf130c0e745c585c227d22cec4cf1be1043e0fa810e8aff010427487a68af707bc08745758766453426d91308a1b012c89244ed80360f5a216c1bb039a043a20cc41911810fde327865f0b5d08ee01586cb0d76437207ec35906de090c07e804d04760d8c7f2902d018e03bc87b842d07ee0f641f783f104be43dc27685750a1a31346298c51077e312a2bac59d1afd14360cc857b0aea046c6b544ed9b5236ac6278d7b1f2a368a11dc24300fe40b41b1846b1fca08ec26c836f07de11d41ac82b10a3a147c27084ed0b121eb414e850d0afd16ce6bf8c531b6e36d47ca8dac8aff097c6ce8da91a4e36ac6d181fd0915106620c89988a1b08ec07e804b0afe0d8c280805f11aa194428644198732268211dc04f09e608ec20c43f784860fda2ccc5eb029d0fde1fb807f02ce43dc07e804d085a16648168cd5199a0fbc1ac8cd3077e333a1fbc3f71fc916766bc8d7d077e35da1fbc0fd00963a44816806f21ee01342168599199a1bbc66a859d143e0fdc1f78cd28b3b188c1bd8359199d10b681684d9035e10b428e83ed09de104a2ccc36319a1125e24b85ae8aff1c248a982828af704740cc857580564244057452f9c320efc70045218a720d4222ec45d0835146629586f48a1b143428785190a4208b445f839912f514864628399137908b6106822c8a3326bc461450fa2ce2332286d10b130223644e18a0b136a27bc10685750f9513f646f8a0f073228c2257c2c504b9122e294830f09a216ec7558ea4821715c4085448985ee03b40de43c380560f0c841448786f61ad2242c10f21aa04940bc40fd806a01f48c6841909e613b425d803500fa03f41d98f571fca158c06382770b5e435400f864d012d11fe0c1847b82fe008a20cc03500fa0ac420c435389b2112c01a842506a60ea41c980eb00f5112e2bd9150885b468c8bd8418875b0eb43da442b980a03dc709432b83de03840b941db80ce076c2f1832a845b08b43798ec0884b1d9c389415b85e204ec0ad44219e6a14cc1bb441989b21472203c4d712f106ae17e828480af015c0298172808f135401685bd061a046c1f48e9b0ee61024399873903a63b0c0c681130f4a436c14485d902761844336863903561ee420380470dc5105e01486f688130fa43b88f05219d0e0617d82f9070200221fcc4290cee02cc3e38b74808b01142ff43db808a14ba1e8c04519c90f360228d1286b7011431e433f808a1ae2199c04506650cbe0229196812b011404a4323808a1712188c0451efd0bce022909c851b01148654211808a3fe2090c0450241083e0228ee483ff011479341d1808a3ba20e7c04508fd072e0228e98838b011475f41bd808a19a20b9c04503a1042e02285c521f1036602285ff067101165528b23008a072c26a802f07d20c8c39c87a50e7a1b342428489062216ec6098a5722bd01160858ae90396135401783e906461ce43d2873d0d9a1ccc08981730a02036402f84850912121c2de877302362b2c3b8828922be1764178907103a619b402287df20a20bcc528410b8396135401783e906461ccc39f848b01b205cc87b81bd039e083c0ff852b038a042c1af8a8a8217042c1ca8b2d0d1a3e220e2c1cb09aa00bc1f483230e721e9439981130e7a05cc28081c5061616f43b9811b1596457c2ec86eb05e219b4108804520a216ca107c1bd0396135401783e906461ce43d2873d0d9a1ccc089820f0b7a1dcc08d8771051217640e98520841f072c26a802f07d20c8c39b879d02e607141138add20ee2cb4294820f0a9230742c49038839f072c26a802f07d20c8c39c87a50e7a1b34399875d02e6140406c805f0b763a5c8bc8c130c2a457c0e9862f0fbd06f619f81bd039e083c0e584d5005e0fa419187390f4a05cc06c85d909560f34738420f8c6a2c9a0e7c1fd0396135401783e906461ce43d2873d0d9a1ccc08981c508f616f43b9811b15961dc414682890bb2074c178820f031a3b2422590870e2d06f60e584d5005e0fa419187370f3a1ce43d281bd1d6218bc0e781cb09aa00bc1f483230e7a1b34399875d02e6140406c805f0b763a5c609861522be064c3ef41cf83960fa419f832f037a028c2a0810b072a199432985af02160e540e5831b142e0fac1bb907715c106f6051810b072a073c24281bd09161624215432f8396135401783e906461ccc089848b01b205cc87b810b065e10641ed82730516436c596907715b90cfe0e584d5005e0fa419187370f3a1cf435e848b0216121404486c904ca162405680ef11a905ce0e281cb005e2c5c2678fe10e6e1e740b9833f20ee0d741af83d107d20d6a1e8c1cb099e042c5d68a9f159e0e1e2c886c886b70e1c1ad85090bfa2e9457186c915350e1e20a817306be0d7483b81cb005e2c5c7f087370f3a071406c838706b6059c1e8435b82e60d7408581cb005e2c5c7f087350f22133c1ad850b0b3216442de8b3a87a3072c26785f70a123cb41f58a9915c21b245cf438782e60cfc0e5802f162e3f8439c87a50e7a1b34399875d099e036402f811d0b763a5c1a791791826) (ReplayFast.packedGroup 6 0xe1e26583868ccb007c3324409805e1022338c3e91fe5194630f82c88b2709a48aa435384d219c207ec35301f913ee13584fa86570bec195438980520e222bbc6750b2515d61f087a28adb0bc4514455d8ade1ec20f2c56d03c910860918fa4817f157405f848309fd0ff615c82fe87ef0ad41e5c1b71f810ed601783fc876735fc1d6cdb51ada36dc3108d5285831304210424f8f6a0dda01ec68f1539007e00f83b50aea0b042ba85630ffa007c34783ad0aea03f40638575003e0ed434783ad007a3d7c06e916908c2431200fc24f053e007a127c575018e0ecc2ba82c1049e1ff2128c7190a39093e1d9880306061fec3c1801f0aea06b41fb8297220e13cc3f28f990ca209447ce84db0066117c12785c9079617ca2b0d0d521d514de191840e88cb10548b5441389de13c4223844508ca104c1e485aa84a315d41288f7a891b24944c382df12e901f67ff918700fa111410790f3223a0622061c0c31401084603e80510f8d036e10880da84e71d8c4f7421192da0b7c168897281b724a44908922803f007c40587fd01b6090c3fc41e9907a120a00fc7fb003d01c6518894f13de33c44a78ec913b5007e2ba801f0ac21d1200fc7fd0ff201c42ba82731eae200c063807300de15d413884db0562468428e8eb3076615d40d68277003e025a0dec381130101c62ba80c70ffa15d44018fad040a1fe413888010c061a241d69025091a01c413980fd230e3ffc5c58f5702f201340f482110912416c0de42118aea19642bb85a1164106f634485890912250c12e8b670a7606f45468af316a6438c5a141e99002180c34481e9042214dc3ff480b82ce1ff2404c64b05be201616889de891b12343fdc7f904861ff23bfc975135a08344dd41a7834e1dfa246c7fd0aea031c3fc82731eae036c0b0816700e601bc40281ef091a15d43fd85a5020209c426d851d0dea3acc0b98009161a25fc1b3c367100d1fee3fc880501b609cc7ab91a10aea09dc00f85750ac606b43fd4807936e08344e347fd87661ff2402c2b101b5200e2b185748ff30ecc3fc40db81b620067d682b481b70ecc06d43d182420f423ffc57504e20974875853b0835036e2ba80db22b51ff68ad857481b73ffc3fc82731eae036c32c85770b3e1fee2ba80c71641036e34480db0ae91fe616085748f0f041c08081728be317c40de45758f0e08fc2ba4787876616b489e823d0ae91dbe47989910e222682105c20b001207bc7eb876e843f087c3c3821c8fef26840948994829b15f427b40bd829a0a5a05ac0b5017a008a30dc61b0efd1fd64d382df12551fce0bf84948fe311142fa91288b0f26544d0899d0b0e266a0cec9a711e62654495819d13351fbe4ca8ec5134118963128a3680e3097c03885748fdb13342bf462b852e0ad2313c031227218ac011445b9a9a35ec6908d77009235e20c2c4bd030a116c011817f1e0102860df80a1029906160c281830c4d121618184848fd732d4691915f1a590cbe19791a308bd1b4636889f88fd300d48c147e7888a11ac22147e58afa36c23f1c3150fc3313c6c48b031b56365466880471ad1130e26184888fbf365c6d28d291aa601246cf47d99be638946e590e919e51f5e6028bf7179243a45f547d5802200647e782088b0312cc25d858104111f4609083f28f9f0b240c447cda32641ea010c021088905ee2e2817b0ef11f2e0a68141056915fe114857e8f8f3ffc4b147b588b20d423b7c32b1ee10246214876e809314b4048837b1ea601223d4c20f02e6058489c47838f5203f20b5c78302d624c416b89488f533dd41a9474b86f641f43a583a08f4f25d409489808f17389c6fa8cf50ee637323c3c4b320c9095e12b8255096a004c1044769a00e088c02d8a368ec336045ef82291a41113651e8e651e2d0b7622683f282d70b3c16e893c80e301c40b5855f018a3eb42e2876884671904477416b876608f47eb8fad0ed206b40b582cb0ef101c61d98fad0ed2097c0868241046616b42138f570ec2154c3c380712266244c2e247878766043412087611f5a1de43b4478385b60b8416a89d48ef31de44fa82d713951dfe341863e8ef30b7416789de8ed30ecc11e810d0ed235d41b98777847e16b23b4c23d17be03bc2c48227005208fc6c084cf0afe08c46904763945e270c884894e82d71a0c0b547618d0633fc2d8475f899e1d5e2658d908ea324043d489fc8e8b1a0c67f8ae48e630da48c54293838e0a4c14143fb87d20fea397c09d04b51c667a390048e2f136c76d47138cea180237bc32307e5042e08581bc8deb13c48d146f38cc6072420846ab9ede0492315c1410c5505de07f8103006205dc05a86aa8ddf130c30646e787622dfa371c1bb039a0422213c64d084d015e02b821c8dc317bc0de41ff85f609fc746805303fd188e00c8622866f011419b40e9809e03a236fc57d05f61a2426181bc844710547de41ff83fe088a311c0110c4517c64f185f108bd1b561f48cac8da3256c5259123149d15c62b886de8d93114429e46c187be0fa465346b982420f4a35acc2d18720f7461845f392c20dda2f7c5f30bde117a355c14102e51a6e25a87d28137026c13f468d86ca0432339c6050c1206f2338c56b096a3b6a334cf47053e3d4223ec47d0c71199667f876c8cc306ec0e6811083cf079c0d1465ba14604d2038c0710599))))) (q (q (q (ReplayFast.packedGroup 6 0x42fc164403b803e3adc062803b142a27ac4cd8a111296241c20f813d05b6077203ec07d06e200d203ec5390d2601fc01a80310206031429c83ad01820d4c183828f00f90eb601a913900a201fc29c810300623ffc060837506a63adc183864f12c60eb229cc07f006a031c29c803522720ad488385f50fcd14e603f80350062428408281032272013429c85510c9e18aa29cc07f006a031401a8f332272014415a9107044635fc83a85c50fdd14d647282d3119513fe33186550c1911f60178f68875b35fc1d68db504c6354a23cccc91aea36142048d6480770b74897803b03a111761f9812108c60f5a212c965134a14244d144058f4643ba1e8c45d07a101f6327807c87a728241a84357958a241a197c5350a7219ca194c7f1005e00b4613431589ae1c92181ce8f14250b0636b832e8477066433842119dea0ad20e7c6f30be106c617c86e0835f34647fa417d87a63d92083c4bb096a0b02038c4bb096a146a027c9f1146a28b431b89dc807712dc8a84035806a0aac14f804f0e8a0844019820700e21814305807f047611548c38b8b214205e401d85f707b20ca434081b11b16105402f87fd035e041c0be8303072a0ec45428aa303320c520d8ccff09fe11f20bec42d16de17cc67f84ff039d041e34080ef082a097c0c581b121d60e5424c817d06aa0f5423b85b50fd607f41ab858f020e18d462c8cdb1ae6366c6c98da1015e00bc08d830d01161a721abc9f1025228b20d7c1af1b7908ee01a80710c160844027825f04750c7662a8cd71b7635bc6c781990c6a19c211dc5f70e921012038c04f0422081c12f80350bee1d14038897901fa3adc3408643035e134431a831d0f76176a0d7cc571b2233642ef8d7080e3013c01a85f70422097c23c8b4100e104fe6c283e7199101c602780350bee084412f84790fd2043c31c815104e2091401982ab00fe461c5c5904502f2013488a81af08ea0d8c850807f04761fa43a2813f084a43544f489ff059601c41f78ec5083e1dac1ab8a20827f35ec6278da719a236ac6b48199099604fa11dcc571b0633640cc853c827f08ec09f453d9b72315c6de8cd91ae208ec266813e88f33adc202445580a22e2a202c6810ffa190c3af871086070f646c58499087e0c0c23c42119e06461c7ff807f006a0aac14f85f7009e00cc5c582091eaa05e4028804d096e1a042028455082a14f41ca82108a7b2dbc3f744559d6e45ec897899a880b11343ea90cd0c46196467f817b05950c0e20284550f0d08464ca8129222a268209fc7bb205d043e32b864d0c19041e4e4813f146103a629e905a806b01fc8c3804f01d2097c0198b8b02f201440839115006a0d8c087403580fe1d1428f82b5006a0a2c1118db506c61e0a083c07f230e00cc0bc911517160134028807f00660c0c15a8ef50c9e0844887860881d33c0c03f804f01d20e5408383b1171600cc03f805f06060ad406083070faa19ac327844d04221dba181cb8b00a21f1c111860881d301fc8c380e900662052074c07f0ac20c0c86a91870e8a147c02782b501d200cc5c590a102f228dc88387d50f6a2dbc222900720ea1d8a074c2b500fe0c0c86a8033171642843da80e8902f342c64d81991c1920560bc810e8f0735fc6d98da51ada36dc66a859121b618d457a87008ed736ec66b8d811b7231547ca8dae8b93197c32c85c909711c4618e87bb0bb640bc31a8d70863b1cec18e8c4919961b260cc823a8c87316466d8d730ed6364a304cd7f18a636346b68db719aa177e0cc84088aaf361466483e91ae914f60c3853c86af16446688dab07ce20320f2c6c906ed04fe388891080f3194488c82c6809f013c03f9187230a0d5c3a2803304d62e2c03c8051009a0dbc26e813f0a36182c8a884bd0dea44bc1b48eb716fe1ffc3b39174827f05e4155829f04be17dc34081e50aae105430286090bbe0da45b7813e8bbf0da40d845579d6e26c43fe897d137e08343c18d2883cb0aac0d781e5082a1814304843508ea0da409f4315a21604a449f413f89ba150421683150ffe0f6c2ab8cff027e177a2abd10b06ba3b141c689e883cb0f6413582ab053e097c2fb854102a2155c1ae82dd0ffa1a041c9864305921e0c3bf847508d624dc49c864b03ca0b444eb481392e225dc169898a809f013c5c5481185be272a340cd751b0a33248748d648aaf13742ab86810ddd203e49a895d05a625023c1cc3b196a1e0c0cc823b0f7520366938d951ad21bf46d1404995b22be40248afc9017233c76288e2900712dc2b448018fea26523c1ccb51a5a413c68f43578e8a147c3c1807f1dea193c3a28ef909f61a4c01980c10532408c400836517160844028804d221e0d5c32148018f0601fc0fa82f521aa083c5c547ff8fca35ea3fecd8118aa335c0cc8d8f1ade36ec2048cd68ff712e41c847f989220a0a3f8cc490056332a18ac315188e2bac6bb8cc91b0a35940238d748fcb313c66881990f611f1e5c584450bea441a3dac2cb0cae0a5a01ad1871ffe0ad43f480350f9605e488a87f08f6336246b48dab081233423d1d02b009e408c07082808f07461415a85590aca17bc8838b8a8ec736cc6298d7f1aa633546b680db128a0ae40cc850912751d1600f807e8c87367c6948d8d1aa636cc6db8cd51ada35fc187852d0c8613a41fe4719836e068a244c6890911) (ReplayFast.packedGroup 6 0x4f400b80c30e62159c0f982fb04d63de40ed81691f36050c0a2828104f9076e21b810f0e5504f615680c384de080c2ac85650186159c00b854109f60814238813d082a11ac0878302827b04f475b82b500ca17bc10d840e81d7252c4f589b1123a285a061c26f002e11c40618567002e13ec24c80a108d6043c1d640c381d6030c075826b0ace09bc87681519d6e0194163840e81d703ac118801704d6159c0a8818b08da3adc1e2810282a30ef41378eb700ca0eb420782c7037e0b7209ec68b0ddd03ae1188567002e03ac20a84fb04de07dc0a884350862043c508897d13d6285c48388d7027a076a087cd8b093211c403c810e82a3005c13782310ace13ec07582b50432081423d815083ef07dc7be41518932126c263810f881e0282075c2310ace005c27d826f040a03ac345829f021e05440ff40eb8ace08c400b82b5043211ec1b480eb0141087650c897d0a12285a075c471081d005e13583752296005a027c38d071603ac1104017802e105410e856706d2062c219804f01420b4c3d889ef073a233210ec56706d20284885821d0fca0e742e340a18c0a028210dc2530179028612f8c471b022f7c6a68d750112133c1c44017a296005a032c3291b0a36046bf8d7520ae359200bc0a10aba159c00b85f7021e01940c58ff71d6e080c23c89071026040c0338535119d040e5e28be117ba10245f4406585920ca475b81a11b0a35d48738d64802f028400b855d0ace01940c58203056a189421984791d6e040c52989071026019c5f1406584060ad43128eb714a601946d940a188ea159c12f80a10bee043c1648369081e1f5c3ec8c471a9a35d46c28605099a17c2050c0170406159c26e835d0aba23b42a082b5014218942ac85ef0c760d247ee900705ba15bc6bf4017a2963de42ae8567002e086c1ae81b11d1a09f411883690bba23540a882b504462e74395421b8406081410d810f0592155210dc2b50472086423d8554802f11d400b41b1838206e40d140178ace3de42a08203002e190c14f82cd1cde0da420788d50fc5005e2b3855d040a080c26e835d07e63de417d85410d2a0ad411c80a104320a5410d847b07b6165400b836903620f1c19a827b081e0a8211cc239052d192e77e89ea8c87054413f42cd82a23a340e082cc8abb159c7848f9b1f4e079c2ae8f09058e15562078b671296235c50d8a15142e15544f5455d84060f6478481e71f363e9c0a985670a820b1c1ae840f06d20a842ee84f685430a841c688d50fc113de3b084f6859b043c166452182f23e9a27bcd2117be407c6ba429784fa071c14b423b9afe33546b68c531b6e08ec6c6440f8c96103c40882b705b2192a10ec9f1146a0b7c4a84053877a087427b80530725123e45f8983073a26021a4c349135a27c44f78521091d0d261768a2d0aba26d206cc3490ff60364780456f928a250c1ce8ec51171123e2b7848e8b570b1c0df85aa8c77028414b46198112185a2e3cec51199165631d85c7170d11864d88a1712fa28644df856f0a12178433a85950e250c0e4a589eb083e286c1d681d708c20c0a2f8c0890711124630c88c6882323dc03388c4881f20144fa43d780ce1dd21e2c90712fa019c46b4147828e103c32783c4850b1944163849105090f1632b865f0be10b7616482c704a605fc16e8411078a195c3e74307860e0f5a171c19905c5190615880308c6f080429690328c570a74018454b83c6152a307c2d505c2277a306c98112de261c4f389248c131ad4073c6c11902322206cc1c1058d011601780291791008e022817301b2039c01145af8d0642142d74605988e35ec2fac0f717bd16ae12982c7038216aa2e2c5c5100117ce24185ae8bbf24ac16c89928bb7004477140a1838e081405045d58daa30ca2cbc5e10121143e28789ee8b1f442c13941e39d420c820aec32102ba16720ecc1e303b222b2205c4d321863bca0e7c4f109de052c2058453039d14de37a845f0a2214da1ccc323079d0d5e0a085aa85a3235c50a8399140905b60b6835684671904119890305a223f22b0cd911aea099c624400b80160ed226cc4d90e4901a60148068850b070414244a38bb6128c2ea45478a8e165a29ec90b00ce2362290ccf70ea112e625c838a85c71b2438f82e285b720243bf403b81b6251416d85090076274c16c8a0288f7094c23d82c6883f107c50a445786ee115c29045398982200a262c9f30a1227c20d0c1a1101e27ec16c89cc885f253c5138171146105ee50a8a1713d605ec502441f9d8a27aa169cec513b60b4c51843ad93d6286c16f894a860f19440c442db81b6251428488d283bb387c70e85911c19068640782df05a227820cec4e9091505ee1cb82ec80cb1b444ac850900c9040e47088e31166107c405407d8c1e26a44cb82df125900ee4698946806b06fc38c4031806200d47998b191e462b6429580092272014457c84eb061a2a8c58f8aed09a20ff45734031806a0dc401a807f020644e4107803100fa00d403f810503422dfc21a84150bee1a4c34080c708de05ec0ce4031806a01fc063807d055600ec03f8035227201f4081820f009a014401880c5041212dc20a85f70c0a1a048ae81dd087e11cc0bd87ee83bb10bc88d403b806a44e4028804d00fa45ec03f85f7230e3ffc018805f007608240a8810f096a1a0426280c522ba)) (q (ReplayFast.packedGroup 6 0x45740a2411186d60442080c01f231a07e408081ef003e005c082816102e609c404e849502420ac4156804500ca054c7b2821d025d058e0b18a1483f3031c0884181866a13d427c80e282c70bb44f5411183de01148bf40ff804e121a022c2b10089038e04e841b0a7612ba022c167008a007c071801706e61a32071c0e300ca411402280c7003e0ab428f839681c7059c02280c7021a0e540fc82ad082a007c154812881bf24944a9850912a102e66aa8dbb1ade363c6dc8cd707d2098a02bc64b142901160b382ad017207bc0a980ef01fe04443308ecf1fae037c0718f031e663b6c38b8353058e0a7415484b30992015c19c915d02c60f243b08d75008a348427485bf0b39058e0a98d8f17ca2f546cc40ff86d602e615881ef0212038406e90ed017244cc58782548173007c08682ad0a3e3c0c1b480b7889a10941cb409593d626fc4a591091431019623a829d00ca082c07f807700de07bc0b0809501320a5c06380b9219902560b18065041601dc0b380ff00de07bc0a9801f080a025405b80170fa20bd416d4095841601940b3816307e6060404a82f505ee457204ac16101fe01dc03781ef0129060603b816101fe01bc0f78aed012b060404a420b80ca031c1054337866e2f9a1f6c64907b71d5c72284d11c850f5e5ef8d21008235d45ef874d1b010d2674583d68657457479285c4841701940b183d903de054c00f918d055a0aa41958037041212cc7678fd7041608548ae84f686570dac03240698052407403442238446404a097ccd71b1e31546dc8daf025e360216bc32b0c1e255416b89328657177c4d3406588d60f6c0b083ed065601dc039816702c607bc0a9801f05520a748c6803b00ca0b6e32a865d04fb2bcc31f800905ee0b6c1a4406587e60f6400f87871f6a01943ff89e908e60794138827c87db0f6c0b1816707e6048c24a809d00ee01cc0a9801f0562463401d8271089a0fb201dc03b23010fb6212815087b707bc8bf801f231a0aa41568439086e10540b18153021a0e540948150879f135474e43c99b2234ac7c68be6825304a43d3432785ea43b475d805682530f2409484c482c70f6c1e783ed02ce058c06390ed064e049429043db855a3c0a1ebc65108bd0f3e0f783cf1f36440c08443cf83de01cc03b83ef1e060d8c0638484817301dc8118f2b0f460cac25d872e812b03fc05c87a9012a04840c4409581fe025414b418383061fca1e4d17314590f1e2c5911e878b36446de8d71081233621decd931a9e359c1318d90875b347c6958d2d04c634721cbcdb9063a36021c6cd8d1a52314c53f8db283b307642e0438980ce08bc369815e86932d64592877315510d0e64f8d0f0332384219bcbdb17be2fa41318bdc862b0804245430d805a2eba13bc5bd04ed0c0e0b38030809300240248b0485bb0c2c1868e2885a7158c00b423387ae08ca140c5150501098e1318620859b0aa401842a18a62165214dc29b0c550a5e17b8626852b01d4023420b8a9a082a140c6890985061625d818484fb18543fa427b9af6313c1308d5082eb0a0c0ba809a84ef332c6638cb5197a333c66b830b09aa18dc869423999b635cc08d8cdb0d42364a111c53312be3eaa0efcf490a66257a0ecc1df03b1034e069856c844337e47028dc30dfa34d20e6c1cd0cce39e210dc42b18f107fe0ff8c528433383470785fd1c25014e7378d1b00a5013e1c783bd009d07fe0ac8bb083ef2f6c62180f71aa1076e1b78016823f35dc6908d7d0dfa3592047cd531afe367c6b6811f1b59005e00b803b04864634018403b802e076c01882a9002e076c018803b00de01cc0b3816502c2023c2b380c7098e09ac0ff8eb703ee01920ffc40f028b3adc032403b802e05140ed803102ce023c01d847501923fb40f3835d06d210841c68f650e5500ee00b81db006205140b3816102a6023c2b3826f04d63adc0a88065007607de16e83ac83e7066464e41db847a005a0a3c4cf1e2905161578640811f023c00b80cd80a23d3a047c567002e15040a281db02c2059403b83690aca1564063857b21aa10b406680e101c60d0c047814704ee0f2451b81531d6e054450d8a17137e26c44be8a050cde142437c83971432462c50a41db88aa005a0a2c145002e0ab401986fa82a3363c66b8dbb0ee635ba0a2c01701d708f4018408f9f6a0cda00bc017011e024630580a0811f0244238809103f2159c048801709ae1504349808f07061c940a2826f1d6e11ac1d688d701d617d4623414584d612020a1cee717c104f62888fe8812309bc04840a1847e147a048d14b0122005c047826b09ae101c1c1835d06d212e422d88d50fc9024600b8315011f08fc00bc0170d26005c04780c706d23b32047c26f002e0aa400b82ab002e023c09e80a1054e123c0a180911db211d422340a1827a0a9c0508142827b11d480040a18a820a9c0508475088e04f2050c8db1162237445f8509220a10a42bb408f802e0284153848f02860244047839d21f9050e0a188d8811f02441ce8299146627144868951011e04ec0338f6c8123236c45888dd0a120a648ab809082872604516890b145e019c2848be481430da413587e5014104f61b490aa821f0bf413e40c3879e3d9200bc01703f20dd400b80c30e62159c2a0813d028609ac238829d021e3c240a8410f882a10dc08784608287) (q (ReplayFast.packedGroup 6 0x17b42b8423794720cda0fbc5c9072504062af8100839f00c406d8233066d07365768b1f15ce2b6458c8afd09aa0ae431a851883930fac82441bb9c7a391c1f08d0482e713542ec414f82b215d203bc0771a0904f633c82c2807b08fc2b18009801216942d1859f007a13c45d181bb029e156a01ecfe51dc6004c26b825702e6007c04d8f330012154c0e4836f0b4a168c2cf803d06461bdc30f8f6501bb27644cd88d71362091c0fb403d86de1694771801309ae095c0b980151e6600242a981c90b46167c00f855b097e0d746ab80dd039a00f40e7890f0fbd037626b80dd225e28dc147813d0569073632b81cd0186114c7b241cd85a209ec4cd41c98b46135c0e5828d0ae61472024c5631e0500262b185a5047e0024289804903920d740e641c989ae419419c4049a08201220ddc5db067501261ae80488013169411f85a303761544586800903920be417d8f4d0dea25fc1b38380829f13042cf86030b4a168c26b83230a6e053c0e38cee83e312f425d846f03e108d611a872480d30a6c11b400b801601a212cc01304af015c7c8425582b20f94387424389b608fc278909281fb173c07e4241847a031211dc61105b22e6a116c3210f8a0c3210ec5bb0b7a378a10ac4d30b222aea108c6830b5103ee48b88b311ea03ec48a40c38296030a105c08b208d07e681d8fc920c507d65f98beb0c6a2fd20f7c1410066090437d41ed8b22152a0cdcfe72329054604d837509ba15041b4823100ae08247818f790022066c02d815103da3a340e081b1058e0b5c6238d7515d635dc6c28cc91aca2bbc0234173846219a20a8cf791e060bec1ad83750afa05ca04dc37509ba3f9c0f7809b0afa07b4237836f06d205420f7c4dd00ae0a120f6c57d0ed9077e2de811b0cb506f676a80c4830700c40864179808a00c20bbcc890c6a31b20a0c045048600c209bc4d10e021c0c089879d09621ecc2a4812f8a06174a080c6830c7e0dac0d6407b8062011403d40b78282025612d825905fa0f3202bc4dd04d614cc02b8f331e0646048c28013002a42dc097857d06d2025409b826b0a66015c8c08013216e04bc26e8f331e0646148c08015003e0da404a857d00223ea405b85b1084e27dc18c8e6d0b8a18146c08d8511b2233446e85fd1d89025600f857d030e140414085a30a3a2e8c48f918f149a0a4c8028ff5050605d415a81b9036205a420a817702020f546c585c5012905de3ff85c504e63b14287412f84d6015c8c080111e063ccc26e812f04d6015c8c08013216e13748098f25230a3ccc876412f86d2404c17d817704f2066c1ad4057825e015a0bbcfe702e711bc0a8c8d50ffd015e11e823f05f6015c11f836f025104be11e823f04d6137417d803704da015c1b48081228243c473681ed09f504a616982a7044e0da4097817302ee137411881510ffe23540948fe70446039421984770ef105de1b482a7055e0ab411385890abe08c40a885c508ea351c800838c82e704bc16982a7044e0da4118847102a211bc2e241518c0a155c1eb412f855a426a094c9a311820e744d04125802a006c03d410585520a9c03f407380e6350c7244101886a10dc15a40dd85420fca05bc65703360a0c04d81c10595025e1d48045012e0ec43b4836b05320e54062801f02520d8c1cb4097818a0dac04b80c51e06011415a80c103ea007c87689d10212041405b4097808a0ad406081f507520ec41ca82111df21ac4102864f0c9a194c13890ed13a20c9c06e8179012e091416586ab0976015423291710c1903a61ed8e471c6634146eb8d61061e14b41fe40e58b8a077c8ae40c5847e015a05cc3f106ed02d6176842e80af015c05a826f0462137433282a706da089c062837308023f5c10a80e8816b015c118822701de0a9c101812f1fae45240728151017202d423985c5020102d617983ef024a02d205cc3d91fae18f407780b90201054602b8203025e3f5c072863d208a0542072c2030462038420080e50cb20b2a0a8c12f04060a9c02b8231044e03147eb82c701d34574074412f86d6015a088c2a70b8903a62ab80e881730ef405c83ad0eb20cda080cd7b1a422f7c6c28d81199239ac01387ec81d303bc1eb4057821a0d8c15380ef044e015c1ec823107ae194c8768203065501de0cc8c8680e7139c2758d4880cb13b419e4057a1da43ac0869045072a011415782a7040601941d89001088e015a032c10d00ca0ec403940578b8a2d9c02b40738c520114800823a80cb043487f804580ca070c2f3804480df44ec2c3406580ca01140bb806500e601bc02281ef098d01960328653008901960628045803e463402280e909fe044403b805f020207bc02280e90caa15445868065003e400c00482f905f60bd40de880708460542074c173003e054c0328045022201dc07482b11e0604ba074c065208a031c08090d501d105464be89eb1362087450a822d137d03a608881ef02023bec00f801702c23ed413880e922d10446080804503de45240b44105a2662c3c19f4101803e46340a88101003e044403b810505f60bdc8c28f0304ae0ac405b415182a205ce00f918c82a3054403b80730202197432a82f905f60bd40328153003e411401d827c82a3040406386e282431a1431f410186c6007c8c68101022204140b0878705520482097c1511d6e0872090c0450306) (ReplayFast.packedGroup 6 0x1c0248f33056200c414f85f719b613340028bc914c22f1c5d78bc30b7a022413082b9002e2f2c0168369179a3b0c82383d907c62f3c7ed8197032201e407989b902b623ea00bc001055e00f2002c001055e001c0248f3309ba336c0028c2b185230942de82b9007629f415882af0bee336c6168c0d07b20f8c3048c3300f20a843398069003e005c3324069a33a2322002c001055e001c0248f33000a00ee01d8f02800b0b4c15882af06d20012024c26b04b100160c18a391992098465e40018002001466c40299e921f241a44005800a00a410182a7046201241b2904506e611d40de809b0121012611882030006336c024809b02523b1c1b08cc704ee2f12024caa3048100a6002836f00920b4c1b48f3304b233245e28cbd184e334407b8261005101261b78f330006005c12c8cc919ae32f461382610849001611e8005007b3c0c003803b8092076a002c23d060608f4001800119b600ec68a8ceb19ea345c68283ed0b7a17f458d902f1d861ecc002802d02260a2461b8e7f056e331476e82690d3500ee019823d0006336c799803b230a007c1b484410df6112405f85b51996335c66a8c270bfa01a2001c003000e020401e80a08103000c003803d047e0aac0408017007a136c8b0823500e215a423b817501230394664408183b61872034c3e30549001e0008cd8800702440008003000e1d246824007847e012466540038002336c26a80030486182c14b84db047e147c7a38007014608b439a87550e661a642c48cd1199a2f1465a804301ee3ad41a283a307ea054c1dd4029803e158c4604007847e33647998c268007182c11f851f0b4a3362000ccdb09a204bc6648635005201a4016800103c61282000c00319a20d54000400399b600a4034802d09a20c842c48cdb199218d40018029000e134439c87a50ba617dc050859106360c72034c007184d00a666583590001000e66d85bd198d00060038cdb199218d409784d10052000425585bd0a9e30a486f8cdc8003001c0148cdb199218d409784d1000217643dd87b70e761e742a78529185e3c2c67d4001999e01a466d8cc90c6a001c040812f09a2435c3d0873b019608b466d8cc90c6a04bc2948317000e00a414b80011ce2000c0168c348197435c3d0873b19b60f8c268907b186501a666d8cc90c6a001c0148081025e13446168cdd19f633f473d8201061e14a4352837b1d521e8467c84e10d763ab45e580cd03de01a465c84e91a05020666780291996336c2688cc90c6a001c014812f0a52153c3cf87a50ba617dc3cc873f06821e8439d879d061e020406580030639032e66d83e319ce33a41a590d30392059c5e34081847e136c28e8f4709c21e140fe8201196d00a666d8cc90c6a04bc66385bd199e14a466d84d1208a0f647a185d8800f0dc41af8cdb199204bc003823f09b60bcc663863509a208042de824b198232fc187852921ae3aa43cf84e10f4a0e6c2e9400786be00dc66d8cc90c6a04bc268836b019611dc000824b000e34246818cc321ae09a404087a105061cec3e28bd0800f336c0978cc906be0dac000824b0b7a08042a080cb08ee421452280370c6a13440038af319f632fc67e830f0a5209a40408ea70b223aa4120879f12ce1e9428385d2800f336c0978cc906be0dac000824b0a82032c8428a45062e000c6838cc10b2209a44d14003861616f4100863509a214a486b81371d521e643cf84e309ca1cfc3d285d90ba60f742fd85070a0605740018005000e0d1c54382f1057a160c89b400199b6332431a812f09a233846748cdd19c6085429481ed07c600a40008ce7178e033466f40cb99b6332409780cb04d232f4663824b8c6a134429590630f323a24089824a85870ae428c40cb86d60d7c66d8cc90c6a04bc26880cb0a9e1e843cf873b0f4a0bec6748d030b7a176455787c505862f4217dc12f19b6134466486350a9e1e6c3c882fb094e16f467182150b22173428542fb89a2153c3cf87a5108a210c2a08ea90ba6141c28189690eee26aa065c5410a4614a42958d091a0e33042c880990ad61f4c4d5801f1f2e39b406542f3847e3b7a125c5bd04950b0e11e8302842b337410a8ce2844f014403d412f9992097c1138f0319b618d41338cc7184e332c10085bd0e2e3b6c66b82c3025e0c0c5e2412f805204bc1af82f3199d089e66d863504ce089c118823f047a331c5e28cd7184e32d410085bd09d20bec1b88cca85f700a42ce812f861613442a190d30e661ce437587a5025d0bce294840a85db0d4c0c142dd97a62fcc611840918210b6e54382890b86396a168c5f709450b0e66a84df199613241f18f8b19aa17f426f8ccb07c613248178cc6858304748298b6c8527070c149414182fe0b1a07ec14101f90ab618782dc852f050486040d989660362091c123060d0576265815c852706d41e842858de60b02123c4bd048d075e00f89f10cf619647db877d0f56075c2a38fa31329075e76589ac83ab074c0ea81d7115d096612c918080cb100c03240e181c21fe2141c04501d5060e02281828503242c458839d121909f613e86770cf227ba13eca2f0cfe27ca13dc7751286172c4a2417d87b205f213cc375036108d626d823484e716441bd8ea70f36139c3a087910eaa0cb4285841d073d09be311807a84db375472290e51a05098e07b87ec848f)))) (q (q (ReplayFast.packedGroup 6 0xc7c39e86bd0c2e07fa023c1eb034501166fa8e0118ee2d446e68b55008d00ce194803b02860c7c39e8721003a0b8c1728fbf18ad00760198bde80131a4c11f851f08e200c411f8007000a000430586030c0e1b9c8bb8383046a002402282f7030e3c94163824508d60144061814b003a0e6403e811f0b65014675b8a1713d6235c73a89b0808b08fc03884db0a36182c37386070c060ac40038005008a097475b8271089a08da022c1f10665002623880131dc6097c23782531d6e00ec2078009006705646bf4031847e00140188013013a09c47714031838206d426d823f000e0014018839500660ebc2d385a11f82011420a860b0a3a3d1c277870901c609c422687f6808b06fc0da8169008a094415a4045836a06fc0e181c10a26180c8bd810b1eca0fcc0b14033847e028403880310386136c11f8007000a0aac305860722ee07441c1845f09e607040da8109038206fc02e8285038606d422e86b91eca117c019847108de07c40c28355058a081403e844d023e023a019c1c1036a070c35c83b706aa07da018c1c109b608fc00280310982093c2258390806300141bb84590386070426d823f0ff6093c22b90c50976074428e4007847a0b3411e803300620c0c0b2800707b201a47b2800100ae011437d84210621001e034823d0062054c003820704be001400080511dba00ee014832900e6066436481310f421eec74987390076364c03f8d9080a301442318069047a0c0c1f98031000e11d40b28161008a081c002827106be02ec019807b0df6049404a820f039a2bca04ac1890246468c1a4405180d208f4018816502c20ac41818007053600140288000811331fc0cc8dee80a3054c0198089031611c406481e7098e04c40288e9308421ce4194840d00763e046c64089808a054c1038033024a110401480891dba043c1d689b112fa08344df4089805201cc0cc894a80e7312462c8773188901a61b88007047a00c40b082b1008a0c0c12f80050002022482283d9088200cc03d822701fa0d8c1ac846b07de1434206807312fe088404a80691ae6380c69c86fd1c3502562978e1080d302546fd8e0b00d2385a04ac0951b8a0efc6e0409589a2025404d8ea50f321e7c3ae87a51592413c6ff409b8b12141446a8e0e812b080413a848a80e7381c7108dc91c3e077403983151c290226002904508e60f6411e8031008a1104019807b000e089c07e816102a60c0c12f800106c60d6423583ef0a1a103404480950b5a23546d24095812a066436481310f421eec363807f0d6e087430b904b0116394204ac09b012a04c436386cb0f3a1eec03f821d209632ba04dcc91191a317c6478c3f1926322c2c882010339025604a8c9918c61bf4620409589fa0b7c2874089812a06640448cac812b04c436186c70e7e1adc04a8e4f195a3984725908f1cad025612f80890c2e022c6d04089994e325478e83aa810316b406f407f8c6a134436d4069899609ca02fc4752089015e57983e51619013626a811b0b7a41ca025c3bd1ae900ee1928e9b1b7900a66c28d650ee635d2003c23d00663c0c0038179005203ac154816100f6012c85283cd031611dc3bc8478805308f40198209096a3c0c14d8f55000a00a2003c005047a00cc14d8f551e06082425a800700530a6c02f807b12ca20e44c88019003601340bc810500fe23044ca8153056207844d28679060a1ca439687270de21c8c3dc822b045e13a410684250a12263c2be81ab012a096c49581870c36267c4d385c502e2166c227848b0f15001e019823d00f6006c00c8209096a3c0c7f28005006211341548167016e1f540a285c5210a09ba002c03b000a08f48c24005807600a47818005000e00045f48bdb17be2f7415c90e50e0a1aec1b98bb104c21862014c3690076001c26e800100ae0a9c11f80050052109c16480690316040a034c2a70abe0022014c02917c22fa45ef8bdd0812062c8ae40579e66001c0008057176206645ef4057800e040a024c19905c22edc5d98bc107d216f4034403b840600ec1694009881e2f7a003c36f05a60dd40039181002a0024024843306ba11dc238847504f2015c1b4836f0316017c0a880dd1b1611e43ff90af0a72191c7e18779083100b60a085aa80130dd41b7805f05a6001c024802d003e157c1b480090ca20202004c36f05a60dd4003802d06d200242af80888013026c016855b06d20dbc2af837505a6001c0248009048613bc05f8d5701b22bb40e5409b805a0da41b7855f05a60dd40039181002201242a0800101363c843ff80bf1aea311c6c28d6515d60a546bb40bf8b8a0a3c16b409b805a0da41b7855f05a60dd400380898092109c044409185560aa43f34089803e017c164808185ae054430288c311823f1c4644069879e433a016c02d00af0dd40038369030500b61b782d3005900f68cf88ba805b0da41b78375000e012426e802900be05443ff802d05320aa434990f5043e28e40348281091e019c3b082d5117500b68ae8d4d0c0a359446088c31192236c46682bf0349001e1b7805f047e001c09440178cc20902003c6e30481001611f820309ba095c02b8369013a088c7d584270595000e6dd85bd1add000666d800300020abc1588031000e3ccc024800519e630d45e88cc30112098400b836f1a05005e26a841706d23432002c001055e) (q (ReplayFast.packedGroup 6 0xdac0008e9b0e721e9439e86cd07d200bc0028007002204c43b88e9702a6003462d8c6b0062319431a82d10391003600083e91d361cf4366802f026a00343b886bd1f76004c1338d64802700146b8401180023a6c39c87a50e7a1b34399811307d200bc185800500120d8c1f68395000e004c00a8201023616f4872804d205e0fec0b9823b18062d4c7118c770bee17f4008809722b2236200acdcd033231aa009c001000a001c004836306aa0fb40098c45000206646b240139d361ce43d2873d0d9a1ccc08983e9005e0c2c100811b0b7a436c872804d205e0fec0b982f10bc2074c09d862f002615143758015014e099410987431d9100560b7819f151e31d436c84e32051004e31781d302de004c0cf8a8f18ea31bc36c83c71d3d004e0e9861102de1af41858013014a00440078a6f17f230040688ee10b163a7a009c16f015a417484180851d922d148954011814a01840074009800a000411f84db0012090c278801d003e1474155829f05621a2430181a71cde00cc00a83a7075e168479081a900aa066c244801100b22ad47718013006a4112009c0590036006400880350526008c009906b215d008e0d081fb00ae008a01ac475081d0056019801d000a08fc26d800909e214740d386030d120aac1218037006a11d420782f70bd200542448349038a1b7c84a81e9030100d626d84f10a3a069c01c8f21006a00441bb8ee31dba03241a4840e8073136c3ca851c806f0074002823f00720022019c009047e00740028033006e00e682284db09e2147434483ef092d00de1b18032806b13c479081a90032006c2cc804707a500ce0048243000e01ec000403198ce05645d9402d8b7a3bba00ec00909e2136c11f851a802703241384009847e004c87a8013047e136c0048edb04be031c0648edd006e001c00280010a3e463428d9177046a182c016827f00660ecc19b8159003a11bc018846b20890076051801d08e603ea019c3d9208a3ada00ec1cf06e201ea009c23f09b6002476d80bb1dba00dc00380010026182c48f851d1e8e120c277802d017a1f0400e82b502020dc40a980c90063103c014401d8c160aa47e081b90825004e11f84db00123b6c0648edd000a007400983d9208a2d9c7b2836b00f216bc207401380120dac004823f09b6001476e81ad059216bc0008007003a00c42fb82b106e2004a018c23f09b6002476d80bb1dba00dc003800500021f2c28e8251056a054c7cd8357022a0dc41da804a803b0aac1b58032801300040028007047e136c004803900ba4114239847500d200d430e825f06c60d64018803d081e0072034c2f505561a4428e828d06c606b202ec749001101465ff8c210c6a307a01ed0ab1b4a2f8c6cb8c531b6a03fc6cf401d8c0a311c00e8d651af204fc08d83c280730024822846b00120d8c11f8009208a00141ec917709b2444c0038001021a0d641f7838b0b66235440640358012001c01c904508e600d201cc1c1037e002401c823f000e014414f8603007a1874002805d0afa273c138405d800a0d8c28b4051801206d47e081bf09b608fc0038251056a1d24784403d88fe12240a6805c806b070c0e081bf0072136c11f84d90a3e146c8bb805d030a0742019c5790f5900c600281ad05950086013802f176d0026002800900a211ac11f84db0002001c01880330a3a13bc239803d006a007c034802107ee443a034c18b082a1404154829d04fa02a42c784930ef61f0c13e80691d8a02cc4f9406993863b144dd4051806a00040028007047e136c0188009006601a403783af0d1e0142037c415088e0aa420f4069807a00040958557033201ca01ec001000a001c0188009006600f41d7868f09b608fc0028051923e17ca01ec035082a0004002800700620024019801f0a0200f4154829d03ce24fc45d8953125e07842f0813c807b00d40008005000e08fc26d8031001200cc00f803c808f0d34123845e807b140422384451e8e11d451b803c806b00040028007047e136c01880090066007c280851d09de00d414c82a9008e1274028803d925e254c475894f007a0fe2028c047003e014403483cb08c901a601d84111e7217840ec853c80a323c44b589850b2e260201dcbff03322eea01ac91f003e140401d82b505f23fac1288139036e071c01a814908ba05f4487894b12fa235c48381d5071100ee0f381531d6e01ec01d825f065500ce15582b10c1600540d385f70025005607682ca802701ec00a840e801300c426d823f000e00140008009014217dc15582b10c16180c303851b00260b2c14686390dc601ec00a816b01b61dd40348233019e09ea00aceb7031611d41e281030472241c55c8ee68027136c11a801500de004c0418ee304be01a200ac38300e208d426d851b00f601f4163824500a20054195824d0065014623a81b10ff2014203ecf0108d2103a03dc01d005100ce1638581040a094c89a40159d6e01ec1f9912f08c60ee400a81151e023b8c15b825f006600ec2178143003a3b1435f82df0d4101ee50d894b142a27ac0b6912280e311cc233814b092205b42d9406f870601c428d850113a2194c070807b22f623b475b806f08e605ea037c10d072a194c03e825d1e02103c138844d08c601ba03eceb7030e058c7ea80b513de075c4fa407b8752112c3b3406986523adc01d8143003a) (ReplayFast.packedGroup 6 0xb6457f81ec802b00bc1f4804d002a008e2c88635003b3abc205400b87da311c6c280f715261ce43d287330eba0fa4005815302b2007400a80451c3e40bc2fb87e707ea100c8188e18803b03dc1f4800b02b20554093818d15261ce43d28733005e0c2c2c885ff0f9a3594089820121b640bc06b82f10bf63a0200dc01b0fae2ed46028c0317d617f40c9838707d216f43b990db21ca05cc09d815f0d9e3b2200dc02f033201245df8bc107d201fa009cbbd002607cc707401387da1f14399873d0e72044c36686bd0f4a004c0cc8c69196200661f4804c802738946e58e2318ea1f641f485bd0236436c87287bf0bc205cc3ee8ec90c5e1c52007c009000e00140009045001e0dc45de874907de36040cc8ca3195e32c41608ca8801f41140068005001e0d6400983710685004e0048007000a0004265837101720fbc40b8013033232845dc82c11931004e7058c7117f6384c10c802b029d003e1ac8005001e004c00e8e548027003c822800d000e001400084cb002638245fc802706e202e41f78e0700363812009c5910996003c82283d90002066400c801306e2325a00cc37118c1004e31a85bd0bb21ecc00987b6801f0dc400c801d0a521644266904507b200340038005000202e41f78023005a003c62d8beb1b9200ac00d400f8b76000408e85290b220c3c0038031209631cc01d802b04c603dc69b874b0462003c6fe4031840216ec08e84cd0f661edc089875d0dd61e7486d90e507820d3c27484e30a92184c31782b2805b371c5fe90551c29008e0cc86350a921e7c3d28b6d0bb216f4632401d899a41140068007000a00041b880b907de008c0cc8bbf195600746524023899a300c70f8e19003b009c00dc5fd029d006600280010032389c0cc8371196500666b9904507b2003400380050002132c2c8837101720fbc00c802b0332301410d857f0e9634e40108e028033046c5e08c79004e32b465381590b8604cc36186c702261e7414482d51d4900466c9818b002235d4002800907da0034003801918ba374c6ea8bed1bae0d7c2c886351ba214a42a487990f421e6c34c873f0eb61e441128dcf00360de402d8d2f0452438200dcf89074235640778592803300146c880091b1e00446ba8635000208042de800d003200740138313000a00241f6801b094a12a427284e3026e436c87282f105aa0af474287a10f3e1ab43d290710ba604ac2fd85070f1201b4385803f0521006e0088d750c6a16f40068019189235d4002800907da00341af801a803f16b451a401b8002046c0c58007003e006c18782ad1a76008611885dc803f148c741856b04d2164c7688fd70655006e100801a803b001400483ed001a001c6058c11181e2edc5ec835f0b2218d411885dd1812301c156852909ce007200cc5bd0402001400483ed000e00646058c11181e2edc1af85910c6a13a4604830f0a52007637587990a9100662de80010236001400483ed0316009c02080191c8601dc1af84e9045238cc074830f04d202642c9849f01de1aa200cc00115e6001400483ed0316001c31a8019190a0d7c718830f0a520b0c6af82690132164c06285e505da12cc25a84b7071e096c15b818704da0bfc37f811309d638fc3d98e2b16da019471d40198c6a16f408d820109d208a400c808906be38bc18785290037023416a8ea8803318d42c88a690f1e1e4c009c1130f3a439416a84a0802300040cc8d74801f39bc02d828b06f210ea006c009000e0014000836307da003400980110032006c0cc8dbf1bea37dc6f983550402046c2de8ded061e022c29486a31a6608c4007874f0dd241f427383790bd5003e08d82010e0e003c86d8043051639bc6f5401b8002001c1b1800d00260044002800907da0dac1aa8c89190e31b46428c5d18fa05dc10085bd061e14a409b90db21ca0a2c16a8ea909d2139c61e801d18f500665fb836b03322eda009c02b06d60082008c001000a001c0048363001a364c1f680111bea390c6088dd706d60d54100811b190e38cc187808b00261d1c3cb87bd209e390424c80190c5a18c400d9037005a0104021828b1a8238b400ec23100a6016a00dc3d90376174400d84030d0d006e1878201182238b4021907909ce0cc43c0837f0d3e08a41598703159500668278e410b7a3ebc0ef85d31c7a0f642fb843d07ea100c81a8e2c80230004002800700120d8c0068d9307da0dac1aa80111bda2fdc6df8df318da0c3c04585290402046c2de80130e9e1ba483e84e909ce0de42f58d3280230dac0028363001a15841aa836b06c600346c9801118ba374404585290b0a02c2008c001000e0d8c0068d9306aa0dac100811b1b0e2f84624830f011614a4009853e801b0dac0008005000e00240068d730402046c1b18011003200bc1f68355003632c45e090d304aa1ccc39e847d0baa1a6436683d901ce12640968153087e0fd420190351929006e002800907da001c00d8c05182a099c105401b800235cc08d8201000a00241f68da1005e0c2c04580130e7a1f12009c6cd0d7a004a00cc02f0616398c61190d306d60d5439e8cb31caa1b3435e808b002704b40078061015500460088e2703320dac65940119ae6046c100802f06160fb41b58355002231e46028e091526022c399873d001e1cfc020804320fa34e4701837900b500460cc8c58801b))) (q (ReplayFast.packedGroup 6 0x4001800b001e004400a800d0626004c6b38591014618d401384cd0236077c1f38019003a04b400d801f0f421d6c76283a2803f18d425082cf1d8a43942f183a2803b18d436186c702261e7487282b70572007200dc591004e028c00c87ed099a18d40ef85bd02ae006c08990e521b60adc15c801d0f421e7c3ad87a50746174c80d87da803b12842a4825f0a4614a43e9835f1ab5006e2de85910c6a133438d87530f321ecc17383a30a92174c17782bd0a4a17e42fd8ef10fb5006608d85910c6a009c26680f501f20064096815500ce018400d878f0f322c54534401b8b7a046c1008635099a044c87290db05de0ae415d81b30dca1c3400d85490f3e1e6c3d287910ba6438480a401b895a14a43538696803303d42de811b0402164431a8027099a1b0c36386c50d96044c3ce87910f7643942a485d305de0af415c82bb094a12b429485250bf217ec534878d00c6024c34b4013802218d40008015004e003c266800b0006003400480050032317463f81df0b220f641f38c830026007a00cc377004e133431a8faf0626099c0fc801916c2374c71a8d5d023616f408381e500361c1438081130d961aec38e879d0f6604b405780b105d20bac25085d302aa055c0788087057a19f42c585f91dc1006e04f90e521b60adc145825d04b6080c0d740198b221ebc01240158016001c5f08005208a11cc1ec8011001e000c006800700021d241ac83ef08ea255431a81f500a22fe45fd802d209e0c3c2948591006100460078007000a00040088015208a00645f98c0306e21d241f78bbf00a2306c8278e392115006600a904508ea00040138015208a0f640078003000a00646e6811b026a1b2c3dd904f0e92387a00cc015002218a40078003001a00240028001003204447814019804e41141ec82031ae2133408d81350d961eec81785f701010056002800307890046001800500220f12009d08508ee11bc108894f1a8e037c1558ec5127d00460078003001a00248228473208a0f64003800500022f9c2d684cd004e077c6ef8e691469003e00480051b7200240038be5001e0f6482280090016363a007c001004e134400580030012003c0ef86351b01003e01384d11baa372c82286351f5e0fbc6f0400b800600340048007000a0004017864900160fa474d873d0e721b343d287710612003c6e58bf11bd22cdc6ee82550c6a1764251801d0b7216dc33a86010b1a291a007c00d0002002c0018e9b0e7a1b343b8830907d200bc09a8119022e04c474b87390f4a1ccc34c8009000a1924003800f1bbe2fcc59c8de304aa055c6f380331a6209246ec903520fe0df435987651f0e0ffc2db85d6801f003c000800b00063a6c39e86cd0ee21cdc3ce87390f4a0fa400480050c92003431a85d909560a8c2c88d68801f000c18d8478801736140008d73023600bc0018009000a192418d800d000e2a4c39e86cd025a054c399869908fa0f7c1ec82010616002c0078e5905ba2eac58d8e5d002239340218225206a41fc34b8e5507ea0de4041845108860cbc1a840118806092404883a5088610fc6a58121055e11c4114848c801f00340018009000a1924005800f1b56001c2c88be9000200bc00a8009001a00142d68d2d06be08c402785dd1e3e2832007c00f04ce3162007c0011ae6046c0178a930e6e1e7439a87910e66044c23e83e506020c6c3ff859103da128425284ab0a4a149c319850b05120a1c2f0914305de291a005c0091b75000e0068009000e0014000818b001e0fb4008800b0026000c6b98e251cc62ea408d8a930e661cdc74481130f3a0d7c7298e871ac609a42c980c50bca0d4c25a84b701821f4c2e2832b056e061c239817f07aa0b6a001c013000200140038009001a003c008800b01460fb41f48e9b0e721e9400c8dcb1bd218d400185d880333a6c39c87a50e7a1b34399811307d2046c2de90db21ca006481783fb02e6300433681d302b202cc36e8a1c8027000400280070012003400780110016028c1f6801300362fec60c8bef182e18d41f48e9b0b7a0f3a00dca930e661cf439c81130d9a1e9400d8c03184600645f9401b95261cdc3ce87390f4a1ccc089802f0b22006c6b98c05023600aa00dc591005e0fa400e81f50ee6436c872904f03a604ec0af8f831439004e0008005000e0024006800f0022002c01783ed21a61ccc39e87390d32044c36687a500260fa400d80750052063c0ca804d0066008c006800506be376c1128dd9004234c2019d0d30e7a1abc39986ed09d208a402090b9042e051c80f80d300d500a6006800f000a00241f680110002001c005801300360fa486987390f4a1ccc08980a3005237345a8878b21ca413c2de902f03a605540b78173070a09d403a90d30e6a1d540178015073e0e8c53280d520c100a6006800f000a00241f680110002001c005801300360fa486987390f4a1ccc08980a3005e164400a80291aca074c87285bd205e29940b78644803735ec00083e921a61ce43d2873d0d9a1ccc089804d1ad1004e0068dab0026361200ac22914a9004e0008d730236003c0088005001200bc1f68013000a36f2009d0d30e6e1e7439981130065002e01783ed00261ffc54987330e7a1ce439b81130d9a1e943ce801b0016066400a8d731966046c019c591005700ac20584a109560b54144402b85c2) (q (ReplayFast.packedGroup 2 0x600180110002411423980070c6a11d44aa4007801a001400482750b5a0004822800308ea2542000c001001635d2000c001002a009c008800f099a002c001800d000e18d400980191ba608042de81df07b20f9c5ce835f1c5e0c3c29482c3026e35748728269056e1f4c25a8edd002e351c23885928033) (ReplayFast.packedGroup 1 0x1001a36ac00080091b76000400280070016017c001800d0012003a005c00b0002364a007c0050b5a2542003c5911b79))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22086 : (runProg 6 (evenMask 217) (s22086,get4 s22086 0) p22086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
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
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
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
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h82 h88 h90 h92 h100 h102 h110
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u82 Z1316 82) 90) 92)
  have u94 := (R u92 (R u90 (R u82 Z1325 82) 90) 92)
  have u74 := (R u92 (R u90 (R u82 Z1328 82) 90) 92)
  have u122 := (R u92 (R u90 (R u82 Z1329 82) 90) 92)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s22086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4092,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5751,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2214,(R Z6836 u94 94),Z2214,Z2214⟩,⟨(R Z3096 u28 28),(R Z7703 u94 94),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R Z193 u100 100),Z4624,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1179 u88 88),(R Z6032 u74 74),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6995,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨Z386,Z5008,Z386,Z386⟩,⟨(R Z1629 u28 28),(R (R Z6372 u24 24) u88 88),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2647,(R Z7132 u74 74),Z2647,Z2647⟩,Z3557⟩,⟨⟨(R u79 Z657 79),(R (R Z5273 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1990,Z6596,Z1990,Z1990⟩,⟨(R u127 Z2847 127),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4188,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u81 81),(R (R Z5776 u36 36) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2252,(R Z6877 u122 122),Z2252,Z2252⟩,⟨(R u127 Z3164 127),(R (R Z7726 u94 94) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z244,Z4709,Z244,Z244⟩,⟨(R u92 Z1425 92),(R Z6108 u74 74),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u49 Z2510 49),(R Z7021 u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3324⟩,⟨⟨(R u65 Z447 65),Z5061,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z6399 u24 24) u88 88) u122 122),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2699 u100 100),(R (R (R Z7309 u24 24) u88 88) u94 94),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3604⟩,⟨⟨(R u110 Z706 110),(R (R Z5378 u36 36) u100 100),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6672 u122 122),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2891,(R (R (R Z7545 u24 24) u88 88) u122 122),Z2891,Z2891⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4308,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z1012 82),Z5831,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2291,Z6925,Z2291,Z2291⟩,⟨(R u63 Z3234 63),Z7761,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4789 u36 36) u100 100),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1470,(R (R Z6238 u24 24) u88 88),Z1470,Z1470⟩,⟨(R u113 Z2534 113),(R Z7074 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3399⟩,⟨⟨(R u79 Z539 79),Z5141,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1892 u38 38),(R Z6500 u94 94),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2753,Z7360,Z2753,Z2753⟩,Z3644⟩,⟨⟨(R u79 Z748 79),(R (R Z5611 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2107,(R Z6730 u122 122),Z2107,Z2107⟩,⟨(R u49 Z2930 49),(R (R Z7579 u89 89) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3858⟩⟩,⟨⟨⟨Z146,Z4468,Z146,Z146⟩,⟨Z1084,(R Z5959 u74 74),Z1084,Z1084⟩,⟨(R u110 (R u102 Z2376 102) 110),(R Z6963 u89 89),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u127 Z3258 127),(R Z7848 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4883,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1520,Z6328,Z1520,Z1520⟩,⟨Z2594,(R (R Z7099 u74 74) u89 89),Z2594,Z2594⟩,Z3460⟩,⟨⟨(R u92 Z599 92),Z5191,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u102 Z1960 102),Z6541,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2794,Z7451,Z2794,Z2794⟩,Z3706⟩,⟨⟨(R u15 Z766 15),Z5692,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2146,(R (R Z6796 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u63 Z3025 63),(R Z7620 u89 89),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4112,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 (R Z913 u81 81) 82),(R (R Z5763 u36 36) u100 100),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2229,Z6840,Z2229,Z2229⟩,⟨(R u92 Z3116 92),(R (R Z7711 u94 94) u122 122),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u1 Z200 1),Z4637,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1260 u26 26),(R (R Z6048 u24 24) u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7000 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z400 u88 88),(R (R Z5015 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1659,(R (R Z6376 u24 24) u88 88),Z1659,Z1659⟩,⟨Z2665,(R Z7149 u74 74),Z2665,Z2665⟩,Z3572⟩,⟨⟨Z669,Z5294,Z669,Z669⟩,⟨Z2016,Z6608,Z2016,Z2016⟩,⟨Z2859,(R (R Z7524 u24 24) u88 88),Z2859,Z2859⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4224,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R (R Z5781 u36 36) u100 100),Z980,Z980⟩,⟨Z2261,(R (R Z6888 u74 74) u89 89),Z2261,Z2261⟩,⟨Z3177,Z7733,Z3177,Z3177⟩⟩,⟨⟨Z261,Z4724,Z261,Z261⟩,⟨(R u92 (R u90 Z1432 90) 92),(R (R Z6126 u74 74) u94 94),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u49 Z2516 49),Z7028,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3351⟩,⟨⟨Z470,Z5072,Z470,Z470⟩,⟨(R Z1762 u100 100),(R Z6412 u89 89),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2706 49),(R (R Z7315 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3616⟩,⟨⟨(R u15 Z730 15),Z5402,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z2060 102),(R Z6706 u122 122),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2906,(R (R Z7550 u24 24) u88 88),Z2906,Z2906⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4332 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1046,Z5847,Z1046,Z1046⟩,⟨Z2312,(R (R Z6949 u24 24) u88 88),Z2312,Z2312⟩,⟨(R u63 Z3244 63),Z7788,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4839 u36 36) u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1495 u89 89) u94 94),Z6256,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2541,(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),Z2541,Z2541⟩,Z3417⟩,⟨⟨(R u79 Z550 79),Z5147,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 Z1899 102),(R Z6507 u94 94),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2774 u38 38),Z7389,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3661⟩,⟨⟨(R u79 Z752 79),(R (R Z5616 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2113,(R (R Z6737 u74 74) u94 94),Z2113,Z2113⟩,⟨(R (R Z2961 u89 89) u122 122),(R (R Z7583 u89 89) u94 94),(R (R Z2961 u89 89) u122 122),(R (R Z2961 u89 89) u122 122)⟩,Z3864⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4496,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u82 Z1108 82),(R (R Z5974 u24 24) u88 88),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z6968 u89 89),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z343 79),Z4910,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1525 u26 26),(R (R (R Z6352 u24 24) u88 88) u89 89),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2598 49),(R (R Z7104 u74 74) u89 89),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3465⟩,⟨⟨(R Z613 u74 74),Z5207,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z6548,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨Z2801,(R (R (R Z7494 u24 24) u88 88) u89 89),Z2801,Z2801⟩,Z3729⟩,⟨⟨(R u79 Z786 79),(R (R Z5709 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2156,(R (R (R Z6805 u24 24) u88 88) u122 122),Z2156,Z2156⟩,⟨(R u127 Z3049 127),(R Z7630 u89 89),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R (R Z5768 u36 36) u100 100),Z926,Z926⟩,⟨Z2240,Z6846,Z2240,Z2240⟩,⟨(R u63 Z3128 63),(R Z7716 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4652,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1366 u28 28),Z6064,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2476 u46 46),Z7006,(R Z2476 u46 46),(R Z2476 u46 46)⟩,(R u127 Z3299 127)⟩,⟨⟨(R Z404 u88 88),(R (R Z5020 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6384 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2673 u36 36),(R Z7158 u74 74),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3589⟩,⟨⟨Z679,(R (R Z5342 u36 36) u100 100),Z679,Z679⟩,⟨Z2028,Z6636,Z2028,Z2028⟩,⟨Z2871,(R (R Z7529 u24 24) u88 88),Z2871,Z2871⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4244,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 (R u82 Z998 82) 92),(R (R Z5785 u36 36) u100 100),(R u92 (R u82 Z998 82) 92),(R u92 (R u82 Z998 82) 92)⟩,⟨Z2274,(R Z6895 u74 74),Z2274,Z2274⟩,⟨Z3190,Z7745,Z3190,Z3190⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4741 u36 36) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R Z6143 u74 74),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u49 Z2524 49),(R Z7035 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3363⟩,⟨⟨(R Z482 u26 26),Z5127,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1789 u36 36),(R Z6424 u89 89),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2731 113),(R Z7330 u89 89),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3620⟩,⟨⟨(R u15 Z737 15),(R (R Z5466 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z2071 102),(R (R Z6717 u24 24) u88 88),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2910 u88 88),(R (R (R Z7556 u24 24) u88 88) u122 122),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4432 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1053,Z5853,Z1053,Z1053⟩,⟨(R u110 Z2326 110),(R (R Z6953 u24 24) u88 88),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3250 127),Z7815,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4855,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1503,Z6276,Z1503,Z1503⟩,⟨(R u49 Z2546 49),(R (R (R Z7088 u24 24) u74 74) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3434⟩,⟨⟨(R u79 Z557 79),(R (R Z5154 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1923,(R Z6525 u94 94),Z1923,Z1923⟩,⟨(R Z2779 u38 38),(R (R Z7404 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3680⟩,⟨⟨(R u79 Z757 79),Z5660,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2131,(R Z6745 u74 74),Z2131,Z2131⟩,⟨Z2977,(R Z7589 u89 89),Z2977,Z2977⟩,Z3874⟩⟩,⟨⟨⟨Z173,(R (R Z4560 u36 36) u100 100),Z173,Z173⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5988 u94 94),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u110 (R u102 Z2389 102) 110),(R Z6985 u94 94),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,(R u63 Z3267 63)⟩,⟨⟨Z354,(R (R Z4927 u36 36) u100 100),Z354,Z354⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z7123 u74 74) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3510⟩,⟨⟨(R u15 Z622 15),Z5251,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z6564,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u63 Z2821 63),(R (R (R Z7499 u24 24) u88 88) u89 89),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3739⟩,⟨⟨(R u79 Z790 79),(R (R Z5714 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u110 Z2173 110),(R Z6815 u89 89),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u127 Z3061 127),(R Z7692 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4012 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4168,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z960,(R (R Z5772 u36 36) u100 100),Z960,Z960⟩,⟨Z2245,(R Z6868 u122 122),Z2245,Z2245⟩,⟨(R u127 Z3153 127),(R Z7721 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4668,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z6080,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u110 Z2491 110),Z7016,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3318⟩,⟨⟨(R u1 Z411 1),Z5040,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6394 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2695,(R (R Z7171 u74 74) u122 122),Z2695,Z2695⟩,Z3596⟩,⟨⟨Z688,(R (R Z5374 u36 36) u100 100),Z688,Z688⟩,⟨Z2039,Z6656,Z2039,Z2039⟩,⟨(R Z2883 u24 24),(R (R Z7536 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3810⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4273 u36 36) u100 100),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u92 Z1005 92),Z5819,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2284,(R (R Z6900 u74 74) u122 122),Z2284,Z2284⟩,⟨(R Z3201 u46 46),Z7754,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u102 Z277 102),Z4757,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1452,(R Z6159 u74 74),Z1452,Z1452⟩,⟨(R u113 Z2528 113),(R Z7058 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3376⟩,⟨⟨Z512,Z5135,Z512,Z512⟩,⟨(R Z1814 u100 100),(R Z6441 u89 89),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2743 113),(R (R Z7352 u94 94) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3637⟩,⟨⟨(R u79 Z744 79),(R (R Z5588 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2083,Z6724,Z2083,Z2083⟩,⟨(R u49 Z2917 49),(R (R Z7564 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4452,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1072 u81 81),(R (R Z5898 u24 24) u88 88),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u110 Z2330 110),(R (R (R Z6958 u24 24) u88 88) u122 122),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3254 127),(R Z7832 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4864 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1510,(R (R Z6294 u24 24) u88 88),Z1510,Z1510⟩,⟨(R u113 Z2570 113),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3451⟩,⟨⟨Z580,Z5175,Z580,Z580⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R Z6530 u94 94) u122 122),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u102 Z2789 102),(R Z7413 u89 89),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3692⟩,⟨⟨(R u15 Z762 15),(R (R Z5665 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2136,Z6769,Z2136,Z2136⟩,⟨(R Z2990 u26 26),(R Z7603 u89 89),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3880⟩⟩,⟨⟨⟨Z188,(R (R Z4576 u36 36) u100 100),Z188,Z188⟩,⟨Z1168,Z6024,Z1168,Z1168⟩,⟨(R u110 Z2397 110),(R (R Z6991 u94 94) u122 122),(R u110 Z2397 110),(R u110 Z2397 110)⟩,(R u63 Z3271 63)⟩,⟨⟨Z371,Z4991,Z371,Z371⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6366 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R Z7128 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3536⟩,⟨⟨(R u79 Z646 79),Z5267,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1977,Z6576,Z1977,Z1977⟩,⟨(R u127 Z2837 127),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3759⟩,⟨⟨(R u79 Z794 79),Z5736,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2197,(R Z6831 u94 94),Z2197,Z2197⟩,⟨Z3073,(R Z7697 u94 94),Z3073,Z3073⟩,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4100,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 (R u82 Z901 82) 90),Z5752,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z2217,(R Z6837 u94 94),Z2217,Z2217⟩,⟨(R u92 Z3106 92),(R (R Z7704 u94 94) u122 122),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z194,Z4628,Z194,Z194⟩,⟨(R Z1180 u88 88),Z6040,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6996,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨Z390,Z5011,Z390,Z390⟩,⟨(R Z1630 u24 24),(R (R Z6373 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2652,(R Z7134 u74 74),Z2652,Z2652⟩,Z3559⟩,⟨⟨(R u79 Z658 79),(R (R Z5274 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1996,(R Z6600 u122 122),Z1996,Z1996⟩,⟨(R u127 Z2849 127),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3764⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4204,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z967 u81 81),(R (R Z5777 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2254,(R Z6883 u122 122),Z2254,Z2254⟩,⟨(R u127 Z3165 127),(R Z7730 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z247,Z4712,Z247,Z247⟩,⟨(R u92 Z1427 92),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u49 Z2511 49),Z7024,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3325⟩,⟨⟨(R u65 Z450 65),Z5062,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1736 u36 36),(R (R (R Z6400 u24 24) u88 88) u122 122),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2700,(R (R Z7310 u24 24) u88 88),Z2700,Z2700⟩,Z3613⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z5379 u36 36) u100 100),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6683,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2896,(R (R Z7546 u24 24) u88 88),Z2896,Z2896⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4309,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1016 92),Z5836,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R Z2292 u100 100),(R (R Z6932 u24 24) u88 88),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R u63 Z3235 63),Z7766,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z287,(R (R Z4803 u36 36) u100 100),Z287,Z287⟩,⟨Z1471,(R (R Z6240 u24 24) u88 88),Z1471,Z1471⟩,⟨(R u113 Z2535 113),(R Z7079 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3412⟩,⟨⟨(R u79 Z543 79),Z5144,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1893 u38 38),(R Z6502 u94 94),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2757,Z7365,Z2757,Z2757⟩,Z3645⟩,⟨⟨(R u79 Z749 79),(R (R Z5613 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2108,(R Z6733 u74 74),Z2108,Z2108⟩,⟨(R u49 Z2932 49),(R (R Z7580 u89 89) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3860⟩⟩,⟨⟨⟨Z147,(R (R Z4476 u36 36) u100 100),Z147,Z147⟩,⟨Z1085,(R Z5960 u74 74),Z1085,Z1085⟩,⟨(R u110 (R u102 Z2379 102) 110),(R Z6964 u89 89),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u127 Z3259 127),(R Z7852 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4885,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1521 u26 26),Z6332,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2595 49),(R (R Z7100 u74 74) u89 89),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3462⟩,⟨⟨(R u92 Z601 92),Z5192,(R u92 Z601 92),(R u92 Z601 92)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z6543,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R u102 Z2795 102),(R Z7487 u122 122),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3716⟩,⟨⟨(R u15 Z767 15),Z5704,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2150,(R (R Z6801 u24 24) u88 88),Z2150,Z2150⟩,⟨(R u63 Z3036 63),(R Z7621 u89 89),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4116,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R (R Z5764 u36 36) u100 100),Z917,Z917⟩,⟨Z2236,Z6841,Z2236,Z2236⟩,⟨(R u92 Z3117 92),(R Z7712 u94 94),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u1 Z201 1),Z4640,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1341,(R Z6052 u89 89),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7001,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3296 127)⟩,⟨⟨Z401,(R (R Z5017 u36 36) u100 100),Z401,Z401⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6380 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u36 36),(R Z7153 u74 74),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3575⟩,⟨⟨Z671,Z5297,Z671,Z671⟩,⟨Z2024,Z6623,Z2024,Z2024⟩,⟨Z2860,(R (R Z7525 u24 24) u88 88),Z2860,Z2860⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4232,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z991 u18 18) u24 24) u28 28),(R (R Z5782 u36 36) u100 100),(R (R (R Z991 u18 18) u24 24) u28 28),(R (R (R Z991 u18 18) u24 24) u28 28)⟩,⟨(R Z2263 u36 36),(R (R Z6890 u74 74) u94 94),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3182,Z7738,Z3182,Z3182⟩⟩,⟨⟨(R Z269 u38 38),Z4732,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z6131 u74 74),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u49 Z2518 49),Z7029,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3352⟩,⟨⟨Z472,(R (R Z5078 u36 36) u100 100),Z472,Z472⟩,⟨Z1765,(R Z6416 u89 89),Z1765,Z1765⟩,⟨(R u49 Z2707 49),(R (R Z7318 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3617⟩,⟨⟨(R u15 Z731 15),Z5416,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2064,(R Z6710 u122 122),Z2064,Z2064⟩,⟨(R Z2907 u88 88),(R (R (R Z7551 u24 24) u88 88) u122 122),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4340,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1048,Z5848,Z1048,Z1048⟩,⟨Z2313,(R (R Z6950 u24 24) u88 88),Z2313,Z2313⟩,⟨(R u63 Z3247 63),(R Z7790 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z294,Z4842,Z294,Z294⟩,⟨(R (R Z1496 u89 89) u94 94),Z6260,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u49 Z2542 49),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3418⟩,⟨⟨(R u79 Z551 79),(R (R Z5150 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 Z1900 102),(R Z6508 u94 94),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2776 u38 38),(R Z7397 u122 122),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3663⟩,⟨⟨(R u79 Z753 79),(R (R Z5653 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2119,(R Z6738 u74 74),Z2119,Z2119⟩,⟨Z2966,(R (R Z7585 u89 89) u94 94),Z2966,Z2966⟩,Z3866⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4500,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u82 Z1109 82),(R (R Z5976 u24 24) u88 88),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u110 (R u102 Z2385 102) 110),(R Z6969 u89 89),(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,Z3264⟩,⟨⟨(R u79 Z344 79),(R (R Z4911 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1526 u26 26),(R (R (R Z6357 u24 24) u88 88) u94 94),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2610 49),(R (R Z7105 u74 74) u89 89),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3467⟩,⟨⟨Z618,(R (R Z5237 u36 36) u100 100),Z618,Z618⟩,⟨(R u110 (R u102 Z1965 102) 110),Z6552,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨Z2806,(R (R (R Z7495 u24 24) u88 88) u89 89),Z2806,Z2806⟩,Z3733⟩,⟨⟨(R u79 Z787 79),(R (R Z5710 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u110 Z2163 110),(R (R Z6807 u89 89) u94 94),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u127 Z3050 127),(R Z7688 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4144,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z937,(R (R Z5769 u36 36) u100 100),Z937,Z937⟩,⟨Z2241,(R Z6847 u122 122),Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R (R Z7717 u94 94) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z218,Z4656,Z218,Z218⟩,⟨(R u92 Z1375 92),Z6067,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2477 u46 46),Z7007,(R Z2477 u46 46),(R Z2477 u46 46)⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z405 u88 88),Z5031,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6390 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,(R Z7164 u74 74),Z2678,Z2678⟩,Z3591⟩,⟨⟨Z682,(R (R Z5353 u36 36) u100 100),Z682,Z682⟩,⟨Z2029,Z6648,Z2029,Z2029⟩,⟨Z2880,(R (R (R Z7530 u24 24) u88 88) u122 122),Z2880,Z2880⟩,Z3795⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4248,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z999 82),(R (R Z5786 u36 36) u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2275,(R Z6896 u74 74),Z2275,Z2275⟩,⟨Z3192,Z7746,Z3192,Z3192⟩⟩,⟨⟨(R Z273 u38 38),Z4744,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u92 Z1439 92),(R Z6144 u74 74),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u113 Z2525 113),(R Z7036 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3366⟩,⟨⟨(R Z483 u26 26),(R (R Z5128 u36 36) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1808,(R Z6428 u89 89),Z1808,Z1808⟩,⟨(R u113 Z2733 113),(R Z7343 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3632⟩,⟨⟨(R u15 Z741 15),(R (R Z5467 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z2072 102),(R Z6718 u89 89),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2911 u88 88),(R (R Z7558 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4440,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1057,Z5858,Z1057,Z1057⟩,⟨(R u110 Z2327 110),(R (R Z6954 u24 24) u88 88),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3251 127),(R Z7816 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4858,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1504,Z6284,Z1504,Z1504⟩,⟨(R u49 Z2547 49),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3436⟩,⟨⟨Z565,(R (R Z5155 u36 36) u100 100),Z565,Z565⟩,⟨(R u102 Z1951 102),(R Z6526 u94 94),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2782 102),(R (R Z7406 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3689⟩,⟨⟨(R u15 Z759 15),Z5661,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2133,(R Z6746 u74 74),Z2133,Z2133⟩,⟨(R Z2987 u26 26),(R Z7590 u89 89),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3875⟩⟩,⟨⟨⟨Z178,(R (R Z4564 u36 36) u100 100),Z178,Z178⟩,⟨Z1148,Z5992,Z1148,Z1148⟩,⟨(R u110 (R u102 Z2391 102) 110),(R Z6987 u94 94),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,(R u63 Z3268 63)⟩,⟨⟨Z357,(R (R Z4942 u36 36) u100 100),Z357,Z357⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6362 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z7125 u74 74) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3512⟩,⟨⟨(R u15 Z632 15),Z5257,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u102 Z1969 102),(R Z6568 u122 122),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2824 63),(R (R (R (R Z7500 u24 24) u88 88) u89 89) u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3741⟩,⟨⟨(R u79 Z791 79),(R (R Z5715 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z6816 u89 89),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u127 Z3062 127),(R Z7694 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4176,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,(R (R Z5773 u36 36) u100 100),Z961,Z961⟩,⟨Z2246,Z6872,Z2246,Z2246⟩,⟨(R u127 Z3154 127),(R (R Z7722 u94 94) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4680,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z6084,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u110 Z2493 110),Z7017,(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3320⟩,⟨⟨(R u1 Z414 1),Z5043,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1712,(R (R Z6395 u24 24) u88 88),Z1712,Z1712⟩,⟨(R Z2696 u100 100),(R (R Z7172 u74 74) u122 122),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3598⟩,⟨⟨(R Z693 u46 46),(R (R Z5375 u36 36) u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z2040,Z6663,Z2040,Z2040⟩,⟨(R Z2884 u24 24),(R (R (R Z7538 u24 24) u88 88) u122 122),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3811⟩⟩,⟨⟨⟨Z88,(R (R Z4276 u36 36) u100 100),Z88,Z88⟩,⟨Z1006,Z5821,Z1006,Z1006⟩,⟨Z2287,(R (R Z6918 u24 24) u88 88),Z2287,Z2287⟩,⟨(R u110 Z3211 110),Z7756,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4758 u36 36) u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1453,(R Z6163 u74 74),Z1453,Z1453⟩,⟨(R u113 Z2530 113),(R Z7063 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3378⟩,⟨⟨(R u15 Z518 15),Z5136,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1815 u100 100),(R Z6444 u89 89),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2744 113),Z7354,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3639⟩,⟨⟨(R u79 Z745 79),(R (R Z5598 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2084,Z6726,Z2084,Z2084⟩,⟨(R u49 Z2920 49),(R (R (R Z7565 u24 24) u88 88) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4456,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1074 u81 81),(R Z5910 u94 94),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u110 Z2331 110),(R (R Z6960 u89 89) u94 94),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3255 127),(R Z7841 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4865 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1514,(R (R Z6296 u24 24) u88 88),Z1514,Z1514⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R (R (R Z7094 u24 24) u74 74) u88 88) u122 122),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3452⟩,⟨⟨Z587,Z5176,Z587,Z587⟩,⟨(R u102 Z1957 102),(R (R Z6532 u94 94) u122 122),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2791 102),Z7445,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3694⟩,⟨⟨(R u15 Z763 15),(R (R Z5668 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2139,(R (R Z6779 u24 24) u88 88),Z2139,Z2139⟩,⟨(R Z2991 u26 26),(R Z7610 u89 89),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3881⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4580 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1174,(R Z6028 u122 122),Z1174,Z1174⟩,⟨Z2401,Z6992,Z2401,Z2401⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z377 u24 24),(R (R Z4992 u36 36) u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6368 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),(R Z7129 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3538⟩,⟨⟨(R u79 Z647 79),(R (R Z5269 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1978,Z6580,Z1978,Z1978⟩,⟨(R u127 Z2840 127),(R (R (R Z7515 u24 24) u88 88) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3760⟩,⟨⟨Z810,Z5737,Z810,Z810⟩,⟨Z2203,(R Z6832 u94 94),Z2203,Z2203⟩,⟨Z3082,(R Z7699 u94 94),Z3082,Z3082⟩,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4104,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R Z5761 u36 36) u100 100),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2219,(R (R Z6838 u94 94) u122 122),Z2219,Z2219⟩,⟨(R u92 Z3107 92),(R Z7706 u94 94),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u1 Z195 1),Z4632,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1181,(R (R Z6046 u24 24) u88 88),Z1181,Z1181⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6998,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3293 127)⟩,⟨⟨Z392,(R (R Z5013 u36 36) u100 100),Z392,Z392⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z6374 u24 24) u88 88),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2654,(R Z7135 u74 74),Z2654,Z2654⟩,Z3560⟩,⟨⟨(R u79 Z659 79),(R (R Z5275 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2001,Z6604,Z2001,Z2001⟩,⟨(R u127 Z2850 127),(R (R (R (R Z7521 u24 24) u88 88) u94 94) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4208,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u81 81),(R (R Z5778 u36 36) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2255,(R Z6886 u74 74),Z2255,Z2255⟩,⟨(R u127 Z3166 127),(R (R Z7731 u94 94) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z249,Z4716,Z249,Z249⟩,⟨(R u92 Z1430 92),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u49 Z2514 49),Z7025,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3326⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z5063 u36 36) u100 100),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1737 u38 38),(R (R Z6406 u89 89) u94 94),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2701 49),(R (R Z7311 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3614⟩,⟨⟨(R u15 Z726 15),(R (R Z5380 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z2058 102),Z6684,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2897,(R (R Z7547 u24 24) u88 88),Z2897,Z2897⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4311,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1023,Z5839,Z1023,Z1023⟩,⟨(R Z2293 u100 100),(R (R (R Z6946 u24 24) u88 88) u89 89),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u63 Z3241 63),(R Z7767 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4828 u36 36) u100 100),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1493,(R Z6244 u89 89),Z1493,Z1493⟩,⟨(R u113 Z2537 113),(R Z7080 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3413⟩,⟨⟨(R u79 Z544 79),Z5145,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1894 u38 38),(R Z6503 u94 94),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2762,Z7374,Z2762,Z2762⟩,Z3647⟩,⟨⟨(R u79 Z750 79),(R (R Z5614 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2110,(R (R (R Z6734 u24 24) u74 74) u88 88),Z2110,Z2110⟩,⟨(R u113 Z2952 113),(R (R Z7581 u89 89) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3861⟩⟩,⟨⟨⟨Z149,Z4484,Z149,Z149⟩,⟨Z1086,Z5968,Z1086,Z1086⟩,⟨(R u110 Z2381 110),(R Z6965 u89 89),(R u110 Z2381 110),(R u110 Z2381 110)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z340 79),Z4888,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1522 u26 26),(R Z6348 u122 122),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2596 49),(R (R Z7101 u74 74) u89 89),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3463⟩,⟨⟨(R u92 Z608 92),(R (R Z5198 u36 36) u100 100),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u102 Z1962 102),Z6544,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2798 102),(R (R (R (R Z7490 u24 24) u88 88) u89 89) u94 94),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3719⟩,⟨⟨(R u15 Z768 15),Z5706,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2151,(R (R Z6803 u24 24) u88 88),Z2151,Z2151⟩,⟨(R u63 Z3037 63),(R (R Z7622 u89 89) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4120,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,(R (R Z5765 u36 36) u100 100),Z922,Z922⟩,⟨Z2237,Z6842,Z2237,Z2237⟩,⟨(R Z3118 u122 122),(R Z7713 u94 94),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u1 Z206 1),Z4644,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1355,(R Z6058 u94 94),Z1355,Z1355⟩,⟨Z2454,Z7002,Z2454,Z2454⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z402 u88 88),(R (R Z5018 u36 36) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6382 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u36 36),(R Z7155 u74 74),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3578⟩,⟨⟨Z676,Z5311,Z676,Z676⟩,⟨Z2025,(R Z6628 u122 122),Z2025,Z2025⟩,⟨Z2862,(R (R Z7526 u24 24) u88 88),Z2862,Z2862⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4236,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R Z5783 u36 36) u100 100),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2269,(R Z6891 u74 74),Z2269,Z2269⟩,⟨Z3184,Z7739,Z3184,Z3184⟩⟩,⟨⟨(R Z270 u38 38),Z4733,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u92 (R u90 Z1434 90) 92),(R Z6132 u74 74),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u49 Z2519 49),(R Z7030 u122 122),(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3357⟩,⟨⟨(R Z480 u26 26),Z5081,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1786 u36 36),(R Z6420 u89 89),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),(R (R (R Z7319 u24 24) u88 88) u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3618⟩,⟨⟨(R u15 Z732 15),(R (R Z5454 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2066,(R Z6712 u122 122),Z2066,Z2066⟩,⟨(R Z2908 u88 88),(R (R Z7552 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4364,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1051,Z5851,Z1051,Z1051⟩,⟨(R Z2318 u46 46),(R (R Z6951 u24 24) u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3248 127),(R Z7796 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z300,(R (R Z4849 u36 36) u100 100),Z300,Z300⟩,⟨(R Z1497 u94 94),Z6264,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2543 49),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3420⟩,⟨⟨(R u79 Z555 79),(R (R Z5151 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1905 102),(R Z6512 u94 94),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2777 u38 38),(R (R (R Z7400 u24 24) u88 88) u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3665⟩,⟨⟨(R u79 Z754 79),Z5656,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2121,(R Z6741 u74 74),Z2121,Z2121⟩,⟨Z2968,(R (R Z7586 u89 89) u94 94),Z2968,Z2968⟩,Z3868⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4512,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1112,(R Z5980 u89 89),Z1112,Z1112⟩,⟨(R u110 Z2387 110),(R Z6982 u94 94),(R u110 Z2387 110),(R u110 Z2387 110)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z346 79),Z4917,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),(R (R (R Z7106 u74 74) u89 89) u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3498⟩,⟨⟨(R u15 Z620 15),Z5247,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u102 Z1966 102),Z6558,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u63 Z2814 63),(R (R (R Z7496 u24 24) u88 88) u89 89),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3735⟩,⟨⟨(R u79 Z788 79),(R (R Z5711 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2164,(R Z6808 u89 89),Z2164,Z2164⟩,⟨(R u127 Z3056 127),(R Z7689 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4152 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,(R (R Z5770 u36 36) u100 100),Z940,Z940⟩,⟨Z2242,(R Z6862 u122 122),Z2242,Z2242⟩,⟨(R u127 Z3151 127),(R Z7718 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4660,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1376 92),Z6068,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2478 u46 46),(R Z7008 u122 122),(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3316⟩,⟨⟨Z406,Z5038,Z406,Z406⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6391 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2684,(R Z7165 u74 74),Z2684,Z2684⟩,Z3593⟩,⟨⟨Z683,(R (R Z5363 u36 36) u100 100),Z683,Z683⟩,⟨Z2030,(R Z6651 u122 122),Z2030,Z2030⟩,⟨(R Z2881 u24 24),(R (R Z7532 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4256,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1000 82),(R (R Z5787 u36 36) u100 100),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2280,(R Z6898 u74 74),Z2280,Z2280⟩,⟨Z3195,Z7748,Z3195,Z3195⟩⟩,⟨⟨Z275,Z4751,Z275,Z275⟩,⟨(R u92 Z1445 92),(R Z6147 u74 74),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2526 113),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3372⟩,⟨⟨(R Z484 u26 26),Z5131,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1812 u100 100),(R Z6432 u89 89),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2738 113),(R Z7345 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3633⟩,⟨⟨(R u79 Z742 79),(R (R Z5469 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2076,(R Z6720 u94 94),Z2076,Z2076⟩,⟨Z2912,(R (R Z7559 u24 24) u88 88),Z2912,Z2912⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4444,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1070 u81 81),Z5859,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u110 Z2328 110),(R (R Z6956 u24 24) u88 88),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3252 127),(R Z7817 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4860 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1508,Z6288,Z1508,Z1508⟩,⟨(R u49 Z2549 49),(R (R (R Z7090 u24 24) u74 74) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3437⟩,⟨⟨Z567,(R (R Z5156 u36 36) u100 100),Z567,Z567⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z6527 u94 94),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z2783,(R (R Z7408 u24 24) u88 88),Z2783,Z2783⟩,Z3690⟩,⟨⟨(R u15 Z760 15),Z5662,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2134,(R (R Z6747 u74 74) u122 122),Z2134,Z2134⟩,⟨(R Z2988 u26 26),(R Z7594 u89 89),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3878⟩⟩,⟨⟨⟨Z179,(R (R Z4568 u36 36) u100 100),Z179,Z179⟩,⟨(R Z1153 u24 24),Z5996,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u110 (R u102 Z2392 102) 110),(R Z6989 u94 94),(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,(R u63 Z3269 63)⟩,⟨⟨Z360,Z4959,Z360,Z360⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6363 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z7126 u74 74) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3517⟩,⟨⟨(R u15 Z634 15),(R (R Z5258 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z6571,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u63 Z2826 63),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3756⟩,⟨⟨(R u79 Z792 79),(R (R Z5716 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2189,(R (R Z6817 u89 89) u122 122),Z2189,Z2189⟩,⟨(R u127 Z3063 127),(R Z7695 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4180,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u81 81),(R (R Z5774 u36 36) u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2248,(R Z6873 u122 122),Z2248,Z2248⟩,⟨(R u127 Z3162 127),(R Z7724 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4688,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z6095,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2505,Z7019,Z2505,Z2505⟩,Z3321⟩,⟨⟨(R u1 Z415 1),Z5045,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6396 u24 24) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2697 u100 100),(R (R Z7293 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3601⟩,⟨⟨(R Z694 u46 46),(R (R Z5376 u36 36) u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z2050,Z6667,Z2050,Z2050⟩,⟨(R Z2885 u24 24),(R (R Z7539 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4292,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 (R u82 Z1010 82) 92),Z5824,(R u92 (R u82 Z1010 82) 92),(R u92 (R u82 Z1010 82) 92)⟩,⟨(R Z2289 u100 100),Z6922,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u110 Z3217 110),Z7757,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z284,Z4760,Z284,Z284⟩,⟨Z1454,(R (R Z6168 u74 74) u122 122),Z1454,Z1454⟩,⟨(R u113 Z2531 113),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3380⟩,⟨⟨(R u15 Z519 15),Z5137,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1817,(R (R Z6448 u89 89) u122 122),Z1817,Z1817⟩,⟨(R u113 Z2745 113),Z7355,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3641⟩,⟨⟨(R u79 Z746 79),(R (R Z5609 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2102,Z6728,Z2102,Z2102⟩,⟨(R u49 Z2921 49),(R (R (R Z7566 u24 24) u88 88) u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3849⟩⟩,⟨⟨⟨Z139,Z4460,Z139,Z139⟩,⟨(R Z1075 u81 81),Z5918,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2340,(R Z6961 u89 89),Z2340,Z2340⟩,⟨(R u127 Z3256 127),(R Z7842 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4866 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1515,(R Z6300 u89 89),Z1515,Z1515⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7097 u74 74) u89 89),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3454⟩,⟨⟨(R Z588 u28 28),Z5177,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z6536,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2792,Z7446,Z2792,Z2792⟩,Z3697⟩,⟨⟨(R u15 Z764 15),(R (R Z5669 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2144,(R (R (R Z6793 u24 24) u88 88) u89 89),Z2144,Z2144⟩,⟨Z3018,(R Z7615 u89 89),Z3018,Z3018⟩,Z3882⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4584 u36 36) u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1176 u88 88),(R Z6030 u74 74),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6993,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z378 u24 24),Z5001,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1606,(R (R Z6370 u24 24) u88 88),Z1606,Z1606⟩,⟨(R u113 Z2636 113),(R Z7130 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3539⟩,⟨⟨(R u79 Z648 79),(R (R Z5270 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1984,Z6584,Z1984,Z1984⟩,⟨(R u127 Z2841 127),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3761⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5748,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2204,(R Z6833 u94 94),Z2204,Z2204⟩,⟨Z3085,(R Z7700 u94 94),Z3085,Z3085⟩,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4108,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R Z5762 u36 36) u100 100),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2223,Z6839,Z2223,Z2223⟩,⟨(R u92 Z3115 92),(R Z7707 u94 94),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u1 Z199 1),Z4636,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1259 u26 26),(R (R Z6047 u24 24) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6999,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3294 127)⟩,⟨⟨Z397,(R (R Z5014 u36 36) u100 100),Z397,Z397⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z6375 u24 24) u88 88),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2656,(R Z7145 u74 74),Z2656,Z2656⟩,Z3561⟩,⟨⟨(R u79 Z660 79),(R (R Z5276 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2015,Z6607,Z2015,Z2015⟩,⟨(R u127 Z2852 127),(R (R Z7523 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4216 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,(R (R Z5779 u36 36) u100 100),Z970,Z970⟩,⟨Z2258,(R (R (R Z6887 u24 24) u74 74) u88 88),Z2258,Z2258⟩,⟨Z3175,(R (R Z7732 u94 94) u122 122),Z3175,Z3175⟩⟩,⟨⟨Z255,Z4720,Z255,Z255⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z6120 u74 74) u89 89),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u49 Z2515 49),(R Z7026 u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3327⟩,⟨⟨Z460,Z5066,Z460,Z460⟩,⟨(R u102 Z1756 102),(R (R Z6408 u89 89) u94 94),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2705 49),(R (R Z7313 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3615⟩,⟨⟨(R u15 Z728 15),(R (R Z5381 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z2059 102),(R Z6688 u122 122),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2902,(R (R Z7549 u24 24) u88 88),Z2902,Z2902⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4320,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1025,Z5841,Z1025,Z1025⟩,⟨(R Z2294 u100 100),(R (R (R Z6948 u24 24) u88 88) u94 94),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u63 Z3242 63),(R Z7768 u122 122),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u102 Z289 102),Z4838,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1494 u89 89) u94 94),(R Z6252 u94 94),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R (R (R Z7082 u24 24) u74 74) u88 88) u89 89),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3415⟩,⟨⟨(R u79 Z545 79),Z5146,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1896 u38 38),(R Z6504 u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2768,Z7380,Z2768,Z2768⟩,Z3651⟩,⟨⟨(R u79 Z751 79),(R (R Z5615 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2112,(R (R Z6735 u74 74) u89 89),Z2112,Z2112⟩,⟨(R u113 Z2955 113),(R (R Z7582 u89 89) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3863⟩⟩,⟨⟨⟨Z158,Z4488,Z158,Z158⟩,⟨Z1096,Z5972,Z1096,Z1096⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z6966 u89 89),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z341 79),Z4909,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1523 u26 26),(R (R (R Z6350 u24 24) u88 88) u89 89),(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u49 Z2597 49),(R (R Z7102 u74 74) u89 89),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3464⟩,⟨⟨(R u92 Z611 92),Z5205,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u102 Z1963 102),Z6547,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2799 102),(R (R (R Z7491 u24 24) u88 88) u89 89),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3726⟩,⟨⟨(R u79 Z785 79),Z5707,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2152,(R (R Z6804 u24 24) u88 88),Z2152,Z2152⟩,⟨(R u127 Z3045 127),(R Z7625 u89 89),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4124,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z925,(R (R Z5767 u36 36) u100 100),Z925,Z925⟩,⟨Z2238,Z6845,Z2238,Z2238⟩,⟨(R u63 Z3127 63),(R Z7715 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z207 1),Z4648,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1364 u28 28),(R Z6059 u94 94),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2475 u46 46),Z7003,(R Z2475 u46 46),(R Z2475 u46 46)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z403 u88 88),(R (R Z5019 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6383 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u36 36),(R Z7156 u74 74),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3579⟩,⟨⟨Z677,(R (R Z5317 u36 36) u100 100),Z677,Z677⟩,⟨Z2027,Z6632,Z2027,Z2027⟩,⟨Z2870,(R (R Z7528 u24 24) u88 88),Z2870,Z2870⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4240,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z996 u18 18) u24 24) u28 28),(R (R Z5784 u36 36) u100 100),(R (R (R Z996 u18 18) u24 24) u28 28),(R (R (R Z996 u18 18) u24 24) u28 28)⟩,⟨Z2271,(R Z6893 u74 74),Z2271,Z2271⟩,⟨Z3188,Z7741,Z3188,Z3188⟩⟩,⟨⟨(R Z271 u38 38),Z4740,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z6139 u74 74),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u49 Z2520 49),Z7034,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3359⟩,⟨⟨Z481,(R (R Z5117 u36 36) u100 100),Z481,Z481⟩,⟨(R Z1788 u36 36),(R Z6423 u89 89),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2727 113),(R Z7322 u89 89),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3619⟩,⟨⟨(R u15 Z735 15),(R (R Z5465 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z2070 102),(R Z6713 u74 74),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2909 u88 88),(R (R Z7554 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4424,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1052,Z5852,Z1052,Z1052⟩,⟨(R Z2319 u46 46),(R (R Z6952 u24 24) u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3249 127),(R Z7811 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4852,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1502,Z6272,Z1502,Z1502⟩,⟨(R u49 Z2544 49),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3433⟩,⟨⟨(R u79 Z556 79),(R (R Z5153 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1911,(R Z6516 u94 94),Z1911,Z1911⟩,⟨(R Z2778 u38 38),(R (R Z7401 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3670⟩,⟨⟨(R u79 Z755 79),Z5659,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2130,(R Z6742 u74 74),Z2130,Z2130⟩,⟨Z2976,(R Z7588 u89 89),Z2976,Z2976⟩,Z3873⟩⟩,⟨⟨⟨Z172,(R (R Z4516 u36 36) u100 100),Z172,Z172⟩,⟨(R u82 Z1121 82),(R Z5987 u94 94),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u110 (R u102 Z2388 102) 110),(R Z6984 u94 94),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,(R u63 Z3266 63)⟩,⟨⟨Z353,Z4920,Z353,Z353⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z7118 u74 74) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3505⟩,⟨⟨(R u15 Z621 15),(R (R Z5248 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z6563,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u63 Z2815 63),(R (R (R Z7498 u24 24) u88 88) u89 89),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3737⟩,⟨⟨(R u79 Z789 79),(R (R Z5713 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u110 Z2167 110),(R Z6811 u89 89),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u127 Z3057 127),(R Z7690 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4160,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,(R (R Z5771 u36 36) u100 100),Z941,Z941⟩,⟨Z2243,Z6867,Z2243,Z2243⟩,⟨(R u127 Z3152 127),(R Z7720 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4664,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1393 u89 89),Z6076,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2479,(R Z7015 u122 122),Z2479,Z2479⟩,Z3317⟩,⟨⟨(R u1 Z408 1),Z5039,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6392 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2694 u100 100),(R Z7170 u74 74),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3595⟩,⟨⟨Z685,Z5366,Z685,Z685⟩,⟨Z2038,(R Z6652 u122 122),Z2038,Z2038⟩,⟨(R Z2882 u24 24),(R (R Z7534 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3800⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4264,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u92 Z1004 92),Z5818,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2281,(R Z6899 u74 74),Z2281,Z2281⟩,⟨(R Z3200 u46 46),Z7749,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z276,Z4756,Z276,Z276⟩,⟨Z1447,(R Z6152 u74 74),Z1447,Z1447⟩,⟨(R u113 Z2527 113),(R (R Z7055 u74 74) u89 89),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3375⟩,⟨⟨(R Z485 u26 26),Z5134,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1813 u100 100),(R Z6437 u89 89),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2739 113),(R Z7348 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3635⟩,⟨⟨(R u79 Z743 79),(R (R Z5471 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2081 u100 100),Z6721,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u49 Z2914 49),(R (R (R Z7560 u24 24) u88 88) u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4448,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1071 u81 81),Z5890,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u110 Z2329 110),(R (R Z6957 u24 24) u88 88),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3253 127),(R Z7826 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4861 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1509,(R Z6292 u122 122),Z1509,Z1509⟩,⟨(R u113 Z2568 113),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3439⟩,⟨⟨Z576,Z5167,Z576,Z576⟩,⟨(R u102 Z1953 102),(R Z6528 u94 94),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2788,(R (R Z7409 u24 24) u88 88),Z2788,Z2788⟩,Z3691⟩,⟨⟨(R u15 Z761 15),(R (R Z5664 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2135,(R (R Z6765 u24 24) u88 88),Z2135,Z2135⟩,⟨(R Z2989 u26 26),(R Z7595 u89 89),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3879⟩⟩,⟨⟨⟨Z184,(R (R Z4572 u36 36) u100 100),Z184,Z184⟩,⟨(R Z1154 u24 24),Z6008,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u110 (R u102 Z2394 102) 110),(R Z6990 u94 94),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,(R u63 Z3270 63)⟩,⟨⟨Z366,(R (R Z4981 u36 36) u100 100),Z366,Z366⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6364 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R (R (R Z7127 u74 74) u94 94) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3521⟩,⟨⟨(R u79 Z645 79),Z5261,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1973 102),Z6572,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u127 Z2834 127),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3758⟩,⟨⟨(R u79 Z793 79),Z5735,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2191,(R Z6829 u94 94),Z2191,Z2191⟩,⟨Z3071,(R (R Z7696 u94 94) u122 122),Z3071,Z3071⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4184,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z965 u81 81),(R (R Z5775 u36 36) u100 100),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2249,Z6876,Z2249,Z2249⟩,⟨(R u127 Z3163 127),(R Z7725 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4704,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z6100 u122 122),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u49 Z2509 49),Z7020,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3323⟩,⟨⟨(R u1 Z426 1),Z5052,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z6398 u24 24) u88 88) u122 122),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2698 u100 100),(R (R (R Z7307 u24 24) u88 88) u89 89),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3603⟩,⟨⟨(R Z695 u46 46),(R (R Z5377 u36 36) u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6668,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2886,(R (R Z7541 u24 24) u88 88),Z2886,Z2886⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4304,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z5830,(R u92 (R u82 Z1011 82) 92),(R u92 (R u82 Z1011 82) 92)⟩,⟨(R Z2290 u100 100),Z6923,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R (R Z3225 u94 94) u122 122),Z7760,(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨Z285,(R (R Z4774 u36 36) u100 100),Z285,Z285⟩,⟨Z1465,Z6236,Z1465,Z1465⟩,⟨(R u113 Z2532 113),(R Z7072 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3395⟩,⟨⟨(R u15 Z531 15),(R (R Z5138 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1871,(R Z6496 u94 94),Z1871,Z1871⟩,⟨Z2750,Z7357,Z2750,Z2750⟩,Z3642⟩,⟨⟨(R u79 Z747 79),(R (R Z5610 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2104,Z6729,Z2104,Z2104⟩,⟨(R u49 Z2926 49),(R (R Z7578 u89 89) u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3854⟩⟩,⟨⟨⟨Z141,Z4464,Z141,Z141⟩,⟨Z1076,Z5930,Z1076,Z1076⟩,⟨Z2347,(R Z6962 u89 89),Z2347,Z2347⟩,⟨(R u127 Z3257 127),(R Z7847 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4867 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1516,Z6320,Z1516,Z1516⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7098 u74 74) u89 89),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3456⟩,⟨⟨(R Z590 u28 28),Z5189,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z6540,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u102 Z2793 102),Z7450,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3703⟩,⟨⟨(R u15 Z765 15),(R (R Z5671 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2145,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2145,Z2145⟩,⟨(R u63 Z3024 63),(R Z7616 u89 89),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3883⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z4588 u36 36) u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1177 u88 88),(R Z6031 u74 74),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6994,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨Z380,(R (R Z5002 u36 36) u100 100),Z380,Z380⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z6371 u24 24) u88 88),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨Z2645,(R Z7131 u74 74),Z2645,Z2645⟩,Z3553⟩,⟨⟨(R u79 Z656 79),(R (R Z5271 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1989,Z6595,Z1989,Z1989⟩,⟨(R u127 Z2846 127),(R (R (R Z7517 u24 24) u88 88) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3762⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5749,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2212,(R Z6834 u94 94),Z2212,Z2212⟩,⟨(R Z3094 u28 28),(R Z7702 u94 94),(R Z3094 u28 28),(R Z3094 u28 28)⟩,(R (R Z4084 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22086 ok22086)
