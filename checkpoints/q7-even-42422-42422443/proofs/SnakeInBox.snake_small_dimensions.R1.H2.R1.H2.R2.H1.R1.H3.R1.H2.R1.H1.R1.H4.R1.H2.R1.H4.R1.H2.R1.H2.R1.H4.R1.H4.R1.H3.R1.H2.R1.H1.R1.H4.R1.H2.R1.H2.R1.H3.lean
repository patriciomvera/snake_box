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
private def s28585 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561319460892) (lf 57349) (lf 57349)) (node (lf 91277957943850287122137102) (lf 954858784151683096) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51133398278171) (lf 954862082686812212) (lf 51133398278171) (lf 51133398278171)) (node (lf 9298289549712696230074) (lf 765702099828031524) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5033385995) (lf 107214463926324) (lf 5033385995) (lf 5033385995)) (node (lf 1499305) (lf 819750793317302300) (lf 1499305) (lf 1499305)) (node (lf 1876069) (lf 6567707497755597504520) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 7674737338654227218470) (lf 3408159) (lf 3408159))) (node (node (lf 117110136283283) (lf 131948911722512) (lf 117110136283283) (lf 117110136283283)) (node (lf 1630405) (lf 1116988376374771758) (lf 1630405) (lf 1630405)) (node (lf 16980418733) (lf 6272640659568023879692) (lf 16980418733) (lf 16980418733)) (node (lf 3277139) (lf 1044932977064640562) (lf 3277139) (lf 3277139))) (node (node (lf 8412526040113556504708) (lf 1116992771199516688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436448785) (lf 8855256905078282829868) (lf 5436448785) (lf 5436448785)) (node (lf 112434676543674628493180980) (lf 7305649324896429572116) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 13087604752))) (node (node (node (lf 1597579) (lf 107214598897718) (lf 1597579) (lf 1597579)) (node (lf 32439284441139) (lf 1080963973643681816) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241869901) (lf 9150666023434607001652) (lf 6241869901) (lf 6241869901)) (node (lf 974959) (lf 7674647265562168016932) (lf 974959) (lf 974959))) (node (node (lf 9463480452) (lf 981891933365026870) (lf 9463480452) (lf 9463480452)) (node (lf 16778748082) (lf 837769590141796380) (lf 16778748082) (lf 16778748082)) (node (lf 15369543845) (lf 74770817613832) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 1098971775351881770) (lf 3326247) (lf 3326247))) (node (node (lf 153933305790484) (lf 94569274638352) (lf 153933305790484) (lf 153933305790484)) (node (lf 50033081294923) (lf 1116992774421282870) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194287) (lf 882782497342357516) (lf 16175194287) (lf 16175194287)) (node (lf 3162467) (lf 936856480001851452) (lf 3162467) (lf 3162467))) (node (node (lf 8486322024707295297670) (lf 1080981565829988368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 8855392013067104190508) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618382004) (lf 801722100888240148) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 13086851088))) (node (node (node (lf 10000343173) (lf 810742495423397932) (lf 10000343173) (lf 10000343173)) (node (lf 33538661834789) (lf 981901273039798296) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725718491165) (lf 954876376337989708) (lf 68725718491165) (lf 68725718491165)) (node (lf 3260675) (lf 9002893903664964468772) (lf 3260675) (lf 3260675))) (node (node (lf 26939175837705) (lf 138551552344140) (lf 26939175837705) (lf 26939175837705)) (node (lf 1597507) (lf 138546787221532) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 7748515291257270468616) (lf 1908841) (lf 1908841)) (node (lf 3326259) (lf 120952453562416) (lf 3326259) (lf 3326259))) (node (node (lf 51131384569869) (lf 837764092583575568) (lf 51131384569869) (lf 51131384569869)) (node (lf 51132458688581) (lf 981901278274338900) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175145169) (lf 909804095509331980) (lf 16175145169) (lf 16175145169)) (node (lf 3178869) (lf 8117459212916736180292) (lf 3178869) (lf 3178869))) (node (node (lf 102816082665643) (lf 117653515763736) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132995510293) (lf 819750794793762862) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150697582724241866934) (lf 8560090972305744085012) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 95662008287256))) (node (node (node (lf 11208302727) (lf 878300895061114926) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573461) (lf 113260972589084) (lf 134702322573461) (lf 134702322573461)) (node (lf 106994141370981130044981282) (lf 9150666037728258162766) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 882796790993518630) (lf 3178773) (lf 3178773))) (node (node (lf 14161436819) (lf 1117012567442522202) (lf 14161436819) (lf 14161436819)) (node (lf 97926681115943859833552900) (lf 94569274900524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7181262891) (lf 8117234002149041668108) (lf 7181262891) (lf 7181262891)) (node (lf 3342661) (lf 990902974870536240) (lf 3342661) (lf 3342661))) (node (node (lf 1400995) (lf 819754091852234768) (lf 1400995) (lf 1400995)) (node (lf 131405666967755) (lf 7895990184446622285868) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315731) (lf 8117477196528920117260) (lf 16846315731) (lf 16846315731)) (node (lf 3506557) (lf 8117477228414757322822) (lf 3506557) (lf 3506557))) (node (node (lf 33538393350181) (lf 783720896249823256) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510330671253) (lf 9298276001523035996206) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 9002902902068126203924) (lf 8389615675) (lf 8389615675)) (lf 138551552344088)))) (node (node (node (node (lf 155655) (lf 136350381572124) (lf 155655) (lf 155655)) (node (lf 130853629149350) (lf 1116988373152940056) (lf 130853629149350) (lf 130853629149350)) (node (lf 12765696388745191374874) (lf 1116991671688069172) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 68727329235005) (lf 801730896981262372) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13624500363) (lf 981891933230809140) (lf 13624500363) (lf 13624500363)) (node (lf 2039977) (lf 1080959575597105180) (lf 2039977) (lf 2039977)) (node (lf 7852564549) (lf 8117233999950018412552) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 9002956955159259398182) (lf 3522847) (lf 3522847))) (node (node (lf 116560313360530) (lf 94560953008144) (lf 116560313360530) (lf 116560313360530)) (node (lf 14027382921) (lf 98967321411636) (lf 14027382921) (lf 14027382921)) (node (lf 138554573144236) (lf 7674593209172499939340) (lf 138554573144236) (lf 138554573144236)) (node (lf 3490135) (lf 8117450195821876772914) (lf 3490135) (lf 3490135))) (node (node (lf 10847144912192639614982) (lf 1116994970222805008) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16174948559) (lf 9150422824656682041388) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576213) (lf 8560027921910960783380) (lf 139104664576213) (lf 139104664576213)) (lf 98959536447504))) (node (node (node (lf 1089541) (lf 116561320149076) (lf 1089541) (lf 1089541)) (node (lf 102816485367955) (lf 1116994970222805016) (lf 102816485367955) (lf 102816485367955)) (node (lf 68725718605901) (lf 8855274924974350483510) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023663) (lf 882795691481989156) (lf 2023663) (lf 2023663))) (node (node (lf 11543879812) (lf 107214866579514) (lf 11543879812) (lf 11543879812)) (node (lf 33539064504349) (lf 981884780365135900) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047274567) (lf 801715504489578504) (lf 7047274567) (lf 7047274567)) (node (lf 3440941) (lf 8117504234619358806058) (lf 3440941) (lf 3440941))) (node (node (lf 1946378251) (lf 102265856147472) (lf 1946378251) (lf 1946378251)) (node (lf 99740291179273090748661770) (lf 981886984623177786) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 945832893065068556) (lf 16040911023) (lf 16040911023)) (node (lf 3342691) (lf 936859778536783932) (lf 3342691) (lf 3342691))) (node (node (lf 11342766217) (lf 1117024657037197328) (lf 11342766217) (lf 11342766217)) (node (lf 8929206034056162730178) (lf 9150666019036560490540) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 909808493555744788) (lf 2023543) (lf 2023543)) (lf 119859854393360))) (node (node (node (lf 11074117765) (lf 878304193461829676) (lf 11074117765) (lf 11074117765)) (node (lf 64324987412517) (lf 1080981565829988376) (lf 64324987412517) (lf 64324987412517)) (node (lf 16913244378) (lf 981901273039798348) (lf 16913244378) (lf 16913244378)) (node (lf 3350935) (lf 8117477209723059650596) (lf 3350935) (lf 3350935))) (node (node (lf 10035389073414974177288) (lf 1080977173353726030) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 680003) (lf 1117009263874179100) (lf 680003) (lf 680003)) (node (lf 1621361843598311524) (lf 8117477194329896861704) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3424567) (lf 909834881834975280) (lf 3424567) (lf 3424567))) (node (node (lf 10478164998020038606860) (lf 963864884028997648) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 44535388872717) (lf 1080981569588297814) (lf 44535388872717) (lf 44535388872717)) (node (lf 8255348851) (lf 1044912086343712780) (lf 8255348851) (lf 8255348851)) (node (lf 3252619) (lf 8560199085085080240196) (lf 3252619) (lf 3252619))) (node (node (lf 129205167038635) (lf 138546786828312) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916741) (lf 9150404811357684154414) (lf 14295916741) (lf 14295916741)) (node (lf 1693423836756623476) (lf 936830091722719252) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 107214866432024))) (node (node (node (lf 1122313) (lf 107214061273134) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 131952670539804) (lf 134702322458773) (lf 134702322458773)) (node (lf 1876163) (lf 936825693676232716) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 1044926379994775590) (lf 3375385) (lf 3375385))) (node (node (lf 46730922074131) (lf 1879244816) (lf 46730922074131) (lf 46730922074131)) (node (lf 47834057990151) (lf 981879288041783340) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925291) (lf 6272631652368769122316) (lf 1925291) (lf 1925291)) (node (lf 3260743) (lf 990906273405468720) (lf 3260743) (lf 3260743))) (node (node (lf 10773348927599370608674) (lf 954862082686615568) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 114363102478534) (lf 6862999537914772619308) (lf 114363102478534) (lf 114363102478534)) (node (lf 2007157) (lf 8117504218126684389388) (lf 2007157) (lf 2007157)) (node (lf 3408255) (lf 8560226109981379395658) (lf 3408255) (lf 3408255))) (node (node (lf 11068316684945203691532) (lf 927836086473162776) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1540295949585891350) (lf 7822239241346715402292) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8255266875) (lf 7748569341049868779540) (lf 8255266875) (lf 8255266875)) (lf 95668450738204)))) (node (node (node (node (lf 1204357) (lf 94569274638371) (lf 1204357) (lf 1204357)) (node (lf 62125695688749) (lf 98961147199512) (lf 62125695688749) (lf 62125695688749)) (node (lf 138003407855819) (lf 9298086853637220974644) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025498824769596) (lf 909817289648767012) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 24740957921293) (lf 1116999922052169780) (lf 24740957921293) (lf 24740957921293)) (node (lf 67624059232299) (lf 98961147199516) (lf 67624059232299) (lf 67624059232299)) (node (lf 16443580645) (lf 7674584199774221926408) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 936842186350526506) (lf 3260709) (lf 3260709))) (node (node (lf 1677910035) (lf 102258473926672) (lf 1677910035) (lf 1677910035)) (node (lf 14027366537) (lf 981883686088294452) (lf 14027366537) (lf 14027366537)) (node (lf 7584211023) (lf 765688906493804556) (lf 7584211023) (lf 7584211023)) (node (lf 3318163) (lf 9002920932959310135346) (lf 3318163) (lf 3318163))) (node (node (lf 127005875314855) (lf 136347495530512) (lf 127005875314855) (lf 127005875314855)) (node (lf 63228026216531) (lf 981879282807177260) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641205973) (lf 747678906030800916) (lf 136905641205973) (lf 136905641205973)) (lf 100059182293008))) (node (node (node (lf 4630585349) (lf 131952670539843) (lf 4630585349) (lf 4630585349)) (node (lf 133603213631667) (lf 119852807847960) (lf 133603213631667) (lf 133603213631667)) (node (lf 8389369941) (lf 8855401025763917086774) (lf 8389369941) (lf 8389369941)) (node (lf 1056893) (lf 990882084149493796) (lf 1056893) (lf 1056893))) (node (node (lf 5301723147) (lf 1080971125435793466) (lf 5301723147) (lf 5301723147)) (node (lf 68723570860061) (lf 102259682131996) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577798375) (lf 882780298319200264) (lf 16577798375) (lf 16577798375)) (node (lf 3211569) (lf 936846584397054000) (lf 3211569) (lf 3211569))) (node (node (lf 6107127819) (lf 117659019165712) (lf 6107127819) (lf 6107127819)) (node (lf 1053962173398212802) (lf 116559507521612) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856913457) (lf 801717703512834060) (lf 62129856913457) (lf 62129856913457)) (node (lf 3342697) (lf 945870276460675132) (lf 3342697) (lf 3342697))) (node (node (lf 15637749925) (lf 94560953008152) (lf 15637749925) (lf 15637749925)) (node (lf 1744981) (lf 810743595539005486) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 1044916484390125588) (lf 16712130803) (lf 16712130803)) (lf 138551552344080))) (node (node (node (lf 13221798021) (lf 954870334929666092) (lf 13221798021) (lf 13221798021)) (node (lf 64325524299797) (lf 1117024657037197336) (lf 64325524299797) (lf 64325524299797)) (node (lf 23623073872) (lf 981902372551442508) (lf 23623073872) (lf 23623073872)) (node (lf 3293449) (lf 9002947946860493013028) (lf 3293449) (lf 3293449))) (node (node (lf 1543675923) (lf 981901280086278228) (lf 1543675923) (lf 1543675923)) (node (lf 1728707) (lf 1117012562409111580) (lf 1728707) (lf 1728707)) (node (lf 15638257833) (lf 9003001974662858768392) (lf 15638257833) (lf 15638257833)) (node (lf 3506491) (lf 1044942872669356080) (lf 3506491) (lf 3506491))) (node (node (lf 188431) (lf 1135001672419213328) (lf 188431) (lf 188431)) (node (lf 12249052440094493458444) (lf 1117024660258488432) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8255332403) (lf 7748515293456293724172) (lf 8255332403) (lf 8255332403)) (node (lf 3449251) (lf 8560226106682844512324) (lf 3449251) (lf 3449251))) (node (node (lf 8633913991695749628042) (lf 100066832859160) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704470319253) (lf 981880382318805038) (lf 134704470319253) (lf 134704470319253)) (node (lf 2040055) (lf 7453367392674450538516) (lf 2040055) (lf 2040055)) (lf 116561319460888))) (node (node (node (lf 1188963496369373188) (lf 963877534318641198) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11437512784544503578646) (lf 819749693805658140) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1892547) (lf 6051162634893771505672) (lf 1892547) (lf 1892547)) (node (lf 3326235) (lf 882796790993616934) (lf 3326235) (lf 3326235))) (node (node (lf 46732801155093) (lf 98959536357392) (lf 46732801155093) (lf 46732801155093)) (node (lf 14430101703) (lf 810743601713020974) (lf 14430101703) (lf 14430101703)) (node (lf 16846250155) (lf 7231862344203410636812) (lf 16846250155) (lf 16846250155)) (node (lf 3195211) (lf 1098993765584617520) (lf 3195211) (lf 3195211))) (node (node (lf 99517413531813) (lf 1116991671687872528) (lf 99517413531813) (lf 99517413531813)) (node (lf 1712209) (lf 7896017206044386557996) (lf 1712209) (lf 1712209)) (node (lf 68727597867109) (lf 9002956940865608237068) (lf 68727597867109) (lf 68727597867109)) (node (lf 107214463729699) (lf 8117513262709334491216) (lf 107214463729699) (lf 107214463729699))) (node (node (lf 11611185293) (lf 1080958476085461016) (lf 11611185293) (lf 11611185293)) (node (lf 16577650887) (lf 9297978767246163886132) (lf 16577650887) (lf 16577650887)) (node (lf 16980599019) (lf 9002956945263654748180) (lf 16980599019) (lf 16980599019)) (lf 98960543219740)))) (node (node (node (node (lf 1204359) (lf 95668787241006) (lf 1204359) (lf 1204359)) (node (lf 11216124826914795126800) (lf 1080962874132037656) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 137453719216330) (lf 8855401024664405458996) (lf 137453719216330) (lf 137453719216330)) (node (lf 139105000128732) (lf 1098968476816900132) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 42334217805837) (lf 107214598144054) (lf 42334217805837) (lf 42334217805837)) (node (lf 94905178124558541550600218) (lf 981883680853491740) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876165) (lf 747672308961034248) (lf 1876165) (lf 1876165)) (node (lf 3211559) (lf 909820588183748650) (lf 3211559) (lf 3211559))) (node (node (lf 5838921751) (lf 119852807454736) (lf 5838921751) (lf 5838921751)) (node (lf 1712265) (lf 100066833039414) (lf 1712265) (lf 1712265)) (node (lf 7449731119) (lf 8560054939110678544396) (lf 7449731119) (lf 7449731119)) (node (lf 3473761) (lf 8560280139982768406578) (lf 3473761) (lf 3473761))) (node (node (lf 6715398561535624495238) (lf 1135020364117164048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410953392339) (lf 7822347323339725979692) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461493) (lf 8117315071340380995604) (lf 139104664461493) (lf 139104664461493)) (lf 102258473984016))) (node (node (node (lf 2483200005) (lf 138551552704636) (lf 2483200005) (lf 2483200005)) (node (lf 8929043885775664726162) (lf 954876376337989656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369885) (lf 1080966172667117626) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 7674728330355460833316) (lf 3162371) (lf 3162371))) (node (node (lf 26939175854093) (lf 117660831105100) (lf 26939175854093) (lf 26939175854093)) (node (lf 68723570745373) (lf 117653516156956) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781959) (lf 1098953083654209544) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 107756703416368) (lf 3162419) (lf 3162419))) (node (node (lf 51129237069837) (lf 138549740404752) (lf 51129237069837) (lf 51129237069837)) (node (lf 8634058124478159274122) (lf 136350717116492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323012656) (lf 8560090967907697573900) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3457393) (lf 1098993765584617532) (lf 3457393) (lf 3457393))) (node (node (lf 1400875) (lf 102258473926680) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 8043591159733843034158) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 7305712375291212873748) (lf 16577880247) (lf 16577880247)) (lf 94568939094040))) (node (node (node (lf 2617319431) (lf 1135001675037114412) (lf 2617319431) (lf 2617319431)) (node (lf 12148170917) (lf 98967321215004) (lf 12148170917) (lf 12148170917)) (node (lf 843877) (lf 1135026961187029068) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 9003001990056021557284) (lf 3375377) (lf 3375377))) (node (node (lf 3422773267) (lf 981902379597906006) (lf 3422773267) (lf 3422773267)) (node (lf 11953940565911115702338) (lf 783720904437121068) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16175145129) (lf 666609714691473420) (lf 16175145129) (lf 16175145129)) (node (lf 3178821) (lf 1044943972181000240) (lf 3178821) (lf 3178821))) (node (node (lf 352291) (lf 954858784151683088) (lf 352291) (lf 352291)) (node (lf 44535523106831) (lf 6715398563727063498796) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662547) (lf 7674737324360576057356) (lf 16443662547) (lf 16443662547)) (node (lf 3244411) (lf 8560280149878373056580) (lf 3244411) (lf 3244411))) (node (node (lf 26941055131661) (lf 116559507521560) (lf 26941055131661) (lf 26941055131661)) (node (lf 16443416773) (lf 9150512897748741242926) (lf 16443416773) (lf 16443416773)) (node (lf 2040041) (lf 8560172037099036901396) (lf 2040041) (lf 2040041)) (lf 131954482479128))) (node (node (node (lf 92368171745412) (lf 1135014320159031342) (lf 92368171745412) (lf 92368171745412)) (node (lf 16577388711) (lf 981879282806915100) (lf 16577388711) (lf 16577388711)) (node (lf 1990851) (lf 7453115184498247565320) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 7674728331454972461094) (lf 3473693) (lf 3473693))) (node (node (lf 83418980840616371656237074) (lf 113254932348944) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 127008023109831) (lf 927837192024866862) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980467885) (lf 7748371178268217606156) (lf 16980467885) (lf 16980467885)) (node (lf 3457359) (lf 882803388063383602) (lf 3457359) (lf 3457359))) (node (node (lf 99517413499013) (lf 927841584031383568) (lf 99517413499013) (lf 99517413499013)) (node (lf 7583965263) (lf 9297969755648862617644) (lf 7583965263) (lf 7583965263)) (node (lf 66528305913909) (lf 738671705970737172) (lf 66528305913909) (lf 66528305913909)) (node (lf 13086457872) (lf 9003002015344788996178) (lf 13086457872) (lf 13086457872))) (node (node (lf 26941189349391) (lf 819750793317302296) (lf 26941189349391) (lf 26941189349391)) (node (lf 2040021) (lf 8043618184630142189620) (lf 2040021) (lf 2040021)) (node (lf 16846315707) (lf 747687701318516772) (lf 16846315707) (lf 16846315707)) (lf 107214866432028))))) (node (node (node (node (node (lf 155653) (lf 117660831105052) (lf 155653) (lf 155653)) (node (lf 91277957943849737030778894) (lf 963865983540641816) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 67626206978075) (lf 963869282075770932) (lf 67626206978075) (lf 67626206978075)) (node (lf 2072701) (lf 765702100633337892) (lf 2072701) (lf 2072701))) (node (node (lf 5033517067) (lf 927848737702264884) (lf 5033517067) (lf 5033517067)) (node (lf 2039991) (lf 95662612267036) (lf 2039991) (lf 2039991)) (node (lf 7852597349) (lf 666607515668217864) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 7674755353052736733222) (lf 3440927) (lf 3440927))) (node (node (lf 117110136283269) (lf 136347495104528) (lf 117110136283269) (lf 117110136283269)) (node (lf 15637995717) (lf 1135002774884286510) (lf 15637995717) (lf 15637995717)) (node (lf 138554573144292) (lf 747674507984289804) (lf 138554573144292) (lf 138554573144292)) (node (lf 3359063) (lf 1098976173398392882) (lf 3359063) (lf 3359063))) (node (node (lf 1368103) (lf 1135007169977434128) (lf 1368103) (lf 1368103)) (node (lf 62127843418129) (lf 9150404810258172526636) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104933028083) (lf 7674584206371291693076) (lf 139104933028083) (lf 139104933028083)) (lf 94568939094032))) (node (node (node (lf 1335443) (lf 107214867333178) (lf 1335443) (lf 1335443)) (node (lf 92487031301390908245950482) (lf 1135007169977434136) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389369947) (lf 9298239976024551850036) (lf 8389369947) (lf 8389369947)) (node (lf 14093889000144529899582) (lf 8117369123332002562084) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 94567463469188) (lf 1080971125167358006) (lf 94567463469188) (lf 94567463469188)) (node (lf 16778748074) (lf 100060658843676) (lf 16778748074) (lf 16778748074)) (node (lf 1892455) (lf 882780298319101960) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 7674728333653995716650) (lf 3162411) (lf 3162411))) (node (node (lf 153933305790472) (lf 95668786282512) (lf 153933305790472) (lf 153933305790472)) (node (lf 58829174317131) (lf 1135007172930797622) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040943823) (lf 891789696731316236) (lf 16040943823) (lf 16040943823)) (node (lf 3195235) (lf 990899676335603772) (lf 3195235) (lf 3195235))) (node (node (lf 11342766245) (lf 1135024762163740688) (lf 11342766245) (lf 11342766245)) (node (lf 120410953375891) (lf 9150539918246993887276) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150688575524852891828) (lf 81367887380500) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 113262784528400))) (node (node (node (lf 11074084997) (lf 878300894926897196) (lf 11074084997) (lf 11074084997)) (node (lf 33538661834773) (lf 1080980466318344216) (lf 33538661834773) (lf 33538661834773)) (node (lf 139103053766869) (lf 1080977167783411788) (lf 139103053766869) (lf 139103053766869)) (node (lf 3285391) (lf 7674737337554715590692) (lf 3285391) (lf 3285391))) (node (node (lf 44531361882121) (lf 954876383787122766) (lf 44531361882121) (lf 44531361882121)) (node (lf 565315) (lf 1117005965339246620) (lf 565315) (lf 565315)) (node (lf 66528037642343) (lf 8117450172732132589576) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391797) (lf 127550328635440) (lf 3391797) (lf 3391797))) (node (node (lf 10478020865789331144716) (lf 94563100622864) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 42336231399437) (lf 1080980470076670036) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124957392) (lf 936825693676208140) (lf 132507124957392) (lf 132507124957392)) (node (lf 3277173) (lf 7674755369545411149892) (lf 3277173) (lf 3277173))) (node (node (lf 96218878664843) (lf 119852807454744) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327672045589) (lf 7822239238048180518958) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 9002812830075578630164) (lf 2039929) (lf 2039929)) (lf 107214061027352))) (node (node (node (lf 13355786375) (lf 819750800632234030) (lf 13355786375) (lf 13355786375)) (node (lf 12148056213) (lf 116559507521564) (lf 12148056213) (lf 12148056213)) (node (lf 1892581) (lf 9298276019115222040654) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 891803990382477350) (lf 3277077) (lf 3277077))) (node (node (lf 115460667506835) (lf 1135026965952036954) (lf 115460667506835) (lf 115460667506835)) (node (lf 14295801989) (lf 927836092513239084) (lf 14295801989) (lf 14295801989)) (node (lf 1958123) (lf 8559955859918876213260) (lf 1958123) (lf 1958123)) (node (lf 3162439) (lf 1044946171204288560) (lf 3162439) (lf 3162439))) (node (node (lf 1466531) (lf 837768490630152208) (lf 1466531) (lf 1466531)) (node (lf 131405666967751) (lf 9150368781461153497132) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315699) (lf 8560199054298754662412) (lf 16846315699) (lf 16846315699)) (node (lf 3539325) (lf 8117504250012521594950) (lf 3539325) (lf 3539325))) (node (node (lf 26941055082509) (lf 810742494416699416) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704470204565) (lf 6863008549512073887796) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255332443) (lf 7674755343157132083220) (lf 8255332443) (lf 8255332443)) (lf 11275624476)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136352529055772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15973343402) (lf 1135002771930857496) (lf 15973343402) (lf 15973343402)) (node (lf 12765696388745191309338) (lf 1135006070465986612) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14020102025499227619420) (lf 90163980402724) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 111062084059275) (lf 1080962874132037667) (lf 111062084059275) (lf 111062084059275)) (node (lf 136351657132200) (lf 1116988373152940060) (lf 136351657132200) (lf 136351657132200)) (node (lf 7852564517) (lf 9002677715489687502856) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 9003001991155533185062) (lf 3178789) (lf 3178789))) (node (node (lf 954862087049461892) (lf 95660598853648) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1908935) (lf 927840490559750196) (lf 1908935) (lf 1908935)) (node (lf 138554170441900) (lf 8117315066942334484492) (lf 138554170441900) (lf 138554170441900)) (node (lf 3539287) (lf 9002893911361545863218) (lf 3539287) (lf 3539287))) (node (node (lf 100617059377319) (lf 113254932774928) (lf 100617059377319) (lf 100617059377319)) (node (lf 16107839694) (lf 927836086473424940) (lf 16107839694) (lf 16107839694)) (node (lf 139104664576181) (lf 9002749779680795328532) (lf 139104664576181) (lf 139104664576181)) (lf 98966985670672))) (node (node (node (lf 872488965) (lf 117660831776854) (lf 872488965) (lf 872488965)) (node (lf 133603213615283) (lf 1135009369000722456) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398229021) (lf 1080963973643862070) (lf 51133398229021) (lf 51133398229021)) (node (lf 16779231470) (lf 891802890870947876) (lf 16779231470) (lf 16779231470))) (node (node (lf 1140973579) (lf 927848738104918074) (lf 1140973579) (lf 1140973579)) (node (lf 68723570860085) (lf 1080963973643681820) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274535) (lf 7231925392399170682888) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 9002956957358282653738) (lf 3359023) (lf 3359023))) (node (node (lf 3959660571) (lf 11274911760) (lf 3959660571) (lf 3959660571)) (node (lf 99740291233316286277107722) (lf 1080966176425508922) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040714415) (lf 990868890009862156) (lf 16040714415) (lf 16040714415)) (node (lf 3178857) (lf 945866977925742652) (lf 3178857) (lf 3178857))) (node (node (lf 15637749927) (lf 1135039055815114768) (lf 15637749927) (lf 15637749927)) (node (lf 8929188018558074372242) (lf 9298239971626505338924) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147479) (lf 936830091722620948) (lf 8121147479) (lf 8121147479)) (lf 131954482479120))) (node (node (node (lf 13221601413) (lf 94568939356204) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412501) (lf 1080983764853276696) (lf 64324987412501) (lf 64324987412501)) (node (lf 138553297944788) (lf 1080980466318344268) (lf 138553297944788) (lf 138553297944788)) (node (lf 3482023) (lf 7748569349845961801764) (lf 3482023) (lf 3482023))) (node (node (lf 10035389090457605750796) (lf 1117005970372755534) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1614019) (lf 1135023662652096540) (lf 1614019) (lf 1614019)) (node (lf 1621361844068098150) (lf 8117504215927661133832) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3506487) (lf 936856480001851440) (lf 3506487) (lf 3506487))) (node (node (lf 10478164998020038557708) (lf 981879282806915088) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 51132727140365) (lf 1117010366607327318) (lf 51132727140365) (lf 51132727140365)) (node (lf 7852679251) (lf 1098955282677465100) (lf 7852679251) (lf 7852679251)) (node (lf 3375481) (lf 9002920942854914785348) (lf 3375481) (lf 3375481))) (node (node (lf 8633913991695816810658) (lf 94569274638360) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16443416787) (lf 9297978763947629002798) (lf 16443416787) (lf 16443416787)) (node (lf 1693423836756623464) (lf 990873288056471572) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 10939367448))) (node (node (node (lf 13745036271623) (lf 927837191689322542) (lf 13745036271623) (lf 13745036271623)) (node (lf 1098977826827436180) (lf 136350717116444) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1876131) (lf 90164181827620) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 1098969576328527910) (lf 3424537) (lf 3424537))) (node (node (lf 29139004465171) (lf 11274485776) (lf 29139004465171) (lf 29139004465171)) (node (lf 12027736550504854511682) (lf 1080958479844114476) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 738667307924226060) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 1044949469739221040) (lf 3293511) (lf 3293511))) (node (node (lf 10773348923200854310916) (lf 963869282075574288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130855844045002) (lf 810742496027377708) (lf 130855844045002) (lf 130855844045002)) (node (lf 68727597867123) (lf 8560226075896518934540) (lf 68727597867123) (lf 68727597867123)) (node (lf 3441023) (lf 8117513259410799607882) (lf 3441023) (lf 3441023))) (node (node (lf 95119232770189) (lf 954857684640038936) (lf 95119232770189) (lf 95119232770189)) (node (lf 1540295949585793046) (lf 8043600170231632674868) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 8255135803) (lf 8117504222524730900500) (lf 8255135803) (lf 8255135803)) (lf 107214061027356)))) (node (node (node (node (lf 1335429) (lf 94569275613228) (lf 1335429) (lf 1335429)) (node (lf 62125695688721) (lf 927840484519739416) (lf 62125695688721) (lf 62125695688721)) (node (lf 1126020867820241098) (lf 8855392017465150701620) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16980599029) (lf 936838887815643172) (lf 16980599029) (lf 16980599029))) (node (node (lf 42333143965709) (lf 1135006073083625524) (lf 42333143965709) (lf 42333143965709)) (node (lf 67623924949019) (lf 927840484519739420) (lf 67623924949019) (lf 67623924949019)) (node (lf 15638241477) (lf 8117306057544056471560) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 801734196187250730) (lf 3309861) (lf 3309861))) (node (node (lf 1677910023) (lf 5100503056) (lf 1677910023) (lf 1677910023)) (node (lf 1908933) (lf 1080962877890625588) (lf 1908933) (lf 1908933)) (node (lf 7584210991) (lf 7231889365801174908940) (lf 7584210991) (lf 7584210991)) (node (lf 3375457) (lf 8117504239017405317170) (lf 3375457) (lf 3375457))) (node (node (lf 100617059360903) (lf 138546787221520) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222141603906) (lf 1080958476085723180) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641205941) (lf 7231871355800711905300) (lf 136905641205941) (lf 136905641205941)) (lf 100066497314832))) (node (node (node (lf 1409392645) (lf 131954482937968) (lf 1409392645) (lf 1409392645)) (node (lf 133603213598867) (lf 131948912148504) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241820701) (lf 9150548930943806783542) (lf 6241820701) (lf 6241820701)) (node (lf 8658034801) (lf 1044925280483246116) (lf 8658034801) (lf 8658034801))) (node (node (lf 5301723143) (lf 1135014320964337722) (lf 5301723143) (lf 5301723143)) (node (lf 33538661785629) (lf 1116994970222805020) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257831) (lf 936823494652952584) (lf 15638257831) (lf 15638257831)) (node (lf 3244337) (lf 990889780730806320) (lf 3244337) (lf 3244337))) (node (node (lf 6107389979) (lf 119858042454032) (lf 6107389979) (lf 6107389979)) (node (lf 981897982089117834) (lf 117659019165772) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 70926084153393) (lf 7231925394598193938444) (lf 70926084153393) (lf 70926084153393)) (node (lf 3285391) (lf 990906273405468732) (lf 3285391) (lf 3285391))) (node (node (lf 128104447385737) (lf 95660598853656) (lf 128104447385737) (lf 128104447385737)) (node (lf 51132995625029) (lf 7600869301964008489006) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130791) (lf 1098959680723877908) (lf 16712130791) (lf 16712130791)) (lf 13086457880))) (node (node (node (lf 7231862348606289805445) (lf 981891932693938220) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64324987297813) (lf 1135043453861691416) (lf 64324987297813) (lf 64324987297813)) (node (lf 23623368796) (lf 1080981565829988428) (lf 23623368796) (lf 23623368796)) (node (lf 3326217) (lf 8117513238520078680100) (lf 3326217) (lf 3326217))) (node (node (lf 1812111379) (lf 1080980471888609364) (lf 1812111379) (lf 1812111379)) (node (lf 1613893) (lf 1135026961187029020) (lf 1613893) (lf 1613893)) (node (lf 16175145189) (lf 6051198665889813790732) (lf 16175145189) (lf 16175145189)) (node (lf 3522875) (lf 1098986069003108400) (lf 3522875) (lf 3522875))) (node (node (lf 1288063580033433614) (lf 810743593928343568) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 12249052440094493409292) (lf 1135039058768003184) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 7718199347) (lf 8117450174931155845132) (lf 7718199347) (lf 7718199347)) (node (lf 3506553) (lf 9002947964452679057476) (lf 3506553) (lf 3506553))) (node (node (lf 1417261) (lf 102265856147480) (lf 1417261) (lf 1417261)) (node (lf 14832804037) (lf 1080959575597350958) (lf 14832804037) (lf 14832804037)) (node (lf 16712114409) (lf 7674728321559367811092) (lf 16712114409) (lf 16712114409)) (lf 117658683621400))) (node (node (node (lf 1188963496839159812) (lf 981891932828155950) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11437512784544503480342) (lf 94563100622876) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1892515) (lf 6272523563778688778248) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 936839987327369254) (lf 3375389) (lf 3375389))) (node (node (lf 29139004465157) (lf 100059182202896) (lf 29139004465157) (lf 29139004465157)) (node (lf 15503843527) (lf 819750800967778350) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 7305649320498383061004) (lf 15772246187) (lf 15772246187)) (node (lf 3391821) (lf 1044956066809086000) (lf 3391821) (lf 3391821))) (node (node (lf 95119098552453) (lf 1135006070465789968) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436465229) (lf 8043591158634331406380) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867093) (lf 8560280119092047478796) (lf 68727597867093) (lf 68727597867093)) (node (lf 117660831105059) (lf 9002956978249003581520) (lf 117660831105059) (lf 117660831105059))) (node (node (lf 95119165653132) (lf 1116987273641295896) (lf 95119165653132) (lf 95119165653132)) (node (lf 135254360342726) (lf 837768491838160948) (lf 135254360342726) (lf 135254360342726)) (node (lf 16980599003) (lf 8560280123490093989908) (lf 16980599003) (lf 16980599003)) (lf 107214463729692)))) (node (node (node (node (lf 1597575) (lf 107214062026798) (lf 1597575) (lf 1597575)) (node (lf 1369155862660497424) (lf 1116991671687872536) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 137453652033738) (lf 9298122882434240004148) (lf 137453652033738) (lf 137453652033738)) (node (lf 1056887) (lf 801730897652367396) (lf 1056887) (lf 1056887))) (node (node (lf 80999653353768227677749252) (lf 927848737836482614) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 138001260109995) (lf 1080962874132037660) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876133) (lf 9002758780282980319240) (lf 1876133) (lf 1876133)) (node (lf 3227943) (lf 936842186350624810) (lf 3227943) (lf 3227943))) (node (node (lf 13745439023113) (lf 131948911755280) (lf 13745439023113) (lf 13745439023113)) (node (lf 1908873) (lf 954863187835650102) (lf 1908873) (lf 1908873)) (node (lf 16175194347) (lf 9002776796880513089548) (lf 16175194347) (lf 16175194347)) (node (lf 3490145) (lf 9003001997752602951730) (lf 3490145) (lf 3490145))) (node (node (lf 8486322024707362447522) (lf 1080980466318344208) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605092925651) (lf 8855364991469339918380) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664330421) (lf 9002758786880050085908) (lf 139104664330421) (lf 139104664330421)) (lf 102265520603152))) (node (node (node (lf 4630683653) (lf 783720904101576748) (lf 4630683653) (lf 4630683653)) (node (lf 8929061900174174208146) (lf 1080977167783411736) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718556749) (lf 1116994970222952506) (lf 68725718556749) (lf 68725718556749)) (node (lf 3187075) (lf 7748515306650433257508) (lf 3187075) (lf 3187075))) (node (node (lf 44531361898509) (lf 119859854393420) (lf 44531361898509) (lf 44531361898509)) (node (lf 516155) (lf 119852807847964) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 7305793433487435923464) (lf 16577781927) (lf 16577781927)) (node (lf 3195187) (lf 108856349261872) (lf 3195187) (lf 3195187))) (node (node (lf 33537050976269) (lf 783720896249823248) (lf 33537050976269) (lf 33537050976269)) (node (lf 44535388921925) (lf 138549740404812) (lf 44535388921925) (lf 44535388921925)) (node (lf 111225898279995991730552880) (lf 9002812825677532119052) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3482023) (lf 1098999263142838332) (lf 3482023) (lf 3482023))) (node (node (lf 32438747504683) (lf 5100503064) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734814781461) (lf 8855247898978539700270) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 7674647256766074994708) (lf 16577781975) (lf 16577781975)) (lf 94562496643096))) (node (node (node (lf 4764803079) (lf 810743593928343587) (lf 4764803079) (lf 4764803079)) (node (lf 12148170901) (lf 100066832859164) (lf 12148170901) (lf 12148170901)) (node (lf 942181) (lf 1117024657037197388) (lf 942181) (lf 942181)) (node (lf 3440913) (lf 9003056033251550101540) (lf 3440913) (lf 3440913))) (node (node (lf 5570453523) (lf 1080981571400237142) (lf 5570453523) (lf 5570453523)) (node (lf 11953868503918561476612) (lf 810742502201393196) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16712016041) (lf 7231790286609372577804) (lf 16712016041) (lf 16712016041)) (node (lf 3195205) (lf 1098987168514752560) (lf 3195205) (lf 3195205))) (node (node (lf 417827) (lf 1080959575597105168) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 783720898263105580) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 8117459182130410602508) (lf 16443662515) (lf 16443662515)) (node (lf 3375485) (lf 9003002007648207601732) (lf 3375485) (lf 3375485))) (node (node (lf 33538124898341) (lf 117659019165720) (lf 33538124898341) (lf 33538124898341)) (node (lf 14295802005) (lf 9298086850338686091310) (lf 14295802005) (lf 14295802005)) (node (lf 2056315) (lf 9002893894868871446548) (lf 2056315) (lf 2056315)) (lf 136352529055768))) (node (node (node (lf 1138699) (lf 878301994975412276) (lf 1138699) (lf 1138699)) (node (lf 135801968418983) (lf 1080958476085461020) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990819) (lf 7674476113383164837896) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 7748515307749944885286) (lf 3490077) (lf 3490077))) (node (node (lf 83418980840614172431630340) (lf 116553869885456) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 118211393151111) (lf 954858789789138990) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980517093) (lf 8117306059743079727116) (lf 16980517093) (lf 16980517093)) (node (lf 3211601) (lf 909824986230259762) (lf 3211601) (lf 3211601))) (node (node (lf 8412526040113757855906) (lf 954863182198259728) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5436465169) (lf 6863008545114027376684) (lf 5436465169) (lf 5436465169)) (node (lf 68727329169461) (lf 6567779561946705330196) (lf 68727329169461) (lf 68727329169461)) (node (lf 11274575888) (lf 9003056064037875679324) (lf 11274575888) (lf 11274575888))) (node (node (lf 26941189316623) (lf 837765192095219736) (lf 26941189316623) (lf 26941189316623)) (node (lf 16644751572) (lf 8855274923874838855732) (lf 16644751572) (lf 16644751572)) (node (lf 16846250203) (lf 747687702123823140) (lf 16846250203) (lf 16846250203)) (lf 10939367452))))) (node (node (node (node (node (lf 286725) (lf 119859854393372) (lf 286725) (lf 286725)) (node (lf 131403384971431) (lf 981880382318559256) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626072629275) (lf 981883680853688372) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732084797) (lf 7674611236765148987428) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 11476770955) (lf 954870335466537012) (lf 11476770955) (lf 11476770955)) (node (lf 1482921) (lf 927837185984806940) (lf 1482921) (lf 1482921)) (node (lf 7047258181) (lf 7231790284410349322248) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 8117504232420335550502) (lf 3473695) (lf 3473695))) (node (node (lf 98966046916740) (lf 138546786795536) (lf 98966046916740) (lf 98966046916740)) (node (lf 13356277897) (lf 819754099502661684) (lf 13356277897) (lf 13356277897)) (node (lf 1135039063198040236) (lf 7231871351402665394188) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3424599) (lf 7453367409167124955186) (lf 3424599) (lf 3424599))) (node (node (lf 56628540203047) (lf 927843783054671888) (lf 56628540203047) (lf 56628540203047)) (node (lf 7583965201) (lf 9297978762848117375020) (lf 7583965201) (lf 7583965201)) (node (lf 136905641320661) (lf 7748371182666264117268) (lf 136905641320661) (lf 136905641320661)) (lf 107213926793232))) (node (node (node (lf 1597587) (lf 13087604812) (lf 1597587) (lf 1597587)) (node (lf 92487031319405306755432466) (lf 954865381221548056) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241869853) (lf 9298276004821570879540) (lf 6241869853) (lf 6241869853)) (node (lf 2056439) (lf 8560090981101837107236) (lf 2056439) (lf 2056439))) (node (node (lf 11543879818) (lf 1116999922186387510) (lf 11543879818) (lf 11543879818)) (node (lf 137451504287914) (lf 927841584031383580) (lf 137451504287914) (lf 137451504287914)) (node (lf 7449944167) (lf 936823494652854280) (lf 7449944167) (lf 7449944167)) (node (lf 3244331) (lf 8117450191423830261802) (lf 3244331) (lf 3244331))) (node (node (lf 153933305774088) (lf 98967321214992) (lf 153933305774088) (lf 153933305774088)) (node (lf 43435877294091) (lf 102265856294970) (lf 43435877294091) (lf 43435877294091)) (node (lf 16040943791) (lf 909804095509233676) (lf 16040943791) (lf 16040943791)) (node (lf 3260771) (lf 1044942872669356092) (lf 3260771) (lf 3260771))) (node (node (lf 92919941079177) (lf 1117012562409111568) (lf 92919941079177) (lf 92919941079177)) (node (lf 133605092909203) (lf 9298113870836938735660) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298262528114529304756) (lf 882786895388868628) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 116561319460880))) (node (node (node (lf 13221568645) (lf 819749701120606252) (lf 13221568645) (lf 13221568645)) (node (lf 64325524299827) (lf 1117009263874179096) (lf 64325524299827) (lf 64325524299827)) (node (lf 138553297944788) (lf 1117005965339246668) (lf 138553297944788) (lf 138553297944788)) (node (lf 3293443) (lf 9002902910864219226148) (lf 3293443) (lf 3293443))) (node (node (lf 44533509398541) (lf 963883583041880142) (lf 44533509398541) (lf 44533509398541)) (node (lf 581699) (lf 981901273039798300) (lf 581699) (lf 581699)) (node (lf 66528037642341) (lf 9002893888271801679880) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 134148203708464) (lf 3424565) (lf 3424565))) (node (node (lf 10478164980977407000588) (lf 927836086473162768) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 51132458688525) (lf 1117009267095699540) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 945832893065166860) (lf 1990771) (lf 1990771)) (node (lf 3309941) (lf 7748542345840383574084) (lf 3309941) (lf 3309941))) (node (node (lf 129204361732267) (lf 131948911755288) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327135043605) (lf 7896026214343152943150) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393833) (lf 882786895388966932) (lf 66528440393833) (lf 66528440393833)) (lf 107214463729688))) (node (node (node (lf 13356032135) (lf 878301994572759086) (lf 13356032135) (lf 13356032135)) (node (lf 16443154597) (lf 117659019165724) (lf 16443154597) (lf 16443154597)) (node (lf 1925349) (lf 9150666042126304673878) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 936839987327270950) (lf 3293461) (lf 3293461))) (node (node (lf 1220629) (lf 1117024662070427760) (lf 1220629) (lf 1220629)) (node (lf 1026937276495052932) (lf 954857690277511212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056427) (lf 9002677717688710758412) (lf 2056427) (lf 2056427)) (node (lf 3211591) (lf 1098989367538040880) (lf 3211591) (lf 3211591))) (node (node (lf 1351717) (lf 98961147199504) (lf 1351717) (lf 1351717)) (node (lf 131405532717255) (lf 9297942734051098345516) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 9002920912068589207564) (lf 16309182643) (lf 16309182643)) (node (lf 3359103) (lf 9002947965552190685254) (lf 3359103) (lf 3359103))) (node (node (lf 33538393350157) (lf 819749693805658136) (lf 33538393350157) (lf 33538393350157)) (node (lf 9003002017000365523092) (lf 819754093328646196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255332411) (lf 8117477200926966628372) (lf 8255332411) (lf 8255332411)) (lf 13087604764)))) (node (node (node (node (lf 1106053) (lf 138549404860444) (lf 1106053) (lf 1106053)) (node (lf 15973343398) (lf 819754091852234776) (lf 15973343398) (lf 15973343398)) (node (lf 121510733439179) (lf 8855364995867386429492) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 882795691481890852) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1155085) (lf 1080962874132160564) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 819754091852234780) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 6567779555349635563528) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 93462515286058) (lf 3195173) (lf 3195173))) (node (node (lf 954862087049461892) (lf 98959536390160) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1630345) (lf 954862088324022324) (lf 1630345) (lf 1630345)) (node (lf 138554573095084) (lf 9002758782482003574796) (lf 138554573095084) (lf 138554573095084)) (node (lf 3359067) (lf 9002902918560800620594) (lf 3359067) (lf 3359067))) (node (node (lf 96218610196615) (lf 116553870311440) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728595) (lf 954857684640301100) (lf 1728595) (lf 1728595)) (node (lf 134706483601589) (lf 747678905225494548) (lf 134706483601589) (lf 134706483601589)) (lf 98960543219728))) (node (node (node (lf 1409359877) (lf 119859855032410) (lf 1409359877) (lf 1409359877)) (node (lf 133602810945683) (lf 113254932774936) (lf 133602810945683) (lf 133602810945683)) (node (lf 68725718605853) (lf 1135007169977614390) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 909817289648865316) (lf 8658067577) (lf 8658067577))) (node (node (lf 3154255887) (lf 954870335869190202) (lf 3154255887) (lf 3154255887)) (node (lf 33539064438813) (lf 1116992771199516700) (lf 33539064438813) (lf 33539064438813)) (node (lf 6912794663) (lf 8117369107938839773192) (lf 6912794663) (lf 6912794663)) (node (lf 3506479) (lf 97860561813552) (lf 3506479) (lf 3506479))) (node (node (lf 6107144219) (lf 113260972589072) (lf 6107144219) (lf 6107144219)) (node (lf 120410416439435) (lf 1116994973444538426) (lf 120410416439435) (lf 120410416439435)) (node (lf 8855513644349823500462) (lf 1044912086343614476) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211625) (lf 990902974870536252) (lf 3211625) (lf 3211625))) (node (node (lf 128104447402121) (lf 1135043453861691408) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929206032956583854226) (lf 9298276000423524368428) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147447) (lf 945837291111579668) (lf 8121147447) (lf 8121147447)) (lf 136352529055760))) (node (node (node (lf 11074183301) (lf 107213927055404) (lf 11074183301) (lf 11074183301)) (node (lf 33538661720085) (lf 1117012562409111576) (lf 33538661720085) (lf 33538661720085)) (node (lf 16913244372) (lf 1117009263874179148) (lf 16913244372) (lf 16913244372)) (node (lf 3178761) (lf 8117504231320823922724) (lf 3178761) (lf 3178761))) (node (node (lf 10035389090457605750792) (lf 1135020368882270286) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1630403) (lf 1135024762163740700) (lf 1630403) (lf 1630403)) (node (lf 1621361844068098148) (lf 8117513223126915891208) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522871) (lf 945863679390810160) (lf 3522871) (lf 3522871))) (node (node (lf 221207) (lf 1080958476085461008) (lf 221207) (lf 221207)) (node (lf 51132458639373) (lf 1135024765116842070) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679219) (lf 7453367388276404027404) (lf 7852679219) (lf 7852679219)) (node (lf 3408249) (lf 7748569367438147846212) (lf 3408249) (lf 3408249))) (node (node (lf 8633859947400709554314) (lf 95668786282520) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916693) (lf 9297996778346138517550) (lf 14295916693) (lf 14295916693)) (node (lf 16712130805) (lf 1044916484390223892) (lf 16712130805) (lf 16712130805)) (lf 13086851096))) (node (node (node (lf 13745036271621) (lf 927848737299611694) (lf 13745036271621) (lf 13745036271621)) (node (lf 1499191) (lf 138549740404764) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 114354578513968) (lf 1925351) (lf 1925351)) (node (lf 3473689) (lf 801731997163995174) (lf 3473689) (lf 3473689))) (node (node (lf 29139004497941) (lf 94560952975376) (lf 29139004497941) (lf 29139004497941)) (node (lf 12027736546106338197510) (lf 1116987276863143980) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 6567779557548658819084) (lf 16040943787) (lf 16040943787)) (node (lf 3342663) (lf 1098992666072973360) (lf 3342663) (lf 3342663))) (node (node (lf 10773348927598900822020) (lf 981883680853491728) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130855844044998) (lf 7600869300864496861228) (lf 130855844044998) (lf 130855844044998)) (node (lf 66528306159669) (lf 9002947933666353479692) (lf 66528306159669) (lf 66528306159669)) (node (lf 3506559) (lf 8560280153176907939914) (lf 3506559) (lf 3506559))) (node (node (lf 11611234469) (lf 963864884028997656) (lf 11611234469) (lf 11611234469)) (node (lf 14430134471) (lf 8855256909476329340980) (lf 14430134471) (lf 14430134471)) (node (lf 114248065300118170422165562) (lf 9002947938064399990804) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (lf 98959536447516)))) (node (node (node (node (lf 1597573) (lf 94569274826796) (lf 1597573) (lf 1597573)) (node (lf 62125695672337) (lf 954862082686615576) (lf 62125695672337) (lf 62125695672337)) (node (lf 120960977617098) (lf 9298113875234985246772) (lf 120960977617098) (lf 120960977617098)) (node (lf 16980599005) (lf 990882084149395492) (lf 16980599005) (lf 16980599005))) (node (node (lf 42334217707533) (lf 1135014320561684532) (lf 42334217707533) (lf 42334217707533)) (node (lf 94902964506261946789871642) (lf 954862082686615580) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15638241445) (lf 9002749773083725561864) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 882798990016872490) (lf 3326245) (lf 3326245))) (node (node (lf 3691192343) (lf 113254932381712) (lf 3691192343) (lf 3691192343)) (node (lf 1613961) (lf 1116991674909655092) (lf 1613961) (lf 1613961)) (node (lf 7449960527) (lf 7674611223571009454092) (lf 7449960527) (lf 7449960527)) (node (lf 3408225) (lf 9002947954557074407474) (lf 3408225) (lf 3408225))) (node (node (lf 127005875364007) (lf 1080977167783411728) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438002440724053245970) (lf 1116987273641558060) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641074869) (lf 7674593213570546450452) (lf 136905641074869) (lf 136905641074869)) (lf 100060054863888))) (node (node (node (lf 2483134469) (lf 136352529449080) (lf 2483134469) (lf 2483134469)) (node (lf 6863008549520194945170) (lf 136347495530520) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8389369933) (lf 9298122883533751631926) (lf 8389369933) (lf 8389369933)) (node (lf 1056889) (lf 1098968476816998436) (lf 1056889) (lf 1056889))) (node (node (lf 5301985295) (lf 113262784528460) (lf 5301985295) (lf 5301985295)) (node (lf 68723570810925) (lf 113254932774940) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911047) (lf 990866690986704904) (lf 16040911047) (lf 16040911047)) (node (lf 3309873) (lf 1044932977064558640) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957988797898440714) (lf 131952670539792) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1053955576127045770) (lf 119858042454092) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129454063665) (lf 7748434228663000907788) (lf 62129454063665) (lf 62129454063665)) (node (lf 3375473) (lf 1098992666072973372) (lf 3375473) (lf 3375473))) (node (node (lf 15637749897) (lf 98959536390168) (lf 15637749897) (lf 15637749897)) (node (lf 64327672045651) (lf 7822230230848925761582) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130775) (lf 801722101559345172) (lf 16712130775) (lf 16712130775)) (lf 13087604760))) (node (node (node (lf 1105927) (lf 1116987276527599660) (lf 1105927) (lf 1105927)) (node (lf 11363716799950764785684) (lf 94569274638364) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 193522637176912) (lf 1080983764853276748) (lf 193522637176912) (lf 193522637176912)) (node (lf 3293453) (lf 9002956954059747770404) (lf 3293453) (lf 3293453))) (node (node (lf 3422724115) (lf 1117009268907638868) (lf 3422724115) (lf 3422724115)) (node (lf 55531042086981) (lf 1117024657037197340) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241449) (lf 6272559594774731063308) (lf 15638241449) (lf 15638241449)) (node (lf 3350935) (lf 936857579513495600) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 819750793317302288) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 1135043456814514296) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 8560172032700990390284) (lf 16577896691) (lf 16577896691)) (node (lf 3187075) (lf 8117513256112264724548) (lf 3187075) (lf 3187075))) (node (node (lf 26941055131685) (lf 11274911768) (lf 26941055131685) (lf 26941055131685)) (node (lf 16443482325) (lf 1116988373153185838) (lf 16443482325) (lf 16443482325)) (node (lf 16712114409) (lf 7748515297854340235284) (lf 16712114409) (lf 16712114409)) (lf 117660831105048))) (node (node (node (lf 11342520455) (lf 1080971124630487086) (lf 11342520455) (lf 11342520455)) (node (lf 12282388647) (lf 927836086473162780) (lf 12282388647) (lf 12282388647)) (node (lf 1990891) (lf 630578718649188360) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 990883183661121574) (lf 3391773) (lf 3391773))) (node (node (lf 46732801187861) (lf 102258473893904) (lf 46732801187861) (lf 46732801187861)) (node (lf 13893165191) (lf 837765199477293102) (lf 13893165191) (lf 13893165191)) (node (lf 16980517099) (lf 7453223273088327909388) (lf 16980517099) (lf 16980517099)) (node (lf 3359055) (lf 1098999263142838320) (lf 3359055) (lf 3359055))) (node (node (lf 125905692598437) (lf 837769590141796368) (lf 125905692598437) (lf 125905692598437)) (node (lf 62127843434573) (lf 8855247897879028072492) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727597867061) (lf 9003001976861882023948) (lf 68727597867061) (lf 68727597867061)) (node (lf 13086425104) (lf 8560280156475442823248) (lf 13086425104) (lf 13086425104))) (node (node (lf 1433647) (lf 1135001672419213336) (lf 1433647) (lf 1433647)) (node (lf 1761493) (lf 7600896326860307644468) (lf 1761493) (lf 1761493)) (node (lf 16980598971) (lf 9003001981259928535060) (lf 16980598971) (lf 16980598971)) (lf 107214597963804)))) (node (node (node (node (lf 1204363) (lf 98967321337908) (lf 1204363) (lf 1204363)) (node (lf 1369155862660481040) (lf 1135006070465789976) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1810525) (lf 9150566944242804670516) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 7231925407792333471780) (lf 1007735) (lf 1007735))) (node (node (lf 81000834017446539126980612) (lf 954870335600754742) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550815914) (lf 1116991671687872540) (lf 12550815914) (lf 12550815914)) (node (lf 16443547845) (lf 765686707470549000) (lf 16443547845) (lf 16443547845)) (node (lf 3260711) (lf 990885382684377130) (lf 3260711) (lf 3260711))) (node (node (lf 1261021641035644936) (lf 136347495137296) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1044949476048404616) (lf 963870387090407478) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16175194343) (lf 801717702841729036) (lf 16175194343) (lf 16175194343)) (node (lf 3514795) (lf 9003056040948131495986) (lf 3514795) (lf 3514795))) (node (node (lf 8486285992611741450374) (lf 1117009263874179088) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133605361361107) (lf 9150512896649229615148) (lf 133605361361107) (lf 133605361361107)) (node (lf 9298276040563618513108) (lf 7231889370199221420052) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 102259078152208))) (node (node (node (lf 4630814725) (lf 810742494416699427) (lf 4630814725) (lf 4630814725)) (node (lf 8929061901273685835922) (lf 1117005965339246616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995575837) (lf 1135009369000869946) (lf 51132995575837) (lf 51132995575837)) (node (lf 3195139) (lf 8117450188125295378468) (lf 3195139) (lf 3195139))) (node (node (lf 26939175854089) (lf 131954482479180) (lf 26939175854089) (lf 26939175854089)) (node (lf 516151) (lf 131948912148508) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 7453367386077380771848) (lf 15503777959) (lf 15503777959)) (node (lf 3227955) (lf 111055640952880) (lf 3227955) (lf 3227955))) (node (node (lf 51129237020685) (lf 810742494416699408) (lf 51129237020685) (lf 51129237020685)) (node (lf 51132727140427) (lf 954876381975183438) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194345) (lf 882782497342455820) (lf 16175194345) (lf 16175194345)) (node (lf 3506545) (lf 7674737355146901635140) (lf 3506545) (lf 3506545))) (node (node (lf 90068884478223274941366282) (lf 113254932381720) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158293) (lf 9150395804158429397038) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 7748434233061047418900) (lf 16577781943) (lf 16577781943)) (lf 107213926793240))) (node (node (node (lf 4764852231) (lf 810743601377476654) (lf 4764852231) (lf 4764852231)) (node (lf 16443154611) (lf 102265856147484) (lf 16443154611) (lf 16443154611)) (node (lf 876647) (lf 1135039055815114828) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 765703200144965670) (lf 3457297) (lf 3457297))) (node (node (lf 12013707411) (lf 1135024766928781398) (lf 12013707411) (lf 12013707411)) (node (lf 11953940561512599404548) (lf 819749701456150572) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9150666052579048063144) (lf 7674512144379207122956) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260741) (lf 936859778536783920) (lf 3260741) (lf 3260741))) (node (node (lf 1351843) (lf 1116988373152940048) (lf 1351843) (lf 1351843)) (node (lf 12322920481182758551566) (lf 7600842279266732589100) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577880275) (lf 7674755338759085572108) (lf 16577880275) (lf 16577880275)) (node (lf 3391869) (lf 9003056050843736145988) (lf 3391869) (lf 3391869))) (node (node (lf 24741897609229) (lf 131952670539800) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443416725) (lf 9150666020136072118318) (lf 16443416725) (lf 16443416725)) (node (lf 8389615723) (lf 7674737328758622568468) (lf 8389615723) (lf 8389615723)) (lf 138546786885656))) (node (node (node (lf 2885787659) (lf 837768497676632116) (lf 2885787659) (lf 2885787659)) (node (lf 135252212596902) (lf 1116987273641295900) (lf 135252212596902) (lf 135252212596902)) (node (lf 1597603) (lf 8117197971152999383048) (lf 1597603) (lf 1597603)) (node (lf 3522845) (lf 8117450189224807006246) (lf 3522845) (lf 3522845))) (node (node (lf 83418980840616371454885892) (lf 117653515730960) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8486466157489704943750) (lf 963865989043896366) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175112365) (lf 8560027917512914272268) (lf 16175112365) (lf 16175112365)) (node (lf 3244369) (lf 936846584397135922) (lf 3244369) (lf 3244369))) (node (node (lf 8412490009117514285188) (lf 963870381587218448) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 62127843434513) (lf 819749695282135084) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434676557187077582389300) (lf 738671706776043540) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 11275624464)) (node (node (lf 61026049810447) (lf 95662612267032) (lf 61026049810447) (lf 61026049810447)) (node (lf 1794139) (lf 9150422829054728552500) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 7674593222366639472676) (lf 16846250171) (lf 16846250171)) (lf 13086851100))))) (node (node (node (node (node (lf 548869) (lf 131954482479132) (lf 548869) (lf 548869)) (node (lf 11745444006) (lf 1080959575597105176) (lf 11745444006) (lf 11745444006)) (node (lf 12765696388745191374922) (lf 1080962874132234292) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 70926889558077) (lf 8117333094534983532580) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 13624254603) (lf 963877534721294388) (lf 13624254603) (lf 13624254603)) (node (lf 2039989) (lf 981880382318559260) (lf 2039989) (lf 2039989)) (node (lf 7047258149) (lf 7748299118475156291592) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 9002947947960004640806) (lf 3490079) (lf 3490079))) (node (node (lf 116558232961156) (lf 11274518544) (lf 116558232961156) (lf 116558232961156)) (node (lf 1712327) (lf 837768498012176436) (lf 1712327) (lf 1712327)) (node (lf 131957100675244) (lf 7453232280287582666764) (lf 131957100675244) (lf 131957100675244)) (node (lf 3473751) (lf 7674728338052042227762) (lf 3473751) (lf 3473751))) (node (node (lf 10847144907794593103878) (lf 954865381221548048) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396716465226540220432) (lf 837764093791649836) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 136905641320629) (lf 8117306064141126238228) (lf 136905641320629) (lf 136905641320629)) (lf 95668450738192))) (node (node (node (lf 7158066364012550996100) (lf 113262785265742) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816619602099) (lf 1080966172666970136) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133398294605) (lf 7896044233139708969014) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056431) (lf 9002812838871671652388) (lf 2056431) (lf 2056431))) (node (node (lf 94567463469188) (lf 1135014320695902262) (lf 94567463469188) (lf 94567463469188)) (node (lf 33539064504365) (lf 963870381587218460) (lf 33539064504365) (lf 33539064504365)) (node (lf 7986815079) (lf 990866690986606600) (lf 7986815079) (lf 7986815079)) (node (lf 3326251) (lf 9002893906963499352106) (lf 3326251) (lf 3326251))) (node (node (lf 1946378259) (lf 100066832859152) (lf 1946378259) (lf 1946378259)) (node (lf 58829979607051) (lf 954865386858905658) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040911055) (lf 936825693676109836) (lf 16040911055) (lf 16040911055)) (node (lf 3309923) (lf 1098986069003108412) (lf 3309923) (lf 3309923))) (node (node (lf 128104447402149) (lf 1135026961187029008) (lf 128104447402149) (lf 128104447402149)) (node (lf 133605361344659) (lf 9150566939844758159404) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040562678857908) (lf 891794094777827348) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 117660831105040))) (node (node (node (lf 10000375941) (lf 837764099630121004) (lf 10000375941) (lf 10000375941)) (node (lf 29140480991253) (lf 1135023662652096536) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832845012) (lf 1135020364117164108) (lf 14832845012) (lf 14832845012)) (node (lf 3326211) (lf 7674755351953225105444) (lf 3326211) (lf 3326211))) (node (node (lf 44533509398537) (lf 981897981551394894) (lf 44533509398537) (lf 44533509398537)) (node (lf 614467) (lf 1080980466318344220) (lf 614467) (lf 614467)) (node (lf 1621357445551800420) (lf 8560181037701221892104) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359031) (lf 891820483057057840) (lf 3359031) (lf 3359031))) (node (node (lf 10478164998020038606868) (lf 954857684640038928) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 51132727140421) (lf 1135023665605214292) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986913395) (lf 990868890009960460) (lf 7986913395) (lf 7986913395)) (node (lf 3342709) (lf 8117477227315245695044) (lf 3342709) (lf 3342709))) (node (node (lf 102815948431499) (lf 136347495137304) (lf 102815948431499) (lf 102815948431499)) (node (lf 14832804051) (lf 8855256906177794457646) (lf 14832804051) (lf 14832804051)) (node (lf 70926621122665) (lf 909808493555843092) (lf 70926621122665) (lf 70926621122665)) (lf 107214597963800))) (node (node (node (lf 108862792335495) (lf 837765199141748782) (lf 108862792335495) (lf 108862792335495)) (node (lf 16443154581) (lf 119858042454044) (lf 16443154581) (lf 16443154581)) (node (lf 1990885) (lf 9298276037806919712880) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 990883183661023270) (lf 3326229) (lf 3326229))) (node (node (lf 15944596496403) (lf 1135043458626453624) (lf 15944596496403) (lf 15944596496403)) (node (lf 1630279) (lf 963864889532268588) (lf 1630279) (lf 1630279)) (node (lf 1925323) (lf 6125057699778824273932) (lf 1925323) (lf 1925323)) (node (lf 3227975) (lf 945870276460675120) (lf 3227975) (lf 3227975))) (node (node (lf 10773132750418740527108) (lf 927840484519739408) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1071971074416656582) (lf 6715425585324827770924) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9224480056519836713138) (lf 7748569336651822268428) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3383707) (lf 8117504252211544850506) (lf 3383707) (lf 3383707))) (node (node (lf 33538124849165) (lf 94563100622872) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761367) (lf 7600878312461798129716) (lf 1761367) (lf 1761367)) (node (lf 8255266907) (lf 9002920916466635718676) (lf 8255266907) (lf 8255266907)) (lf 94568939094044)))) (node (node (node (node (lf 1138821) (lf 138551552344092) (lf 1138821) (lf 1138821)) (node (lf 26941189365777) (lf 837768490630152216) (lf 26941189365777) (lf 26941189365777)) (node (lf 138003542139083) (lf 9150512901047276126260) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227422780) (lf 891802890870849572) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 42333143932939) (lf 1116991674574110772) (lf 42333143932939) (lf 42333143932939)) (node (lf 33539064487979) (lf 837768490630152220) (lf 33539064487979) (lf 33539064487979)) (node (lf 1908965) (lf 738665109706276872) (lf 1908965) (lf 1908965)) (node (lf 3227941) (lf 882798990016774186) (lf 3227941) (lf 3227941))) (node (node (lf 116560313360516) (lf 100059182235664) (lf 116560313360516) (lf 116560313360516)) (node (lf 1712325) (lf 963869287578779700) (lf 1712325) (lf 1712325)) (node (lf 1957999) (lf 765688905688498188) (lf 1957999) (lf 1957999)) (node (lf 3391835) (lf 8117477217419641045042) (lf 3391835) (lf 3391835))) (node (node (lf 127005338443943) (lf 131948912148496) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033618231379) (lf 963864884029259820) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 6567788569145960087572) (lf 139104933028069) (lf 139104933028069)) (lf 107214463729680))) (node (node (node (lf 2483101701) (lf 131952670539811) (lf 2483101701) (lf 2483101701)) (node (lf 102816619585683) (lf 116553870311448) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820749) (lf 8855392018564662329398) (lf 6241820749) (lf 6241820749)) (node (lf 8658067569) (lf 936838887815741476) (lf 8658067569) (lf 8658067569))) (node (node (lf 5301739535) (lf 981891933633462330) (lf 5301739535) (lf 5301739535)) (node (lf 68723570860077) (lf 1135007169977434140) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040927463) (lf 9002812823478508863496) (lf 16040927463) (lf 16040927463)) (node (lf 3178801) (lf 882803388063301680) (lf 3178801) (lf 3178801))) (node (node (lf 3959644171) (lf 116559507521552) (lf 3959644171) (lf 3959644171)) (node (lf 129206509461643) (lf 113260972589132) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974385) (lf 1098955282677366796) (lf 1974385) (lf 1974385)) (node (lf 3309929) (lf 1098989367538040892) (lf 3309929) (lf 3309929))) (node (node (lf 11342749833) (lf 11274518552) (lf 11342749833) (lf 11342749833)) (node (lf 8929206034056095482002) (lf 6715425586424339398702) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 990873288056373268) (lf 7986667575) (lf 7986667575)) (lf 138549404860432))) (node (node (node (lf 13221666949) (lf 927848737165393964) (lf 13221666949) (lf 13221666949)) (node (lf 64325524299813) (lf 1135026961187029016) (lf 64325524299813) (lf 64325524299813)) (node (lf 193522637176912) (lf 1135023662652096588) (lf 193522637176912) (lf 193522637176912)) (node (lf 3211529) (lf 8560226089090658467876) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 963886881576763476) (lf 1204243) (lf 1204243)) (node (lf 1663171) (lf 1080983764853276700) (lf 1663171) (lf 1663171)) (node (lf 16175145191) (lf 9002956938666584981512) (lf 16175145191) (lf 16175145191)) (node (lf 3359035) (lf 990899676335603760) (lf 3359035) (lf 3359035))) (node (node (lf 221199) (lf 1116987273641295888) (lf 221199) (lf 221199)) (node (lf 12249052440094493458500) (lf 1080983768611553370) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7986896979) (lf 7674728317161321299980) (lf 7986896979) (lf 7986896979)) (node (lf 3424633) (lf 8117504248913009967172) (lf 3424633) (lf 3424633))) (node (node (lf 8633913990596238000266) (lf 98967321215000) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510330785989) (lf 927837185985052718) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130793) (lf 1098959680723976212) (lf 16712130793) (lf 16712130793)) (lf 113262784528408))) (node (node (node (lf 1188959098322862084) (lf 954870335063883822) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11437512784544503578662) (lf 810742494416699420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1990887) (lf 5460866824533992112136) (lf 1990887) (lf 1990887)) (node (lf 3490073) (lf 8117369124431514189862) (lf 3490073) (lf 3490073))) (node (node (lf 46731190542357) (lf 95660598820880) (lf 46731190542357) (lf 46731190542357)) (node (lf 12027736550504384708614) (lf 1135001675372658732) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 738667308729532428) (lf 16846250187) (lf 16846250187)) (node (lf 3162443) (lf 990907372917112880) (lf 3162443) (lf 3162443))) (node (node (lf 88255274414894044026257412) (lf 1080962874132037648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130855776895174) (lf 7822230229749414133804) (lf 130855776895174) (lf 130855776895174)) (node (lf 64329148440629) (lf 8117513225325939146764) (lf 64329148440629) (lf 64329148440629)) (node (lf 13086515228) (lf 9003002010946742485066) (lf 13086515228) (lf 13086515228))) (node (node (lf 11611234445) (lf 981879282806915096) (lf 11611234445) (lf 11611234445)) (node (lf 16577650899) (lf 9150404814656219037748) (lf 16577650899) (lf 16577650899)) (node (lf 16980599027) (lf 8117513229723985657876) (lf 16980599027) (lf 16980599027)) (lf 98966985670684)))) (node (node (node (node (lf 1138823) (lf 107213927809068) (lf 1138823) (lf 1138823)) (node (lf 1369155862660497452) (lf 963869282075574296) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 137453719216338) (lf 8043744285419708792884) (lf 137453719216338) (lf 137453719216338)) (node (lf 16980549853) (lf 1044925280483147812) (lf 16980549853) (lf 16980549853))) (node (node (lf 42333143932933) (lf 878304194132918326) (lf 42333143932933) (lf 42333143932933)) (node (lf 94905178124558541550665754) (lf 963869282075574300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2007269) (lf 747672308155727880) (lf 2007269) (lf 2007269)) (node (lf 3162407) (lf 891806189405831210) (lf 3162407) (lf 3162407))) (node (node (lf 5838675991) (lf 116553869918224) (lf 5838675991) (lf 5838675991)) (node (lf 1908945) (lf 1135006073419169844) (lf 1908945) (lf 1908945)) (node (lf 7449960495) (lf 8117333081340843999244) (lf 7449960495) (lf 7449960495)) (node (lf 3440993) (lf 9002956961756329164850) (lf 3440993) (lf 3440993))) (node (node (lf 127005338427527) (lf 1117005965339246608) (lf 127005338427527) (lf 127005338427527)) (node (lf 102158438020455122562727954) (lf 1135001672419475500) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664461525) (lf 7748380189865518874644) (lf 139104664461525) (lf 139104664461525)) (lf 107214597963792))) (node (node (node (lf 4630618117) (lf 138549740724348) (lf 4630618117) (lf 4630618117)) (node (lf 8929061901273753084066) (lf 138546787221528) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6241755165) (lf 9150666024534118629430) (lf 6241755165) (lf 6241755165)) (node (lf 1056881) (lf 7453367401470543560740) (lf 1056881) (lf 1056881))) (node (node (lf 9346855575561) (lf 116561319460940) (lf 9346855575561) (lf 9346855575561)) (node (lf 68723570810909) (lf 116553870311452) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 1044909887320457224) (lf 16040911015) (lf 16040911015)) (node (lf 3326257) (lf 1098976173398310960) (lf 3326257) (lf 3326257))) (node (node (lf 15944730714125) (lf 136350717116432) (lf 15944730714125) (lf 15944730714125)) (node (lf 1053962173196812426) (lf 131952670539852) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323209296) (lf 8117369110137863028748) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3441009) (lf 990907372917112892) (lf 3441009) (lf 3441009))) (node (node (lf 1044928033423917192) (lf 100059182235672) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51132995624981) (lf 7896017207143898185774) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 7231925398996240449556) (lf 16577880279) (lf 16577880279)) (lf 94560953065496))) (node (node (node (lf 1006706695) (lf 1116999921515298860) (lf 1006706695) (lf 1006706695)) (node (lf 11363716799950764670996) (lf 95668786282524) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 23623368784) (lf 1117012562409111628) (lf 23623368784) (lf 23623368784)) (node (lf 3326221) (lf 8560280132286187012132) (lf 3326221) (lf 3326221))) (node (node (lf 5570207763) (lf 1135023667417153620) (lf 5570207763) (lf 5570207763)) (node (lf 46734412128261) (lf 1135043453861691420) (lf 46734412128261) (lf 46734412128261)) (node (lf 16712081641) (lf 666609713886167052) (lf 16712081641) (lf 16712081641)) (node (lf 3547567) (lf 990900775847247920) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 95662612267024) (lf 319523) (lf 319523)) (node (lf 44535523139655) (lf 6641611587432091074604) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 9002893890470824935436) (lf 16846332147) (lf 16846332147)) (node (lf 3219847) (lf 9002956971651933814852) (lf 3219847) (lf 3219847))) (node (node (lf 33538393350187) (lf 113260972589080) (lf 33538393350187) (lf 33538393350187)) (node (lf 14832803989) (lf 7822347324439237607470) (lf 14832803989) (lf 14832803989)) (node (lf 2040053) (lf 8117450179329202356244) (lf 2040053) (lf 2040053)) (lf 119859854393368))) (node (node (node (lf 11342520453) (lf 1116999921649516590) (lf 11342520453) (lf 11342520453)) (node (lf 16577388723) (lf 954857684640038940) (lf 16577388723) (lf 16577388723)) (node (lf 1925315) (lf 7231754255613330292744) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 7453367402570055188518) (lf 3440925) (lf 3440925))) (node (node (lf 83417800140907063963435012) (lf 5100470288) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15503909063) (lf 95668786528302) (lf 15503909063) (lf 15503909063)) (node (lf 16175161517) (lf 7674584201973245181964) (lf 16175161517) (lf 16175161517)) (node (lf 3408207) (lf 1099005860212703280) (lf 3408207) (lf 3408207))) (node (node (lf 125906229469349) (lf 100060658843664) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535523155985) (lf 9150395803058917769260) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528306044981) (lf 9003056020057410568204) (lf 66528306044981) (lf 66528306044981)) (node (lf 10938974224) (lf 9003002014245277368400) (lf 10938974224) (lf 10938974224))) (node (node (lf 26941189349415) (lf 810743593928343576) (lf 26941189349415) (lf 26941189349415)) (node (lf 2040023) (lf 7896044232040197341236) (lf 2040023) (lf 2040023)) (node (lf 16846315739) (lf 9003056024455457079316) (lf 16846315739) (lf 16846315739)) (lf 102265520603164)))) (node (node (node (node (lf 1335435) (lf 107214464679988) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 954863182198259736) (lf 1466419) (lf 1466419)) (node (lf 6241869909) (lf 9298140896832749518900) (lf 6241869909) (lf 6241869909)) (node (lf 1007727) (lf 7305712384087305895972) (lf 1007727) (lf 1007727))) (node (node (lf 94567463469188) (lf 963877534855512118) (lf 94567463469188) (lf 94567463469188)) (node (lf 137451504287914) (lf 1135006070465789980) (lf 137451504287914) (lf 137451504287914)) (node (lf 16443547813) (lf 8117333079141820743688) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 1044928579018129450) (lf 3309863) (lf 3309863))) (node (node (lf 1261021641035644936) (lf 138546786828304) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1663051) (lf 1080963977402253366) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 76969840869388) (lf 16175194319) (lf 16175194319)) (node (lf 3539297) (lf 909834881834975292) (lf 3539297) (lf 3539297))) (node (node (lf 8486322021408760414342) (lf 1135023662652096528) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410819158163) (lf 9298086849239174463532) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040563618513076) (lf 9002776801278559600660) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 107214866432016))) (node (node (node (lf 9463472261) (lf 810742501865848876) (lf 9463472261) (lf 9463472261)) (node (lf 1482805) (lf 1135020364117164056) (lf 1482805) (lf 1482805)) (node (lf 68725718556701) (lf 9298276008120105762874) (lf 68725718556701) (lf 68725718556701)) (node (lf 3219847) (lf 8560172045895129923620) (lf 3219847) (lf 3219847))) (node (node (lf 44533509398543) (lf 136352529055820) (lf 44533509398543) (lf 44533509398543)) (node (lf 516143) (lf 136347495530524) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 7674728314962298044424) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277107) (lf 114354578489392) (lf 3277107) (lf 3277107))) (node (node (lf 51131384569877) (lf 819749693805658128) (lf 51131384569877) (lf 51131384569877)) (node (lf 44535388921869) (lf 1080977171541786702) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194321) (lf 891789696731414540) (lf 16175194321) (lf 16175194321)) (node (lf 3539313) (lf 7748524331441874059332) (lf 3539313) (lf 3539313))) (node (node (lf 90068884532266470469812234) (lf 116553869918232) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045637) (lf 9297969756748374245422) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 8117369114535909539860) (lf 16577650871) (lf 16577650871)) (lf 95660598911000))) (node (node (node (lf 4765048839) (lf 810743594935025710) (lf 4765048839) (lf 4765048839)) (node (lf 99517816152213) (lf 11274911772) (lf 99517816152213) (lf 99517816152213)) (node (lf 942187) (lf 1135043453861691468) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 91263492030502) (lf 3522833) (lf 3522833))) (node (node (lf 14161191059) (lf 1080983770423492698) (lf 14161191059) (lf 14161191059)) (node (lf 11953940565910645915652) (lf 837764099965665324) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255266891) (lf 7748299120674179547148) (lf 8255266891) (lf 8255266891)) (node (lf 3293509) (lf 945866977925742640) (lf 3293509) (lf 3293509))) (node (node (lf 1368227) (lf 1135002771930857488) (lf 1368227) (lf 1368227)) (node (lf 12322920481182758518798) (lf 7822203208151649861676) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577880243) (lf 7748542315054057996300) (lf 16577880243) (lf 16577880243)) (node (lf 3416479) (lf 7674755370644922777670) (lf 3416479) (lf 3416479))) (node (node (lf 33538124898317) (lf 138549740404760) (lf 33538124898317) (lf 33538124898317)) (node (lf 134705007206597) (lf 9298239972726016966702) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615707) (lf 8117459186528457113620) (lf 8389615707) (lf 8389615707)) (lf 138546787147800))) (node (node (node (lf 5033271307) (lf 878304193998700596) (lf 5033271307) (lf 5033271307)) (node (lf 1499317) (lf 810743593928343580) (lf 1499317) (lf 1499317)) (node (lf 8929278100447367282850) (lf 6051198663690790535176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 9002893904764476096550) (lf 3359007) (lf 3359007))) (node (node (lf 83418980840616371656237060) (lf 119852807421968) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 14027382981) (lf 1080959579355742254) (lf 14027382981) (lf 14027382981)) (node (lf 16980517037) (lf 9002749775282748817420) (lf 16980517037) (lf 16980517037)) (node (lf 3162451) (lf 990889780730888242) (lf 3162451) (lf 3162451))) (node (node (lf 8412526037914533249156) (lf 1080963973643681808) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7583965261) (lf 7822239236948668891180) (lf 7583965261) (lf 7583965261)) (node (lf 112434528969722038816768052) (lf 7231862348601457147924) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 11274838032)) (node (node (lf 61026049777679) (lf 927837185984806936) (lf 61026049777679) (lf 61026049777679)) (node (lf 51133398278219) (lf 927840484519936052) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 8117315080136474017828) (lf 16846119099) (lf 16846119099)) (lf 113262784528412))))))
set_option maxRecDepth 524288 in
private def p28585 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bfe3aa86fe8c471da431147278eda188a392c76b0c451c8e3b286228bdb1d642f644618e4a1182390c72308c11a2639084608d0f1ca423046858e4e11820a9c68702a51a0e34281528cff1a240a946718d06054a323c67f02a504d633881348017191c00546458c8a002a320c641001518f631e800a8c7318e4005467588aa1c543af86750256051c3ae85e10c1a1c4c3b386cf04960a5a1f0c04f07c20b9214ac2bb05290a5e15d829685330aec14c432b858e0caa1cbc2c9072d40ae1659050834f069c82441a5834a40aa80fc15f203d3dfe1658f7ea0530b2c8144fdd897a3f720c0c15d030106fe27081be9fcb15947f24fcf859e3f3a7d8c2c31f613f2615d8fc8821f05740874fd7859e3f5a7dec2c51f7905fe0ae817e82f705740bd41cd82c207320e5c161039541361678f7e85cb0b2c1724339859e0ce2199c2cf06650cc616783309f0b058c7c243a985a20ea20cfc15f033d066e0af819a8343057c0d041cf82c2073a11ac163046908e60b18238875f0b441d7419982be066211ec163047908de0b182368477058c11d41d182c2074217ec2cd05f90cd61678334866f0b3c19b43ad85a20eb2817c2cd209940b624d902ea01f0584807447d88fa40b27fec15d1ff93f160b18fc487c7013c1f150658082408408250638a42150a830c12120bf1c5c335c7510cd541760cc819f096e082a340c68102a5416e01d82dea0b31b2c384c71d0e111b263a886c8a0af06640cd800d08c605fa2bfc57f206f0b7c36f87449cff035481b4d939b2639fa82ac3d70211414e3328744a0a31264172504f89ea13ec23f504d80ca12f417e504b82c617d42f7823c85bf0b0c16f498b86fe262a73dcdaf1d8204ec6954d9787620fea1d5c2d10755364e6c98d97078a39ea6c9c3bd0772364a824c15d09663f84006819ea08f0ef47aa50438c6a410c38687670e26114a822c635086640e438f81470cfb1b5c33e5043826617ac1c78408a08317d414f503f8a3a146c23f503d8e2e1d3e3a8874ea07310cc2294c6fa07240f409f814118dd40f6644813b18f940ee25984dca073320c63a813d19693fd6030804100f13de62508ff49eb737d47ad83bb1ef140de161803b01f63fdc16f43ab8aca0eaa81acab315a2247456a85eb02663fbc744c7130ece1c342054e7f9b363a241dd8e7ea0673b4c6d983bb1de10eae07083aaa06328d40498902a05f01240f880a89ceb3664685813b1ce940b6238801b033d40ae021806100f11a9e36a86a6a05301441725027802a006c03c5025a03a407a811c041020e408600c8078a03f01840cf501d897612dc315422382b6088a80dc2d101be0eaa80cc5f50541405e16883aaa02b1cbc328c7110ca1404e0af84b3033540462fa82a2a01f13cc04481cea01b18b42ba860ca017121426450098412401e294852508fd0b6e16182daa00b121416f500386960d2419f8f46a00301340824fff8aae156c14f41bf82b2020c0df46df8e221b7a7fec4a100a205fa332c7110cc9060602481809ff70f542d04ff985860d3409e8fb11f823fde37086678daa199a7fac05101513e2e25e8f8a9fe7123c259817c9fe30e1431b864b8a26192a7f7c637070a1152351c6a30d153fb60be862a9fd7173c31541bd810606f235cc7550d713fa60ae8263009a05fa7f3cf4f09123dda7f2c0e1075d09c615e82709fc7193c36d4fe1892a02a27efc03105b93f7613a8f8a93170e141bc898a8d571d9c3554fdb88aa05147ecc7150be31d7c33a417d8be217bc23f40a982ba05f2052c0a5001e02a20cec15f03393f5e04383349f17057c7c54fd58922175426e4fd3829e032a7e8c12d08153f3e04383369f9b17dc1ce84169f97123c27385068e371c7438d4fc98bd604cc14b4fc78bfe18aa7e2c56501c208e27e1c55508fe16cc2d14fc184960f1406a80fc9f7f121c0b64fbd895a017c1774fbb80de3ee6346864f8eae193a7dbc1550d161b64395816d05be15e42644fb58bea18aa7d9c1210e061d9c33446438c861d0c2c04fb1891200ec1e282e09f5f14f43154fad877a035c07e4fab8916094c0b74fa982a6114c33f87670e253e9e07e8fa58d22198e39986629f4719bc38e87529f430f740844f9f8a4208327cec2bd022a16b413985cb0d8e1d9c3a54f9b8be6105a087c49502f50426087801102113e66042809e9f2f0b3c279808906691bc62fe829e8d2f1bc434b4f958a560daa350c52b06dd192632486a08ddf1a7c375c7110dd51b8e1878cf08c771d5437740058c761b8a000c005000212ac0c346f18eaa1caa1f1c2cb07c51a8e3aa86a28dcb1b9437847018c861c02003c00700021cb625482ec8c7f18fc39646bf8c861afa372c63f0dc91a663ab869887c712741f182e49f2718cc2e44f8f9f1e33c42498cfc8d7b1d5434b46a58d7a1d243524f9182ba06027c7c4950942355232ec7190a1b1cec32e45098a1a11942844f8d891e150a7c5c065033d1d6e36787670eb53e26289837f1f0f18dc22a864b8e32192c39c85389f0b096c06e82388b4f070c10545a18b4e119c2d0416b82aa05aa7c1c15f08de08c40d04d319a6233bc1248d4a9f03382c1248eac9e730b4416782cb1e4e3cbc79c8f3b06820ffc45d4f7f80960b92086c04702193df67be8f7f005600bc6694f7f9efa31fc01a8c6e9efb00b4019803918e1) (ReplayFast.packedGroup 6 0x2e406086710cd6047233bc6770ce619ac32380bd0239437e24b859ea1bb01640c450db8a56083286cc30706dd435e2ef860e8a73084c29c46d18da2051a86ac439086a2afa85ac35d20ff1be438c5073842a2bb282fc453184b40ec3064c21815e02b45ec41938c6241fa0c6c20d031a064c1454c1d85a20b3c20a4c0f8b5e09c2604cf95201e41725fec01902092fbe2bd80f51be92ef633e81488da319ec3684763825617843b181488e4319ac3384675887219d232bc63f0e41027604e86570dc103ae075907296ef18fc36d4b15809640aa54ed03b08a525c617a83688ed303bc82f90388c9725c43b4864a845f071c1174a1b815e032a32cd0a105bd192e4b88659153a192c6108a1b16ee2fbc1078b15177a14847cf81ab0a852fbe54e897116ee024432c8c089437308450d90b50e2e1c4c3648bef177a070427f8bfd209230925f7c6f5057e02b458a828117de0454323812d025630745fe85ff0542087c7e28271083616a4310831f0c560d7428f8c0ea173147c2a150b5a16e42e2843c589207d3f4e026817e8c972a744b886590c962ddc048821518130294693464b953a192c5de8b1503822ff460484371fde1c4c84380af1fa6303a0e0c1c12169421e15d812b0c8e286c08a828117dd192e31b86590426421c1098ebf0c6e349c32581411fdd434e381871308ad08be11780268c831afc320429982560ac414c46838a1a1a0a37bc70f0ded1cd639a8538a1a3115c82fd05f0249433e6958d2106823492866c5b70c55432e19090c98a320d72863c5f9054243162af862aa18701347c850c1899242fe31f868ca17b42f41a683451d9142f676783431dc142ee2fe82a2a10f023432fc0ad0a26197a824d0b711230ac4847488f8a1a1c642284659962a41246048a9d086e25c4448888f14360a045f781150cb2421c5de85211f3e060c0c790bb184a13ec0be862b0b5209cc365871b08a142ee08a8437012618c485b87170e2a1b243798733071209cc1a88c0f0b521874190862b0c1e30742ff82b117f9421e50d8281041e2ddc84390b989fe3092843c0ad17de045415e90b70e261bd43238389025a04ac6078c1d17fa14641ae85ff063e42c232dcfc50835196650d828117de04546048a9d086e25c40498659015e0e246074659857a032c32d86590a1a1b243238719025642dc22a8bfd184a186c80c821f04e141266048a9d12e230841c58fd39fa6309421b8fef0e2e1b24448888f14360a045f78115209208541098b77177a14ac1068183031e09cc2d4862b0a0205f2824c115086e3fbc38c87390a1a1c5c36486370126032c0568bbd0a5608340c182730c4214e27e9c4371fde1c6439c850d0e2a17c431b80931fa608541098b77177a14ac8438bfd056241227e9cfd3019614e415c82b1015a143c5bb8bfd210e2ef285bc4390c6211527f8c2131fe142d684386270545412621c85e1209142ce09582998bc20a62858c41b1f8a0a82857c4e9039542b60f18d14a157115c82f8122a09318dc8248feea15301a4853c183036d42960a490a38be21c5422850a18d2a1b8284fc65d08ad42762f583210815426e05a835ea13317fc20d509789b2150a839c127028d053e1c2821501223fbc8398719029e1434065509589fa11fa849c41b08320e6422650918b5e04641f5508f8bc210e43189048a11b33dc68a81d51a4d422e02380a0a11302bc06450878382082a842c6770cd604823b1c60f0cfb19f43b150838266102a840c061033941fe82484549fa73f4c0a4507d8966067283dc49b02f541e6288835ca0d341a429c50778bfe106283ac04302fd41ce7f790719fb20522837c12b029141b676783491a5541ae0a48fd908a941a622b873d8e361cf2833c52104154176295820a8403146410046798a1a19e2204c5df081141461a18e38a093183c81dc7330e29409636f86848d4f1a9c34350058e461c4a7fcc6470e253fce17e831c8e7f123c26e465f819614e432f873e9fbf027c7e0c01700f115fe244857e88c31ca42304fbf891e40ea7dbc5df1fa13eae70684891c313e26318876d8872114a3b5c3b91b491da61c08c088ecf148410447658da61c7a3afc0e10aca08ea3aec4891f6d1d662108f888eaf057c82e475582be40923a8c63508a51d2601890048e87057c7f9473b85863f7a396c03b1ff106f627081bc8e3b0b14396471180723eaa36bc1551f7d1b5601d8fc082cf05540b342eb858a0baa177c2c505dd09ce15e82728313055c0c4418782ae061a100c2bf04010ca6163832884df0af41374203857e080a0b6c15502d905a60aa816882df05540b7422582b6089216ec2c305b90b6616182d885c30b0c170439585920e52176c2c505d90e4e16483928cff1b5c33f46d38dae1b4a366c6d70d99197e36b865e82a71c740a9467b8e3a19ea337c71d0cdd04d636a813480171b5400546b78daa1ada34ac6d50d29195e36a86568ca71b5432946c18daa1b02322c7110c89195638886548e731cec39c46f98e761be2362c7510d891c163a887048e671d7c3ae470f8ebe1c3a379c75f0de51b0e3af86c28e471d9c39146478ece191a386c7670e191c0e3b387028deb1d9c37a46cf8ece1b3a363c7670d8d1ca639987428bdb1d242f646fd8e921bf2359c7490d651bee3ab86fa8d631d5c35846898eaa1a2231cc7550c71)) (q (ReplayFast.packedGroup 6 0x3c3412382531e293c366f682491b7536e66dc8249048e37826dccdb904a63c32910d2211e3a094c6e052218492091c6fb521fa18a08ea90ec15f059a12f40be47d5884a114a3e9c7d30faa11fa90dcdeb1c9a094c7bb52198a4611fa84fc213015a0e1484f8feea42f02bc1be851106bd02ce01e80b2810b02140e75215825a0522909c63521e10c8e00286890646469a111c54d0445434e31a90d3220d463e06b918e9f4f156c2cf471180723e9c0b6445f8c6a43e2195c3ff08be0caa351c1550e221a8c0de5193893e09948c952118dd61a4a906c2512419483e13a8f84a41b04fc30491d6a417068c7fe5135a26a05b2904cb73084a29ba903c6bd0c99481623a84670a15480e32986eca3670ecc1a091b2a40309d411b5187890e461a8ffc3d7088d47f639591fb800a3ef2152c239054947e606d85530d81402e5bb900aa3ef007408251f581ba04128f9c035090e078c0b55029894240a28f8c35723b147be5bb82dea3db0104810810aa3d712ac02c8186a3d316b439151e789d2073a8f2c2c907721d228f1c425157d03361bd80af0199478606e823aa3bf0e2c18e51dd809e40aa8edc4e90a0941d60d79074a32f12348cb51d980be12b417651d78a96293c7d651d58c6a114c8e9d03d0b95474608b8631239f4184229517780b218e2321c6430db9414e23191769fcb2a442128c0481670b848509196816302c405986389f731d3c2e54a4fa0a616024e1c9c3084a10e4527473d9fca0f9229dc73d0a7501ce01580c103c63ee40394fd389363f4a8e6c0dd20013f961688fe4a397126c83a51c984a605b28cac4c7232a01ba8e3c49b218547162738330a38718c430850cf8bfe0a8a85ed0bd219d470666b8da9068636928dfd03d08a546f61c4836ca37710c42b9875121eb40f42e449c3a1ea270a8dccb77098d323602f8186865701fc1a2832a98ff3234124824b18fd323664082531919117e22f839682df079c0b7470181fa0e5c37f866087271c041c951b784a204ec7d651b58be6104a8d9c3ff189146c62748506a35f121c0b5416f849a04ec7d3816ea35b139c19a51ab89e60cda8d4d0bf02d5026e035809aa34f12a402d82eca34b09d40cf51a3895643728d0c4a909911a6634c863ca33f09d411c519d8b7e0fca8cbc03d02dd31de01a802f18ed197e06d8241044a465c0b7426184c2197a10cc18704321acc34d519b844a1b541588580a333007405151978d721a2a8cac213030d464e2eb85a2a323175c2d046c1844a1b043435037a06e16028c7c3ff072d192632486e0a31b005c051518b80220074050511780b2445a195c3ff0655462625491878a6a131a8c2c4a9098d1b963728328a307156480b518181ae3eb42c0842d072d45768ae816ca2ff00f432c816aa2fb00c416f8fe300dd458601e9160a2f707cc27481d08dd3190c3745179878e10628b2c02b22c945de236850aa2eb19448b351738d9219c28b8c46d0a051be637c8706a2df125c2ce84750a0545b67d18120a2d7139c7eb5169892e185c2ce4e7f878a39fa89dc03d227605b28b3c05b00e14596060806ea2c711d42cf513b8d1a18fc89d51618cb205b28afc237046a11bc00c81a0a2bb1a4c36f82dca2b713cc04481d0a2b342fc263515783463fa2380c7010dd1430624390c10dad3ee67dc816aa2ab02d40a951538c8a1a4a8a8c4bd00ca06827e7c4e71f9d453e00b80a08927124c1f0514d878a0b7a1efc49d07bd452e365866f02410f7e1ef8f7ea29303842b2823ca28f139c2815145893607c40c051438ab2450624885a2a27f185c2d05133893244ca89ec4a900b60bba07dc03901f63e940b6513b8952402a89cc3ed203544de06f810aa26b1ca43485133808a0b9282cc5af023209cc82c83eaa263010c24f817ea25f01840cc45398a2614e2896c2bb0bc21c8a895c03d05b244a6850816aa24f05840af8208874b0e941f950c58ac64312892c5ad044209ba891c5e10c1d169e2d380268eb3084c3ac51218126052288fc5890b2e401a88ec20b041a07140c7847ea19302d4864511b8b56045c1f551198846177c31890b7056e309285ac0af216a115a88bc0711f7205b288ac5ab022e18d409086690cd619bc38187170ea60fac22b85cb05ce0dc4260831ca22717fc20b505f8c62417a888c08f02520522887c12b0bc20a5a886c5bd04f9442e210832106e63d9a50dc37b143509ce2d7811904e542ce15c81bb2165442621c8148a20f045c2d583e8a20b087c2b4826aa20710e45a35101891a0b7a81dd03b0c211d8e21c8762a1ff0ac43b146218e2e1c643a787390b96188429b50fd88ae43ee87b86cd8d9a1c7a87cc12d084a41c68388452a1ef04542d68272a1eb108c4e450f38562064a878c5ab0b9143be08a8f8ca1db045c7c64ad3886a10dc2108ad2a1d743ac21a8439137543ae51b843713912b2e21a8437085e2b2a7c6c6352155265e1c08373132d17f62fc85fd1f1a11fa631c9ad06f6318a630d0eb13520dec63050eb870a0de44cb50e98a560db2873ce0b1a3e07747464c0f8232303a872c08521c713a40e650838bd6420a870d0e113520dfc4c850e187020e1462d465f8ab6168a317c62f0126197a39ac7230e69427e32e80ca9ff304642d781530d9609c2341c6830195033684f80cc8cef045c7fc8456823b04ac15d86770286) (ReplayFast.packedGroup 6 0x48841bd83811885488631a92911556477e1598b7a97372e045cd929117520a2457549798a5607d45a7849b091e477c14489790c9618cc910821512ce0de49475221a4462d9c91090a9a15243ba927c069036d25e6295897896f7115c38a85f101da35dc868814d0182050a4bcd1df05122d3c5bd8215131618dc2878979123a41cc4c049798c6e4a44487897908ae4b0407682b30e261c546bb90d10dea17c40a8814d022e0d7c0a1802b19292dee31b91df16f60e149714b7b85122d3c5bd8b8314fa41ce08a907296f7126c2479291127e29c422b80ed0e2e1c54868866b0be201a40608121036e0534927814305522dea8efd2b1169e477c95383f701da391431b837908ae1c5c335812125d70454974c11716392d3e5a792e785024a0a954d29516e92f765ee8ba8a4ef49dc4a650f9a4d6084410a8952969f0a0c295828123be4ac4313850f15d624d45a88b3f14d20acc048863506f603b487c8457216a2d3c38a831f083217c420e814aa3bf1264247850f254e34e431992a91c8a03b41bc845721a21c5c38980690cd61bd4090815106be0b9c8ef4b9b97362532971c37912893916496821515c534e67228d389fb33f642295221a1fa2d9a901d29116fd36e69108db925c6396a786cf0d1ca2360c1258e20992b016c89e920300dd31fe63f8c94978f4a545e392929117222c4b752e59236083c544406380c60da2971c24b04a63892937d26f042208544ae527fa4fe084410a8954a5c34a1464652df822a18cc87781230a6a4b76337875324bd4b6e28680c8a5b30d046a752d786f24b02113c22720314b560a68fda8c9f0454917463d80de193c31e52d3843e48ba837c2ad20dd4b4620e8618a59f10dc62d52cd8c6a43f2965c63708ad4b2608a81209b7348846c44d819b72360239bc6330e6d11862308580a58f110c30c52c589524302170c03d05c14b0e02d901523094b0631b925d08ad4afe178852c8e431c8409052bd86f243ba7d1c02f248a016c7dd46b38c6a048c7d185c88d1f05ac34786b3042d343607692ac993734340608c9aa57708844a05129807a44a232ec65d019132362568c8ca573087c1505129a252490a63fc16518fe322c1238caea56f19ec3b08610a56b00e40b552b381da4342362c14d028d095615b8675216e2b7c38b82a10d8a087c12a52b1a5522c4a322c1290c894abe364922ea55b10e485b92ab9fb2052a954cadb042a2492953c907042a2952941caff25062baa952c6310ce94a8e8178206a53f30341bd896e97bb2f7410789a89c8b24dc10a8b5088bf192c4b6845f1219387e94f8b3e9b0339146c0824b1c3d028e04380a295ff2bfc10a821112454a861c790d2a53f0dcc59b529d80ca067234bc4ab23d61a5c2634c9598fe325294dc99525330dcc4c7527b822e0454618488d8aea43d422b488b8a1e2234325888b181a0a0431a80af14322fb485a845725320af408a85ad0e2e1c4c36486470e4643dc91780d909be49ea94cc64b181a18d41bd835f20fe115a57fc935041e2bfa94bc901041e281a94ac96f041e2eea949d29112fd2f1e1078bdd178e2eec50392918b5a045431a84570e2e4a3633586c90e9e4a32947c96111e2192c08a85ad21de18dc22b87170cd61b243a7812121ee172c903c02d240d4a369178121049617226eccdd91be637da945c62d0aea1722944c63508ad4a1e08a90aaa50b1a7c3758fbca50724841098ad8a50323b410989e0a4ff2d64109893ea4fb031c8be527b8aa212b414986c0a4f30e34869507381da35de83084569a7341cc4a74ce39aee338c1258d38a4ef0e045c952758b5a1722939c4ab098d3ece7d983eaa02b405403750058bd64012938c0ed222949be4a7926d84262d8a935cb57042624f2934d0d316e1499e56d857b24cb0fe457252638182496a930c0f114ed3ee67dc8456a4bf16b42e54fb98e2e16b47dc4fe380623f8a5cdc37b17353f8e0378fe30e7540f681e84568e6f14dc2e5874f0e6d497638c87390a6d493e23384630c4e493c13a82390032068410282a2a4b700c4903c05923d6481c0375259807e028a000c4ab098e1cac39786bd0dbe000416e52578a9a03541125255a3720b72929c13b14a9494612c82a084470354111519580b21b6437086db0d7a194c31f9194a49f189c150524d81aa153436051f988ce118c13a91a5003208f23aec2c30eb90b2616491f8a3af0ef48eb465f8aa6197a2d3d1270b4d4476803911c8bfb189c2fe520d876e48320b7c03502dd46ee31691baa16b0dec85a513b890a44ea317c3830c5d2fbe21f8bee8ceb0aac33a524ba47e1df2913c4af244d02ce24680b2a42b109490a518f876e463a924c48520b546de01991b6a2ab0afc8aa50cb816a432a84ec1332139415e0ae9056a48f18d47ce5243891a490a922c02f235d46f628f91bc98ef00f463b43a58b6e0e92887c2b1221d44e61e691388e930b0c3a441bd82b206f20d9c043036543960f790e4a48700f416e524183c2075474d523f841e204a91ec4850e7548ee1bd8b2e85df12a41775239881a0cda04dc2c700fe026c31c52378082042a91ac03d02d948ce25784b10c5548c62ad825d0b4548be2d68270a45b1154915d07f06bd06ce0d98fe0a45318a43138567207d489e271848f08fd37ce1df83c51be548962558186a44724f41bd8b6c9e1b))) (q (q (ReplayFast.packedGroup 6 0x147c41e87b7179e0a141b98966907b265c4c847b78a3e117c41e884105662e2c31685750f6e0dcc47c4b8b86e62662420c373122920f64898993056615d4418445f928a0dcc4a1439984aa0a2441e8399050a192a1ccc83d1716210400582550bda0a1447882890a3e189c5e7839909f625ca1ccc967121a42dc04c82b90e26117c95686f501de43244b4831f08360e341cc90d312d52f3e1428964907b2e2c2f682550512002c41e89031322247404c87bb09f626b25cdd16d0b911ede04c80ed0f6d20f65c58841001617b428f8627107a23e447b88e90c2318d404c82b3086e115438987150dea17c439990c92196052c308831f11fe03d44828419088623ea41ecb8b001609541409291121e20f44bb4b8b84aa0a24005894f17160a1449e4b8b91da4a44140893e96c716b4896488b850217242d688f290830954142800b0bda1484477893b04aa1484420828912b92106290895312ae242c41ec0990cf310dc5b2400b84aa0a14005820f0bda19e4290851f06f60e045e746798016083c2f682550a4219e441e8289141120f6005820f0bda148433c89f701d7147c29089ff13fa1efc3e0850f0c6a26cc0578095056610dc91684550e2a1c642f8850d222203ac06447b788824adc0a546798016083c12a85ed0f6e20f47c7820f0a3e148415980ed108202441448bd5184210dc064867902952106076852101820a245cd8bd4907b14841448a8a8f7703b444547b78016083c2f6851f0a424a2438c850d0f6e1eec53f8bb3012242223ddd2890e32143410783771f1a2a0c0a8809501911ede05e92890e261bd431a800b041e17b412a851f0a42189c28787b717662ec485a835f063e0c845dc841b071a434c97090fd05022eba3dbc20f0bda1484948837705022a02308c635056a15d421a861086ef18d48ef400b84aa0a142f6851f001603ce1bd83811715002e1bb85ed04aa002c4d8828913e618d44f3851f13d2278c3dd87b7015a143c049843708aa48b438987150e321bd42f8850d2192032419280f309f627d2075c05b01d6052a079c05b056e4ab4075c0eb01e618e43269166801709541bb80a5001629bc1448a7d25220a04538400b815a17b428f852f16c62db4420883d16d6002c7c7c2890c95002e21b80930a1e18d4228922d216a1c64192850d019201b40358e45090203bc073800b0c721b84398868b05be46140b58f8e96c703b45b18289172a428e049903b886e3912447c88f01913916686814d21460512686d06108a12d8e0768635252243440608b65086e0a045be4b5d81da0adc95680c11a191ac6219863516ca03043b4437784aa17b429782170d621a34142851f0a422d745ad837716c62d5a5b2c0ed0c6a4b546bb4b638a42120424b849b093213ec29f828916ca2d8c2ba8e511ea600f40b54d0d81da0adc85b84390e2e1c5433585f10d8a047a5cdc4372146052a5a7c41b078e1132445c2b7255909562f684d30a3e1484297848108c6126c24c84fb0a7e222c12a80a517362d3c686892d1256241c15c809906e6350a686c20f15f22bdc52b8377012a0ae46a14b9b847e24845718ae106ee2b8449080a514aa024c6a78d0919ee35ac2559159232d09562f6852104aa2e6c5e3c925041e2bc25cdc2550bda13ec28f8521169e0ad45cd88eb125a24ac483837301da02649564b9b856a083c51d89cd15ee295c04a8d0c969f2c0c107893894770e0491d42558bda13ec12a488ba1024a7418e48318c5a10e454e91c284ab2b6c28f862710622bb44e5892115de2b8c52a80ed0c62499c1bd8254905f18d441748318c6a24845778ae314aa0dec417c57510291a6e3a792748bdb1a6c2f6882f050a2772417c5ed0d3628644f892970a5628ec48089f106f648844e2469b905e17b4142869b139520be4178215042217b4477852b11e223e41bc88e90566029447b838b0132350a417c5ed13c623b410989e10a5627a41be88ed0936125c4d880a513ce0e2c0498d6d19ee093c6a14815887242dc15b903a8d37085447546998d324984537469981da03bc5b745ed9116204444582850d32222c143823f04fe2d4429581f50902143c70f863508ae1c5c38986c90e9e2c7c59f8935102a0af408a90ef21fa497c2d680af216a180c91791eb0b921c8c32384df0a9a1a6c20282930bd9205631a84570e261bd438b874f0d922c7c59f8831105e24d45a982bd022a43f492f85ad015e0d746bb922f09561724896872309be493234cc88b0d32204614292828d33222c143852b11161a641c28379050a24b234ccb4f0a5607d4445850f050a18dc69c8e4525ae1a6410a8927022a4af487e92071aed1a6631b84570e261bd44908811102a2b7485a80af242e0af408a92bd21fa191c646805f1aee01b406980810d312d3e13f888a92f31094574488b8936123c5a7888b25060a244bc92a9091e126c941897917ba2e6c93b8bc712fe0454972863501da04843358717251e114a5e3c20f07022f4a5cdcbdd178e26569488b8092f349fc93790f925224b7c29a8069214e491a445c4810a5625e44ca929f25620a24445499592f214ac5a7899507ee0fe4144927b1c3e2e6a947c437131d2e6e5a180f1024219ac38b845114d210dc59b4995969e14ac4bc8b9b132a31844d48ad524430acc04880a50716350a4cad221132a25fc94c9290a443) (ReplayFast.packedGroup 6 0x2be45798af5087202bc15e839892bf2efc4af92b712a52efe28f92af17b60dec5df52af8c6a147c28792b708722ebc42e88611766114c81f837b015e1c5c94790fd25c248b25efcbdf25064adc1429294a4df49bc953c28114ad49be13f839b050218d45e3927f1605411631a904492af1494937839b042a0844953837f12ad4a9e29792b125054116219904501de40e493081e50e2a05342f88144a52f03bc586528d822a4b4a93dc6270c52159c13380e2a47f0e848ce522195564a4454d5203873a106a8e9c63720e54116930814d2089470e2c58566a08b03bc822509b88723ea2847c1150b5a4a3269cc00b16bd30b637a9296973f4a242d591d28e0734e45a842b58c6210c422987150e660ad42bd91c287370e6c14487028f7b18c4956470393960e6c847926507362b7408a828715b603c409086690d8e1c0c61687bd08f611e41cd800b0bae0fdc57385af181e2e7c1f4508f85060e6a616c39b0a4a0a249414bab86f6115a5d3d0cf088d265e23784750a59205e2e48483024d188e84e85eb0c451ef640b87bc824f16b408a82bf0c5a1b1c323872321ee48bc0938996974304542d68b9a8f7b147428d8525001648843de903e973f0e3410f9228973b110c7e64b898c4e186253dc373219529d60fd89ed8256191a4f4c63101da4a9a390d2af0ce11a6e08b87208c3b1c5c22945ed886e2e4a201d245242244f21cdc39b15da253c140828513e62e0c08a864b08062ea428f8b9d06f6146c2928c2d14fa04742f68b88823b0aa408e45ed94fa192c4f98c2d1706045431382a105463f140e6808908362e9c2128d0c87371a6c201800b073627b42f6861d14a917b631a8281050a2d9c5ba8843107e147c81f922325121c5c94785ec8c3b2484005852525062b6c202851f0c6a189c3de881713d240fc577858d0c322e7c221845301e61c4c56c86f50c3927a631a843908a62b7c158908f15bd1ef691f883a880b146c31382a10546058c11581cd004240fa1cdc6350806149400589f111da27843dc87bd1362272c28f903f050227a41bd8405073629d43898455086e279a53ac50f0c521bd484d82e707e527b620189ed14f62954484851f050229d44f28a7093db18d434d80ed24fe27b45d082811756114c38b87150cd617c40928121029a04540a280c1127d2eae201800b086e2e7c5c94ba1847e1494941828b0a3a146c076800b0c4e2e7c362845305521c5c38a866b0be20494090814d028a03044a083eb24412e7e313841d086e18642c4884d109640fa4f6c40315de25445d582810a3e2e145cf89e586f64a4234dd2b905020a1434d864b13c62dbc5378b670c6a4b5234dd2b90502100c34d8ba9129e27cc5d18a7d1706147c0768433022a2e741bd8d0c8d374ae414282810c6a1a6c4d88a7724f629c234dc63513da27ac4f2869b207127b631a84031742147c07992030d6227b25d0cba117024b5608a9260a5732bb452a863513962b94219903901de1da49308715029a04542f88145018224fc95c92bd84fe2b6a95cc52513962bb4941851f14aa03cc57286b112414ade316927ea24b03940a2429584421c5c38986c90d9e44940fb8294a55b03c421891cea5530454319929101da14d496e8120a1af04b433e90d6a54f10e43625281808e041293dc1150b5a49ea93fc2b724fd1b1622987170e2a19ac2f886c5024149fe21c857508bf117c229470f81da051c0a68d0c8c471c3c31150f9895e13725b0d10f056204ac3684b5f89c6141a201cb5f07f22d7c29292810a1e49bc31992a9255a2d842d58117254e49fc15e90f9251e1c9429a83850e2e3e7492f893b08a61d4c0fd841d02a6100c7e6894a96c32d841098948a5531494937852f25064a0400592a9256343e4140927ea1f314bc941929121f14aa61bc83852552251290cc52724314ab61fa8b5f8a4a14bc941828916bd4aa6293852324412d7e29292810a4a49bc5af852f250618cc953927f022a16b493d90f9850a43e2953c5250a5e4b9a5afcb5f0426251a94fc457251e1c5a94cc22b05414a5e970835ea4ef49dc8ce40a7802a0084053528f8e9e49342b490f0a4f703c42bc8b9aa4ef159413e4737898a1cda93ac047020d499e95c922e93df058c168856508fd27b64a7893f252224f2202c6270a1e27a44f288ed13da0af408c85ad015e115c85a87170e260c7c38287230c8e0fa4202838d083627ba42bc85510ae11fa926c5af0232189c31487050d924932930c0ef20c240e21f5c23105410ba694487170e0a19ac2d5811707d63e3409082e9005a01ba926c3e9181e0e3410f8566a4431e143c1847ea40f16ac2e545258a42149400585068caf18d42bc842f0cad1a6e38b85790d35477e580820f126d18765718ae121962ba222fc7170e2a1d3c39985c90c3a4032079c0f308bd45e662f857918151bde84e86f7219530b60768a7d252229c25f0cad7155e4a4454f4bcb9816317c9488c2c977f2f845df9291179545b607880ef14fd456608a8d0ca2231c5404c85f120dd19f633e8146a1eb15ec32550a78aea15cc586508986e648b254eca9d22452f561fa8b32979f45e420d4bc197aa2ec49488bc097170f1c20d4b7181da298a4cbc5dd030a1b023dbc0d70e21195e87a844e8bdb0fd45b84399825604547d442558cae4612005c5ed04aa002c1cc84fb0512)) (q (ReplayFast.packedGroup 6 0x18d4313850f24fe115c48287170e9e222c2b485790c3223ec0f78443202223fc0c288f4950b0a041428bdd0c3a2f7a48dc63524fe4aa44c1461d8c6a2a1448d897f131e423c21b861c950b0dfc5424bdf92de0dfc4b24bdd85020a14046850f0e6f1cdc948890f0cf225da39bd2890e2a1bcc31a890d12c225bc4b285ad022a43f48778737086e498402c917d06a52f662718bd78a0211fa526c635215243f20bac08d01d60a140ba890314a2282428f8a8b147a28a427f8a529453271c32586270c620adc33a90b714521c4c38a86f50be2432490a8281063e42c4526417597ae05d441ec4ff01d505d641e8bd70a3e2a2c142828102e92a2e1c0837b188905d628f8c210a36192c257808d01d6189c4d38a831fae1e245ec8ac310162a2c56b8aad157e18c486a81150cba115495680690e262b240db86f502ea432c81f920315a12f6632580ed0f7640ec5e54bd7907a0a140468bd18c960a04870895b15aa03b44ad92cf1c8920f6142808d01d62f4428f864b123a20f43dd84ff13592f464d48637123a0a1432580ed0502260408a90e11aed197632e8454979327dc1098a189357246c93f89aa8ec718d448689630ec625ca5cfc635173d2f0e8c5928096c303841d644af89b212ba338c631245912be18584d5062e12bc31484e30a5a0da41678fcf1506140c9138b9d0ce20fea567c381070a28ca4adc2131516474c5e449558c6e438483942fb85f6019a351c1f70d45242e4ad890b12aa4aa44a94a9d870a4b02544c6351512115c38b874f24be288410989f8951318d47dc88f294a32944504821312052a164bb92a912252a0e009801f014128ee17a806693cb14d492349a7801a453a4c2c9ad087224724afc627083525761108b6092b310e454e4957892e140a48ccf150482394248ace2f1dfa092479a486b81be041a420c31d102f12d417e48118d7a468a3d7c41b08320e7c226479d845a49ea3ccc02f1f76059a3c9c43708422b3a3c6c5ab0b5a30c2276c4ed03a11e2e0db87898c4e1aa23bfc4eb06691df651d892d06e624aa3bdc4ed03991d6e1108c0e8e9b10dc59846c3852a115a356c635253d1aa680e81a08ce30e841f9461182321e1a2f4c437146517960c182028aa3045461945258b361862230c3d30c31101600781cc873300740834377a48238bc0eb8e04856b0f541e3922882870dcc22841278c621b12075c39b024e03ac1078211120623ac480828511e223a428f88f90c4e23dc1b9861081d714940938a0911de0e6c4e68215140e0a144fb851f13fe0dec07541398eb6448a093c9570a4a0e6c09391df17ba0a14325813912ba147c5ec837b0736477c142864b15160acc04880a50a7e350a09cc1270736083c292895717ba477c48e80ed0a3e0a044c08115107a343421b8990824f34e409383770a4a04e41cd820f02860e644864143856a18d428f86030736083c005850f208a10142308285125a1dec3bf8927028624a2230c7890f1a259c4b18961028706ec09581150285101628f851b057e189c20282a32032259c4b081cd01123f1405a811508361e1c4b642b587360a0413f8bc683d310dc4bb413986ee049c69c81e90a3e0e6c107800b0272243c48a929106e6244a09cc635041e189c82280ed05661b1409c841d0f261e5c4bd90870c3107a628e851b0736083c005862703d107ee420891283d318d414089070efa1e0482280ed056611fc49786c50b124b420c2d0050fa9050e2d682bf016a455435687530e4e080c92f85c90bca17a40c2848308c104e631a908f0e2e114c35481150b5a0afc0768143024219a436390f70c9e07dc0fd82490ce204e40f44257886e30aa0a1c0ed0b922e6c3a9874d029a19ec361814303c6095a093c39b06ee083c09382b507330a1448342b592ae0ddc09383990a36147415a445f8aea18d422f42b58736002c31a820f057e143c3bb891f121a241c3bc847f056a0a0448b890f0b5a423c38b872508a6177c20e8fcd12310e661cd820f1235049e1bb85250732204400584050a3e08fc1cd820f0a1e09fc09382851271049e31a82bf0872114c38b87130d921d3c36790b30f321e744ba89850b5a193c05a87230b9215442b8812687330e641bb4787884a04b47d443998736083c4ab85250732147c31a839b041e002c28790450f0e25cc5e3878b0f1e259c3c4878d087240fc05a84530a8a1c5c389874f0d9e42cc14089610b5a205c92f47878c6a0acc076927f0d8a267c3d787b1083a109481f8fcd134d0e6631a89ab24fe4a521bbc5250736002c1cc8377050a2bfc52b840515ea189c31a904515f6166c30c841d15ee4444229437792ae14941bb8a8914fe147c542878715024a441b98a828f0f149495383779a7214944af851d0a3e146c31a839b0016143c1bb895310ba21845d98baf06f62eac23f80af21fa1c5c389928f18590dde822851f0c6a189c15980ed0d8a107421b842517be25645e8903f10d60ddc3c34959978625644f28bd69fb310dc8354bdf85a20b3c209887297a33f345e8495f8502257a1bbc37b06ed257e1cd8635178e0acc07686c5086e2bda1ccc9570a4a49bc1cc8a8912be0a1452b495f9216147c4af4bdb822a16b42ba9291018e1aca4afca81150a279453f4399a4de0e6c0058bdf0a3e257c202828507312efe21c8fd922110e6631a89231606) (ReplayFast.packedGroup 6 0xafc05687dd0fbe0a1450e850f02520a0451141298c6a2eac38986f506be1c5c3a790b50b5a497c39185c90952137c2b6857704a90366142808f0a3e23a447788f11206241447c85750c6a02d4542828511e2189c28790b70cea446438988f511fe1bd41ae82a1063e0a0432d406d850a023c28f8175031218d4101806d07020dec5ff927f156901b631a8285011e147c287806d01b22f6c09480af216a0c7c140850f25121c4c37a835f05ce18d438b874f0aea43c455386270c520fcc7e282a115420aac22f841d08461064554412985022a9206cc635050a143c53f8a93057e02b485a82810fe21fb494487170e9e1b243898635151a1da42d6811521fa193c92f828d0e46172432384ab0a9a03642ef85dd0ae2020409a868680db18d493f92890c6a0a14047850f04ae02bc85a82c700da0a042878635216a0c7c3138be511220c845f190b117d501b694487170e9e1b243898635057a16b408a90ef21fa193c89685c90c8e01ac03681570a9a036411281290c81095e38b86c9050a147c313889117ea0a045f3928d0541080e0ba8285011e147c10e820305022f8210ec38106f6311a101c1890c6a05d4142808f040603b486880c1050219e2101c50f0c6a147c1428c11216a0c7c3138c0b0642307c849841b24f2306a0c4c175011e147c0c48a8b0a3e0a143258b5d158618c4313850f216a0c7c55f832115a2080c08a82811559080e3de8bcf1591062628f8c63050a192c56b80ed2146317a0bac08f0a3e05d40c4820303f60a1448692910502243a101c08f0a5e03ac0e9821d0d6a194435780050c6a0a1428f927f12a6259c101837312c9080e05a863524fe10e4142850f0ce20ba47de90fd050225820c4c51f13260a144b992910502260a0bac2850c96049e48e89ad130a0adc07681268273017c0c4408f8502023a05fc62d0ed9025e09c8298811f1eec04b80eb011e05c40ba8bc9017e18d4075862703da0a8c1018a07138a2884513812b05520a542f4845482eb025c3dd80eb011e05c405f863501d6189c0f682a302ea4a4431e8213244230a41548b7a82eb4a24389864517da2a6c5dd8bfb057a045405689ec812f025c075808f02e218740ba41e985e20fca0bac0eb011e05c404b86350c4e05d447988e911de23c40f682a311ea04ac15486c282eb189c48592890e2a17c40f682a302ea4a444878975055207a43874175a5121c4c15f863512c224344b1811514ea43f204bc0eb011e05c4358408f811e095c3dd8285017e18d4075828502ea07cc0dc850f012e2f241018a07138a02b45198093086e197422a80690e2606dc35585e4840718d4287821313f226cc15e85ad105e282c4fe8093086e195c7f787170e261c5438c874f0e461bcc39c835306a214dc24284df0986172450087c10f7e18d431385690ada186434284430dbe281416f812d00763f6a04bc635050a143c52692890e261aac04b863d042602b4910820301da060c92790d08c7b18d442d8a8101824aca04bc64517d9023e3dd82850c3a03ac0ba81f302c2095c3dd8635050a189c28788310d66115c38b87130e9e1bd404788f311de222c47b85690af2186447d8097088623e486588fe812f27ec2938bd90d5a0fd44d5408f8c6a293439b890f0f2a1e444bb80ed011e025c6bb90d10222044c31e46b3906218d4359885f11d249fc482485f949a217a418c8f1149a25823ddc28514a2192c3588bd1018a20c2358c64b14a226a44c089551239095e26082850f76246c35880bf817e031c1c0838504ae28ca358c95b173e143c54e8a8924424a443588c3107ea30ba4adc635179219147dc8bec9237143c48d861d97be1874616890092374b04544929312dd217e48d890e8f7713041428a510c9643843dd8bd11063256c56a809318b51eee28792c113511d8e1268dec8e971d2c94544af81da25720f5c4e30a0505d607581750c6a07ac28f82850ec612bc1c0837b156a2ffc27f927f188d12be07581f1095d19e65f0867917951da65468b63151d12be140876303d6147c0ba8635095e023422b87190a1a217c03487688ec703ac14281eb0a3e05d404686270f7607bc27f82a30ec6264c2ba81fb056e20c24c9c99906e6264a3ddc0eb03e21eea3b1c90d12c625cc15887628f770a040f580eb02ea12bc0468bdd050a29344b0890f0f7613fc4c1485f8192217c05780ad13fd2a161b988f693f71e5c5268774935723f4526897c90bf18d422b8f8d0e32054496d46b38c6a26aa0f5c281150a07ac56780eb150a0a040f58175095e0a145e48635011a115c38c850d0d66281c05680c900d207c43b4c9a70f151ace31a84570e2e1d3c313850f042626cc4fc882f057a16b450585c90ad215e430c8a0103de110c8088a05030a27ea0f5c0eb050a05d4257862703d6031c05f83850702095e60386350c4e30ac55e82bd0b5a04545ed87690d661e1c62e8c4b0ad24b1c62a41eb811a07ac948885b04262aac12b8b6490b74a445408b65086e2f020f5d2890e2e1b24389864517762fb491082bf015a0454526864f0c8e07ac10f812b053e2fea322d2890e2e1d3c36487130c6a084c42f885b14fe2ebc15e811525be43f4327925f1aee02f4035806d23d6035432386450d3d2a160ba8a8512023084616c37f11ed30860758175150a2f76474828111e616b415e828511e2)))) (q (q (q (ReplayFast.packedGroup 6 0x26fc21b814f0566285414289d88e4326fc47d8a47251227640a689eb01221c642868c1f14020a0450f85ad0a421c5c3a786350b9613042a18389148e28bc4df843711f605344f5809125121c5437987170e9e27641408a1f0b5a18d42e583530b92120c2978a39015e19743908b7796ee1d2260fc20f015a032a308c6350c21291e60f88fa94830dec85b4a258bf24a620a6c9d9050a28544df8c25144a07040a682b7148e28bc47d8a01137e024c21b909f09fe290a0a6cc25144a18d41408a1f137e23ec5178129070210dc0a6812d08aa290438b85ff0d92499a612c635050a285447d89bf02560aa45178129870204a2610c2b12245307e1c08a2e9823092c70c4bff940a1cfa5f5c48522f92f9e233850282eb0aac0ba453b8426144c31b8a13070a14ea51eca3d147e45e23e6ced31a5e0d2477647cb8f9a1f2c0134be197c241447234be1867e0d2471b4bdfa42247625eec62507e52f6e0b28a751e16091c6ed47bf890a1efa5ecc48f0a062f5e236846509b92f4623b84690a0527e64fc8cd7027e347a39dcab70872313a0acc15900fa18e204ec09d0e752f3e24591350d612f2e30b8d46979323cc47a822111e12f0606b83bd177b152c1cb4b7b96f6370c1dc8dbc96f70f141dd8f1696c712648a3474b890e491485f91a082eb08842d685e10e961b1c367817496c30fe4598459181e204822c2c5910b0a11fa5a4c5290c552cbe81f8542954b00fc55242eb800a0baa306cbbd0c192ca62ff82a08dfb0b3c24b86fc9417282c23f45fb8be6106a2fbc5f70bf611fa56ac48b076a182412786b095a3139c19b4acf8c520d941f94399801e0e62564c4e509ce104a37ec4e708fd1b9e37e86e6958711b42834aad8032041a555c0dd02152a960438026953b001489e4a8f8d2a4912545c3db23b92a260f690e2894312340b5405180a212847c84721815e13348c284c70c6a12949158baa837b05640de40d181a6034406a8720950b13dc84a4a81811246aa53fc011233129d653a8253049236da53acd7f04963872529d0c5046d29460cf82790c551b4609586d10531221644288d711ce15e444a4885947e23542ba8884949b005c0cf8f9e947f15cc87a455d8ac2157431545b78b6e18ac2b083f2947b313c6008575189928b67cb820a9453078c3474a239aca35d46ab91b31ae1155e2ab85550c5515ee31884310af61784612844e840302d410045b18b6616c423f4a2189f22f5a509c6371425285e17890e894270e1422b4a0b803e0cda1d3c3a7083512e625c862a82db449c0138061041903de01c816d1f4a03da504cecb1dd20f046d5486b90d63b3c77a83c51b5d281e1e08ecc940b118c236850489a73b3c77783bb1b5d03fe277833081f3133c269817c800703fc00180f893ff123c23684e51fd613724fdd15302cd27e609e81411b4527b624c850293270b344c949c7840a25523efc4330fbd27061e28658937b3b4469683431dc518be109862e936f107c82149ad838e0a8a12fc25f239926ae2df9276935317fc94c46d7805e1b5a4ccc4bd2539026e015809a8d83056c3604993896a11fa4c2d1e318ad260e021888c93030d1c19e8ec892eb2e5461d82ad157d257670986591d95256e247850692ab01843b6491b86823572485c34919dd23fe246803d22b923e61de8d5091df33dc19d8cf48e1f1fb467746b38d661c3c6c546b387720f146c245e98d6617a4819488d893602a2445c34b069a3b2a3f8ce1f06fe1fc2435c86b1b660efc6d2486b87860f0476945778aee0f92353c12d02562ca225bc4b7033506f627086a70379217e1e7902890b718dc92e8454907b2c7c9268b48906346741fd467d890e016c33e47f186f22cba3f6ce29068638b23efc41f14cd1f7624c8b5e8f8304ec8eb4659a32e123401e86588f7f122472d47bb8bb20c723cad1972142490a3c8c019033d1db625b819c8ed712ac8604769879a21aa3b2cfab0916123476947378e6e321464383b919151cde39b83c50776333a39bccc5077a3302387c3bb1ca91b0e1f983fa8d671acc81946b59b5236bc6d291b31b591ace1de83c51d991ac62a585808d5b38ec6bf83bd1c811a1e31b92608b3316642c5903e8d0b08143bd467d805e3eec0b6467980320eb233ac03b078a15fa338c56516c10b260ac828f0591196e02d80591d01195e2128c488c8b18dc322440b8bd6102a322c37f20d119066f783b91bad18f6313862923851876246912884df16b413745e98ed636b22f2c95f088d177631b90688aef10641d7456d8d9215b44db89c1023248ba2b6c6c90e0a193c88d8aa68a6f14dc1a3833d1e3d14de796833b1e45117e2f0812b0cfa183a1cec23d04d50d7e294858b17b10ba63798714852f42dc3b28298852b0e742264257896a4afa12ac3d3205108762d682038c6a22320c4c635207a484a0bad22f029a0a5a0a1c467047904d63d183730f41023e865907f028501b6047883d00d904a60498fd881b305840ae81f280db023c28f806d01b204a409a817507020dec51641758a3e05d44de8285136a18c45d587170e9e4a2c2d68281136d05d695b90b70e2e1b2421c8631050a189c287862914262244057922d141e0b9c1408a0d0542087c7e28c0f07e6285a09ac285011e147c54589c7141228f48188a2882530364047851f0a5e294c5058a3f043a) (ReplayFast.packedGroup 6 0x1f6c2cf862d0aea31fc30680c1190a386223ec1c108fa04ac3e4447da06211f438f87cf14821f8223ec2bd04da07048188479003611a423b8471059a0b44369867f023211f40cf87e10f921f4c14c83f3037218a4104447d8fc21f3c3e4837b254a0a143e2439388d211dc285435b8fae42643e441498292410c23c8025004211dc1ad828114450d6e29086011f3e18ac13c847c829313fc010801501420e0c0e08135083a40c416582cd059e0b441c581490702024c6a18d5918d2353c6ae8d670c2e18546b6841b0a960ee41ad88ab05524144413435b812602bc190835b11be22bc3eb86370cba216c095867707250526012801b0042005416682d1117a22d445487cb0c6e0de40578fef057604ac33b871f117226fc8ce8898826b10743bc81490f5613140e0879f197204d427f90f30f6104d68188134898b05243d5802108ee22140a487ab0ef2006c23882cf05a242643d48f9f098a4694360d0190891131614082890f2e42543d641498ef240c43d1841d0a2218dc1bc84550e2a1c6c2f884c50f5a41fc3c286c10f3e052415982870f1d052616882cf21321ea4096841d02911b0620e86c0a0ff0b3416881c10f3e0aec65c87270b520a0c3cb85af07e61e9a262c637083a40c43d1837908aa1c6c28882cd05a213143cf82bb19721c9c2d685ab20df1e5c8ce87a699730b3c16885db0bd6106c3d446c18d8241ba262c637083a1de481887a306f2115438d851103821e142628781050232e43cb44c585a20b3c84c87a9025a0a3431b841d08aa1c542f885df0bce178c3d8907f0f1e089c262507f883a0acc0a4c1490d8302643d044c58f2e18dc22a87170e9e1b24160823f0eea456487e925f0c9e039c25584c50d8141ce31a844e87070e0c83987972126421c3d6907f14a21de43d490958c6a1dd47cf818321f61f52849c797210e1eb483f87b10ef21dd405f8f9f0e2e060c36490f6a11339641238f1aa10f41fc141828908fa3e7a83fc78105121eac81887a30f020a043d686330f2e0af428885ad20fe1c8c3898379251141fe23c8025059e0b442ed84130f5217ac2ef879f0f620a1411c9018a0e70a043c0506b8c6a18dc472506987ea17021c1c021002a02841c1505182560a04818905108aa1c7c142887b11061f1405789bea0a318d47c7c2851f1d411694882850fe53ce63fa919d1005201621288e28c03008423b86270bea073c1054383870640c416582cf1e721804528904507160e0440280931aba4b646b45045803611c427f9045203246947cf5045804211dc4424a51859e0b448da460188d211dc2858bd10a42070423c801b08ee11c460e8f9f0c022942804c5110bb93ce6412838387060a0423c802508d2008423b85070a16288e1428239203222160e7906687070e0c8048281004a11e40e0823d08d20b2c00a82cf05a22f441428289183a04147cf859f0352068c1f288851e72288c6688d7b028240ec54f5009a0620b3c60e84ff11be232480488bc87070a04818904503820e0a08ec8950442203c01280150fc2041408a80ed023a36821c1c52f059e0a14144838b183a20141c188a9115e442c4554383804a006c0108015057604ac1c188b511321f2c44088bf015e14de1108a4687070b2c16783830a6e024c1548d5d11060c844444805859e1ffc3fe910b10094116297904388d211dc283503d8872108c402503b8872108c60e8804a06710e4218880099a335d466880c11de929160498a44a06314ac16682cf06dd404e28f8366a0170b341688115022e2272804c38b2215227644e919d119d3eee09586350faa1c5c38987150e9e1b3c2f88fc9028e092c87845618ac20ea2366c0bf0d9a193a713cf8b21b535ee6bd824f184935ee7138d8b048a35ea713c24304a2389a208c62b08223eea802c6150c553fae24b8eee9fb30ac404b4fbb8aba0eb2562c421086e10bc5624fb98872064a5f7cb3116762c245f78a5e97b710441f24a7594ea2f6a7d5c4e309ca18aa28cc115024502d605a851921113e964e6821311d53c5e23191709e0712348bf4eefa00e11fc274820a8a6f14dc7998f21069a350a2c7d0db0efe163a771c46522c53ade1bd922c8b1f3e5c10445838b06163c23f4e89870225ba740d0db1f2d39565808213126d39160fb8d149c3f0d2401b82dc9c3b461c85f91f29b9f09940d791309b872cdc57b8213125536f63d78448999f13a466741c588ea07126dac54d0449000624280009b5b00dc6d4c485095649526c2c0eb0a853546290806c9a7318a42a14ccf841a072a197c32f06d5330624691608df3185c4ab43e98a3e205a1bec5ab022e0df428880af06ba1be41f44cb9857a16b43934c87870614e22dfc5bf04f9321675b82471b65318e805923c97b72f6c7204c5f9972030476241c5838a40221c9c39322791bbe8d386ef23d5316e277840f066d311e540905d0665311620780fe9867082c8094c2fa2ea1a4a616c355234d30a6124824f04a636d2612cc25048e09347814c259b9e09046e14a47822a45cc3274a4582560ac40a445a588ca11d42d24a43a18a08f251cc3b1021221aa50fc4970a0d280619085eb13d704cc0a7439f873e1052380c34305b5116e06b816f049a116c38049bf857a045433f472188420c840a7ce8908a905364ec814d051229120a6ca2f11f61c84521814d13d6)) (q (ReplayFast.packedGroup 6 0x2c4091879f0fe622243c786350cf61e1a091c44314a102ee05d80b1024608fc01282cb002a0b4408287b307ca15a452887d70c6a1f5438b874f2425048e05d83e70162009400d8021002a107422187b30f961f5c3a8812d0e2602dc37a87c3057e1dd405683810126191c865909f06b6051c3ec40bb824603b405d877888fb0dc41c2837b08fa201a05dc0ed0ffa0e0494880ba824708fc00a8025020a045c16582d1024219ac33787170ea61d44909841d0ad20f92058c0b108f211a42cf812311ce15ac20e88950fc212bc31a84530e2e19ac09080ed101d15ae01282cb002a0b4408283e48a330b3416885ab114d048e09185190fb64adc3d945198162048c23c84690b3e14642b5880a8ae318043a4456b8c5a0094165801505a2041444183e5251610748df451982460c9e15b89e8824702c405b88610f8a0c9c325862d0ee21e7c1d883f5110e045c33985191112108c3c384530e2e1c6c33587050e9e048a28cc79f059e0b4484c887f0fe604ac84d4327859e0b442f085df10fe426444441238c5a0b042d581172426474488392070e4e048c2b8856b064d11f611d87fe86b71f3c08b88c4826b0b3c168835a81630b2c16782d1026a1ec405885190f92426422483e501ca11f43cb47c98f6202c421c863108a61c543998c21050a208a3cbc4390c62114c38b866b059a0b4409091d1022a21ea3b7c2cd05a2226c8ce88c48a9f0b34168906e88fb10e43188453016e04b438b866b0a9e09fc964847d10ca02b47d481171149153e31884530e2e19ac13f92c90f2d14663d880b1026a009400d8021002a1f2c21c863108a61c542f882cb059e0b443ba8a4501261f2484c87d7089204b489283e481631ecc058880a8a2f0d9c1c488e4825f02dc43b40b18f6218c4058866b0e2e114c20e903a81631ec409a823f059a0b44097919d01610c9e01684a501ae3eb433080050dfe1a241ca851503ff469c88d40b18c620ec416082cb059a0b443b788831006045c091812100d2039401683e5083a114c38b87130e0a1d3c37a911b220e07fc2e485cb0952016c06b85711f5a1304330831d000a1bfc344863906e21c745de8327016214541ae412f8c620b2c168851707ca107422987170e9e04bc28c87f48a2f039409081150fe904be318823f05820b2c16886c9025e07fc3fa81150b5a193c92f90f7024217240ad80d5090612ac02c80e5005a3eb41f28661083a1af435c868908a6489420487130a2e44b20ffc54f0ad61722097c6c90e0a08fc883812f02420454452412f8c620ec416582d101ca00b41f2841d08a61c4c38f81ff01a603f433086b9025e21e409988a5081316b43278db50b9104be16082cf05a242643fc876f0fea04bc8bb90f683ff1c3420e802d07620b3c168840910f242643fc88830fea44b42e5864f137e43dc0ff84a501aa015c0c380fd0cca1a7a43cc3f511b11ec640782cf05a21ec4096812b11c6426445947b191ce18d4455841d08a61c4c3f084af0f6202dc43c47b1857e191c05687b091571f8425788e7026a0b2c16883e501ca203c83088dc895f0b341688117022a12ba09ac13511ce15a440783d5115e1d4c45548dd8c6a114c21b88c0915f18d438d87d5183a238a455c635059a0b442e49213114f16b4257413587aa04d2452c3f5113d223e16682d110ca46744384135983a04d44474897850a1ed2447c88f050a20d2447c6310ad2114c38b874f0b9216ac2d68285110b0b34168882b233a2082441c2cd05a216ac2d68f38910302dc3f5487b91b2467445041bf8aa606fa42dc213016e1f0a1bcc3790a22216a434c3431e5d20e684f8fdb06e20e0411d88bc904f024c84f480586423eda3e3cf111a760d0c785479f857e02dc43046a5891a48d20dfc0db051e089435281be85b3190c16c46d3891a44aa34dc381111d19ee0578673110640c443046778c621e1a339c0ad0f1d18362a085068c032a7436c45fb8a26144443490311169131620e84350842239c52888e0827312b409c44af914e467446e447d857a0afc432439388421bda1c1c2cf05a217ea0a3c51f059e0b340a3423b859a0b3c809414b8a263e1a0a3c38906cd04d681e8805101d02de1c180b7026a051a0a4cc29184904d609a90310ffe1f941bd87b3208a0a244054147816e02ea08ec279033d02ee3f282810fe902de1c18135083a40c416682d102920e4c0e0823b016e02ec08e814b113621ec44b80af055603b415d812b0bc2051c339867b0c8e1d8408b900d113e22942da83f2829740c416682d1233a0a044138823103e20ac05782bb025603b434d411d914e0a0441c40bb817609fc45340bba06202ec44d8281104d02ee05d82b10bc20dec7dc40bb8382225c1408822816f08ec1c981c1026a40c400d8471059e0b4413682bd022a04740a580b7115602bc1bd90b70e26191c09688af0836189c142819f041902de08a82bd083a04ac15886311f522efc05c80b701763afc18c8ca08297233445980af02560dec4df871f25120a1c473411d804a11e4136823d02960474459414b822a107423e887f056e03b4842814b012622a223ec115057a107409582b1095e220c05786470ce64484440423b826a40c411d80af0f9d08ee1c981c1026a107423e87c70502409c13f87c902561f8415885e108f200942348015047604143e2817f0506) (ReplayFast.packedGroup 6 0xb560e982cf05a20b540538d5f1dbe079479542d583a60b3c1dc80a71aca3b940f28f2e84d30b2c16782d11e8e3dac1dc8f6e84c302c40978123011e11a416582cf05a2185c7a38f6b06b20b5416b826104d23c3c7248f2d0cbe07847704135a132111a058c12f085e04d41c180b0828f13fc05b40b18176048c16882cf026a426431a844f0e2a1ccc09780b11166176c2b9860a826b02dc091814706b61f3c190813486b702ec05b8147025e0d6c1ae832125421dba1aec08f059a0b4441888a086b702ec2d680b70a5e04bc09182cb059a0b4431a844f2522456438b80e90d921d3c204925f0b921aec24183bd078a18fc8c28f3e816f0d6c16882cf024622c484c88df100e04b409784270176023c01082cb002a18d481c84470e261bd405b887514f6232405087ab06ba024c6a983bb10710d7616582cf05a23dac7aa83431add0d6e05d835b05a216ac2d685a9059a0d741f9889e86bb023c16682d110610d6e5e88383017618cc5e8837f025e10bc22787170e9e02ec04782cd05a2111c1fd85c907e615a40c2c6250c3105167ac8d55068a3d22097c08f024622b409788d30176200416882cf213223440a280b710de3fc43d2412f811e04bc46b80bb016e21bc3d284ff044e2142097c08f024622b405d862d05a20b3c84c88d10852177c09782cd030a0514389870d100a230c818886f057e0d743914185811e2002091c18501760d6c0478801016e0084146847703a215cc23c84690246167401282cb002a0b441ba8eab1d4e0eec0838d9e86eb061405d835b011e20042b990330bc211e423481230b3a0a3401282cb002a0b34168810707f6417c8ce828f047a2dec7854133857618cc099435b8246203c0c2c185056202ec3168958830b048c047835b06ea0aec05d82cd059e146446088e30c6a05140c287130a1e1c3484e836f11990dd61ba8441087a235a1bac8c1087e22da1adc123011e113460e41238706048a1acc2cb059e0b447a38f6b07763792097c0bb011e0b34168812e8267144431141238176048c099835909fe214a1acc8bb0f52089c05b8872826702ec09180b709fe04cc2f5837506b20d6a1bac08f08f211a416682d1050a111c2d1861917ba0fea1adc635109a1e141c08721028e213a1acc82510361e04113c3812512025438c850d183d04be2d585ad1139048e83582bb0176023c16682d1024622dc45e85fb11761e844db841f0bd63fbc11388b8824702ec04782cd05a204bc091903106b2234c46f88750f5626dc09980ad0702236c944919d0e3e228c4df87d886b304bc091903106b217ac818906b057602ec16682cf08420dfc227871b06b61c9c1aec50f06dd0d6e2d585ad111e1d642a74359811e234443987a9085e0dfc109814a825f41ac04780b706b214441ba812f11a221cc3d4842f04263e1a1acc8df10ea0b061b98392844f467438991e9113104be21083731401048e83582bb0176023c46188c9118e22d44db837f083e17ac3b7844f0b5a1c6c3938513016e21b205dc08f11aa22fc217847908d20084165801505a21eb405d859d1016028422680931aa635bc1dc8d74817722fc3d6835b0f5a02dc43b80bb08ee11a423c847110ae22fc04788d5085e427c27f88e4817722fc1c0808f11aa10bc22887190a1a025460f812e81630b3c168841a811f02ec45f80bb0f5a089c465837b016e21dc058812311c213140474227844e051c835422781761eb411384571756284c1b882c11195089e05d87ad0e32143411388cb117e13141c0835906b7024c405435981761eb405b8877015a0b3416780cb213e20d40368516844f1c4c37a80bb016e21dc3d680b1024623841bd8226858308ec4724227a19622fa05dc3f5017602c409182cb059a236411388db05820d6418e88b9098210841ad837911890d6e81888710a761e9a1acc37125121c6439c88b911b618d41c5903110e2321c3d342c1863202ec45c80690176089c46d847708e211a423c87d30162048c46c82cd059e0dfc87782c106d21dba160c37f25121c4c37a832120f205447c64227817602c409188d90ee618d41d882c105960b341678227063208ec45c88c50842442c1b9832108a63d7c7a1871310060c6c1eb870d1fa23da46f185e70bc6121492484a92049089e05d80b10246236431a8227083a114c40188b90e2e1c4c096874f0dea0d641b883890f4e231405783210e42187c1ae43598c6a0b2c166831d0982136492f8884844f048c46c83b1059e089c11d88b922162312113c2cb059a0b3c1c48317118a22e421083211ec23d1c66485711ed9047e15484251f7502ee05d811f112e1f120a2c6350fa9047e058811f06b6048c142882c823f0d6c05d80b10c6a045c11380e51aee047c23e8778823f18d408b812d0faa109438b87150cd617c408f8145018615aa113c6350b36045c16582d107ca10743a887170e3e1c1488d8227025a0e443008371059a0b3c1ac8369116a0e043d142278e2e1b243898779095e089c32380af015a1ffc81887ea844f04cc3fc9019044e087c32787f4895f0afc44043918596166c16883e5083a1d4438b8705220e0e4438f8635022e04b425786018f0e26fc15f80b704fe2192257c2cb0b360b441f2841d076212bc2b5c2850f0112be3a887170e0a446c02e8603015e06245cf84830dd21c721adc1170176))) (q (q (ReplayFast.packedGroup 6 0x4284170460193164b2a2fecb3b08462cd22fdc1171aed17de2f88ac108462aea2f8c4250872316220fc41f0866195a20fcabb083e2ada2f3c47508ce141a2f1c4990a0d0c8e1638155090e131c191872a8bbf00348c6440f881e2f6a2c9c00f1f81161e2c98587070514de24a8536872b035c1dd83948b63123401e83b9206d16ae867823c8b4f3f1484c45998a3e0e2484b45859d623bb41248e128b0710dc41345719b6636841248d788ad7045408b84ca8a9f17fc88983ab05410b2e04484f30399053e1658e34825b04b40a7453b890e00bc02d80c7202a462229bc1b11fd10f4624883d10ab2175413385a28a470f448a1439781ae0e5a266c15513f5132e942813888b3133422c84ca897312d425c4015802a3bba28cc0151fd5145e00a858286bf00541af41c5802a0712262c0150b0912be00a8aa489430054510447f802a282a23ec0150bed11ee00a8b2e82db00540b64479802a16c207cc01501f111de00a8a8488e300542cc422f802a08ba235c01524310ad600a82b488d30054914445f802a489a22dc015223d114e00a85a68883005488e443d802a401a214c0150bf9109e00a904e8813005481f4393802a1d0a1c8c0151fd90e3e00a8fc282fb00540be4027802a009a1c1c01508fd0de61bc81d521590de670281d919ed0dd66088e0886e7189c2a1435d806e1c021adc03d09410cbe24687be859f148c19742918562117a110c63112b107f601e875c83f318c440a415d857a3fe205bd05d2545027e68781db19d5008e944801f83761c5a009c0b7059e058c0b080232082004c423801f06e6027c42282811025027e1108813050a20fa00fc7e702c605840119041108e04ac13482bf02ba0d6c1478291050e1ee442a863504fe21142d681bb148e07f4392401383f20b3c0ae801f00260d740ed81df013e33aa0fcc2cf03f2075c0ea837483f309a416781f902c605840119041108e1f9c095816302c2008c820884704d20afc9258281050a0a2442283830f710b3e0b181610046410413482bf003e004c16780b70f06027c3dc88470fce02b4095837924960a041428289108a0e0e41f853710a90de63f381611a1e024c42542cf859e074c0b1816100464104134801f0026027c3cd8379041e343a167c1d302c60584011904104d2007c009809f059e1ddc1c1835b050e202411387fa8707058468880950ff50b3e15682ce86eb09a40ae815f02c2382c70181f71bf50dce134816302be05847498ead03ee39b215cc4d9036d008e1ba8383050a0a24235847b0b3e008a130c0ed1af9008e01180b70fde20fc15c83728047058c011815d002602dc0828d7b04c20dcc2ba885487070dd41428893016e203442c82b306e50dd605b881306e60dd441b43798fee02443cd437590260ae43f1437383a60d7600f8013013e0b3a1adc35b06ba211c15987f686bb0a9c15487e686b720fc43e82ad0fdd0d6694487170e9e484c08b824b1aed0c86758828f1d2109a6134815f02c2081a16bc0911a550b3e0ae8161059e0b4416accef03b2380a168c1d503c63442167c15d02c2439a166cf3b1c62092477f426984d202dc41d4269859e218c40c82cd04d2219c0b1815d02c20a1442e82211c363a4c0ea8eac859f0a0440c42cd84d2219c40c828510ba0aa43f442cb8496386a134c16302c20a72130c16302ba309471a423b8c6a497a0ddc5ad022a19ac364874f0242193c2e480e5220906b6295877e828f12cc0d6901e810f021c84541358a7e155a097c48d090a385a091c38506fe250a086c5b3097d042e08589811dc20cec767410b9dba3ba41a08eca820f3e0476240d993f239ea066cd431e6604f46e440bb886e0e04049865c816f2a0c06c40a7883610542f9844c811f04ec22d401b891e140a00ac01b002a023c144881e811f0a1c00d402589120b7a00ac01b07f2005420e808f020e02ec16582cd004a02dc18e8069019a029c3ba40b78bb2006a012c0bb070a1dd43d387a5017618dc08b80f1239d00560478c1d020e08fc23c802508d211dc23880150246042c05b810d119e1f4c46c841f01e237aa05bc0bb016e0dfc05d410d802a009411f801b0216041c16582cd021a1f4406680690f75043605d812f071e1f5c31b810c825f0b2c1688f4d1ee20f046f4412387f2006a083c37100360fe40478107017618dc3da882b1052043608b80f11aed041e144801a819b02ec31b90ab21a203c480540bb80360a24813801b07f202ec16582cd0f6a20cc410882909ae045418e8371104a10bc68680ef0fc902ee141801a814f0b34167863710b603341b487ce811f0fdc00d4021812206ec687401b8036029c3fe401b814e048c4548025011e006c00a8107017618d405382cb059a0b3c1689099116e111c07784331bde375c1fd83b9233a2e8444c401b814e009400d8021002a1f2a05bc3850f4102c62d691ba814f029c05b837104760e041b987a2814f04bc21780b1025e023c23c8469014e16742268268814f02c405b812f0176023c23c802508d20b2c16782d1014e168c09a8f451e960ef42bc8dd1021a13fc6a68f1f05ae210a09ac0b709fe04bc058846908f2023c05385a304d20b5409182cf05a204d2053c0b1025e048c04782cf05a2098413480a7028e04d609a8848814f0b2c16781d305aa029c6a68f1f05af0b2c16781e51d91) (ReplayFast.packedGroup 6 0x85492d4147892e0fac285400183a6029400580011f3e002c000852105a213a40f181e10026074c191848f09660e0c2ab90c50aba352c6988d450a16180c1c98faf0c3216e40a38c75005e2f3c1dc83bd1a7a124c66c432383c2078c6a4800b000215bc83181e103c60c6463a801305a213a400083eb03c2078c6a580010a5e0b441c48f971a820c8c1878d3c8d2f09d406e85e087d713ec09a861307d50c8e017848703c6078419146818932142a2b7c1e103c6352400580010a42150c24380010a5e0b4427481e303c2074c1c4850b1f2e125c24c8d411a9634f401e831918ea0c8e1838d3f09524614130872f0e620c8c36f8695220215bc36b423384660e0a307c60f1e69135623c839083fb0dbc1c540018f520b4427481d312b60b4427481e303c2074c26a800103c2078c6a482d109d2074c28384971a960c6463a83071a7e12a40fe8005234e0d541c5400183c2078c16884e90016074c6a1800109ab178c69e40019a9214d40fa84d521b6340c0008f971a8113566a484e9040a135419d83470a12179c6a08d471796180c8028089201e48e46a58279203235142d882531f0a336226ac03d0a6a07d4130924309521b8469f86b70436031c1868c7485a307843d482d08853004c21441d5891e074c8d8805c8017074c00584d509ae03ac0ea86810f520172340c4e90f360ddc66744d580162bfc0e984d503aa1a5c052805c8a77118c237847a85ab38b41ab8e2a84c3121492a405d85aa075c0f28ce8801707540e9805d03ae079400580a519d2438c2748017003a072c18c8261050206dc340879e84c301740f281d503a6002c0528cfd03ae33a418c8c7109d2072c8718017250614bc29f853b19ce1b8c107c059095600c4242820e80171ea4130805d03ca07540e98cf718e2031c00581b72506150c48380eb05660a1c2bf400b83a601740f281d703aa33a4871801700162bfc34b828108c60682130c05d03aa074c05281e503ae074c67490e309d200740e585930d020a2407585430a11002e67490e309d2005c0e5800b0a8501763d4805c80030cec000405d83aa38cc0e98cef03b2380c16590e309d2003c00b801d0396017429782610f4e1a0414087a50f411e9e0e981d503b2380c8718593191e03044838099125509860ea81d31c5e150c062862701d60a84143828923ea2f1c483826111d51e9618881a91c521fb46d68dfa88cf12148dc8e1e80bb074c0ea8cef03b2380c27481cb21c6007400b800f18d62bfc340828505021a5c50281a108ce125c24c81b7047238d47148e1b020a35f418c830d0e5a38bc02e8e2a8d2f074c27481cb21c6007434b41d583aa1ea40f081d305a2438c274848f003a072c1bb8697a3b62bfc340c28505120a04075869686ef123c00984cf0a7a1a020eac1d3014a074c1bb828901d60a0414281e105a2438c2748017003a072c34b81d50f4306dc3cfd0530341075618c81d48d2f178480c437783aa0ddc3d481e303c2074c6a48c752506074c0f082d103c613a40e590e3002e00bc243852f0a7e14ec68184ab00b2083e34b84c7041e405229dc19d09763ed482943778f4e07840e982d10b26438a0eac7a505021e843cf81b722a243940ea81e106ee3a7c64e853b1d2d1e7e3d081d30f4a00fc0d48f99007e07540f081d306ee3a7c72e80a309563a643cf91868f431e9414081e303c2074c1688d431a920b2c6a087a1036e31d48a8853b1a7d1e860d48d0309561e848c347a58f4a1ea60e980a48f4f00fc0e98fde8f4b078c0f081d305a2350c6a490e3002e164c57f8c750a8614ec075851f0a3a34fc1fb82fc8f4709d48a8479f8e561cbc00286df23e23a5c182879f1d291e86395872f000a1b7c8f88d3f060a34f43cfc33b2485117e4cb845e8f3712cc00990e309d2123c00b81cb07063e0c2fc82a08f2f0c64717442988520a8a3c4c48506760d5c00382dc87d740741c1400b8026189c005840907d61e22340d0c707050dd634083748f1f1e3c3cb88f101ea23a23cbc0ef01e224323c7c8fb12d203b448b433988fa0ce23c3ce131a4e079c75f473388fa104a340c25319091986245803923910de6846808d06f2384c0ee8e908c1f094c6e445e1a18a08e219cc4ef067115fe5e38ada8657035c09e80330656198407e42259a423b2c19f8ec882ef05dc0b8850a829f433c33841498292053c6be42238932005209bc4832299025e0708565233d01761a48489006e153416280d5078a3ec4337824b0c821b6436e857f026e1ae43948223044a160408a85e10c5a183c04b873302b2017434047858a960e523c1c48920b51b5625591948c830f1436a8ff700490ece32083b31be20efc6ea43b387660ed46ed46418c8237d23c0c5f50c311de6259814708520e0c2dc862a8eef094c4e04333866a0ccc27784168eeb0a8c1508f9713de42623b9ccc9197a0d3463c477195a617da3b7c3db2051034e069813701f916c62a585b08ebb1a3431f918489bb119c26e4759805e43023a9c02f222d19be244866e8e87224405f47258dbe0092390c99513e104c6098815c8e3b00dc16f4701a32a1d22374c01d039d1aee0068bfc8cf70f5c91b4673808247d2337c24b1cfd0cae31d86ff0655197602081048caf096c13a828a8847108c53342db807603f47fb82da8c47096c8fa461f860e12fa170c6a5091a)) (q (ReplayFast.packedGroup 6 0x161e7d58586867b0d2c19e83471a991f6e219843114d9107e562841e8e9b1d3452f842f14c51d36219874c8fb3155c2ce47d793aa2ce488a8b328fab2c245838b0b15e20b0458845bb8b7612fa30fc5bb0c3d1f4e20c841b078e405a3e8cbe111dd0b6619782d883ab12b40ea446d967227548778b18880b383476982491d5d02a6231846d080a02a235fc6bf1b691b96231846f0b390b468f8835705a1020e270808306ae1b948f841cb89e2072a3e7c013004d1f2e0c887be8f93155c862826a8f8b000470981db1d211f0e0008786813f00043e1809f03ce077c700409f8002027a3e1c00121cd1efe27a84fb02fa1e6a3ddc4fb08f50cee1128349067634923dcc64b1f1a28423dac115229643da3d9c48f0a1515be2ab856e852b0a5422440f5a2da26cc07a89f6892312442ab859e8f633eac28347ad8202009a3d5c33b1ac11ea68a483e48a0b125c77185048f4f155c86f47a58aba405a3d0c51f075d07860f0864a8f3f0f2481440f7890e03da3cdc45d0c550ebe1d7831c8f2f113422483c721311e260298026875f0fdc40b42d5875e0b52134c1f504d218ac106845d0976067a3bcc52103ea09a423c862a8df733dc6608d4e8dcf40740cf46e38dc638f41e18e408dc70f041e28e588d6f0f041d9469f87660f147ad464d89ca17e41c1463ba19a16ec1c1461f85ee12fa306c64b259a2fa22dec99f12d226744bd8175130d16e63258a1d21ee2fc22b7c55d07c9145e1e5919289df0eec1e28d708927336c67283b919bd11762de85b907050e1e23e84188647262c191432b83ea09a42e68b490a2d0ca6277862a86470e0494d43098aae168a176c42f22b10b561f283fa841f333c10441e589d20e0a0f1c8f1222a25aa0f0ca1921a630620ecc9e52599075e2e8862a83ab00dc13040eb81d6350a0d9ca4f01f904de28585ef070503ae7998f291b920cac79840018002074c107907b0002083c07581e103a63f84026800f03660b547bc813715124a0c2a0826503ae07540f1805903b2352c69e8cd91a86122417641d98002074c1078f7903b203047508e95120e122404c8fe283af075c0f28d011a3631cc68a8d1319aa122402c82ed878a49f20f0c0eb05aa00040e9820f1ef204dc4468983001e0782075c1d3026e0a1c075820c85ab083c816800083c32a240f042af8c32189410dc4bf02f908567d590050a15084630f817c841f083c0d88000841f1ea414281d30002014409b8289035e03ac10a81e1841e078c0ea821103b23a7c0f08e94842b126c7c8800f041a2a22108cd4903c234f2107c1d703ca340468c8c7303c2344a0a3c1471a8507860f08211041d078e72e81d91a05075664e81d918e905ee2e08faa828f03140608cb2826f00040e98137028e126c446817b001a09fc0cc4147826e00040e981470a42126c446820b02f6003c274825923ce406428541478002074c24d888d02f600340078259050e09fc075819f140a40648f3820a823b12ec08e41378346000206dcfab070501be224844d08fa2e2a02fc3f507da0176053844680031ea4000400b8452009a000c00100ba13a40e9806f091e1834000805f03ca01bc005831319e1002e000805f03ca01bc247805d09d2002c009814718e200c409b8521099e0e0c2a285570aba431467f8cf919da12241dc80db048a009436c86dd0d721ca46da82af0b01051e000806f091e0174274800b0026074c09b852109b23e7c3bc8593039d04de00081d500df017c0f2800100ba002c0098cfd00de078c63881e50dc607940fa813703c2339a09bc48503ca13a40e98205060e33cc10a852f028e461467f872f026e1b7c2ae8749077233e210ac05b095200c424281d30a0e179c24b8cff026e131c10a917d192a0ec41e283b907ce086a09bc0310e561cbc00286df227a1d2409b83e707620ee410dccd3203633e20f1c31900df000402f81e519ee01bc6388cfd0a6a0174274800b03a60b5410d81e319e2083c67342d586460c72168c6e7070d078e000805d0016081402f81e519ee01bc63880c719fa14d427482e7043633c40f18a170a86060c49a89a1031641644bf421b83a60c8a0f1d02f19ee0fdc1fa83ed19f2418c4cd8935120231841dc83bb031618d45d0897e80df000402f81e500ba13a400581d3064633c4000805d0016017c0f28cfd061a33cc8748cf7090a4624395872f000a1b7c3c48f9719e9017e000805f091e017427481d3001601bc7cf850680bf00040378dfb001633bc02e84e903a638cc0fa81e3043638ac646805f0d3e194418c9165191d086e17f83091c52498c64741e39c6612ac717853508ce0c8c714406f8002017427481d30436123c306800105a2323c24980011c5e33bc01580c100ba002c71590e900b601bc32680050c76078c22e8f971c5a0b5403f833f0651078e71581e305d9124e185821a85a30c6c10dc00100ba002c67784e90026074c71982d1191e0304015821b1c52126419185070a5e051c71a848325860bfc715421b991e03047198493043638aa249c48505a600ac02d806f1fc619343f68005185a3e5a10dc1f504360c1c717421b890a030429a8e1f0dc21adc10d42d180020174274800b03a60b44714831106471264831850685a30004719805d19de1e5c2428535018a0d2470f86db0df60e1c1aa830d03c73e5c16a41e1841e) (ReplayFast.packedGroup 6 0x1e42c9849b061a018c8d68ad109e6451a031c06900c605b20a1c3431ad5010618c833b061a09fc143846d014201a42c98837008246b456890e910ca45ec594821f028616ac43341439f4a4b7c1bf87cc80830284236827f067620dc2c98319061a01a4020917b028616ae1438865002609fc28090190456218c0b6c7f1110a3e9496f85ab0c01050e3cb907710450106050846d04fe0cec41b88450b26004c18c81430082099c12d8ff502da2184313885b0942408c1fa83d70fa6208a0a1c27f113e0284236883703821f440f984e9108a004c000823f0286180c28087550c4e0d7c21e826b0c3215943f885e50762196401a8f53179e3d320a1c8470a06050c135483787361424941875504151f3694485ab924e3fc4579433b850e11b4050833b1b9e0c6418682250936139c8a38593066a2b44279c5f306da1864314889883a313cc0e88b2915010cee18c830d08da0894273827f047e02840098593066a2b4444f85ab03a607cc450917b04ba096c11587cd0676140443147cd8762226c41b8d211d960f1c1a587cc8b5721142c9827f0bce142428390e30be6125c2d58619112a09aa360cb290d8122860f982251f2e0224540889f165245ea41bc22511362a046d283fd106d227e71390e891073ccc6b48f4f1bd63ddc4418f12913b18ec1fd4295852a34241a18e82876b3d341da8f529137196467583491c25226656891ad09ce48e42219005112f2b3c1fd489587ae408a449d05d201e1a82429c03d10a522468748f96806b00d401c8cda911f36ac1e18eec9113048c5c9488795022ca48ad4885963e43bc4ee488382761902440c921070a2baa26ec46f09b921fe350838a90fb26341c28c4a834b07b40d2487ba1564a1c974487983e613a400d446d850e11b243bc33f12b5215e3e1885690eb213c75f487394aa2bbc3ff8ade90e3084c579486f94d22d4c3ff8b2a90db29ac5aa82971659219e5348b53163e1b344ee48659caa2d42431c46b06d92186294820c8eab1d54106485d887a083242dc6290c4e1da42b348599a4200cc6d248579c261e5476548559a5a385c0f38ec290a700dc675446d84fe11b23fbc00115c11d562c987550fee21147fa912f138e1d540e08a430c2609aa236c0a100d211b4428cb37070a24aa427cd271b5604ec425484d9eba0f0c7ac47b1892e1ec20d2c1a5040d212e7658eb11dda19046d5408390361e547638ec91cc23b2c0418e8e9093027c539446388c62b0a423cdcf0a12255c27481f288eb11d45f3484580224082421c4e913d920fe05b8998907746c404f40a186320282418ca9117e6302c1588830907309d486288268f731ee46018117142120de6908e0d1d72023c76648359da63b941a18d2e9067121c347483195223ee460545cd8b9a20c471e834519e120c61a0834319f5173667a8e37069a3922262c5cd1f561312416c94706f62e6229dc39b0a85088e009822288e711cc29d412d884a04b21acc63506b1005600980148a33004c28c464580021e6219ec3710679117e29e845e8c8300ec32040d38066034a2f8c4370be11196000864486bf004c1af41c588ca0712220c0130881085e0008216901b17e4406482b807a44023e7c07700ea1f3a414c4fb09ea004c1c1409d80620272310c6330c41034615e80d08d1f0004347477b806a28a210cc0010431023e01c808e8c230af430841bd858e06f22bdc2ab0af51b4615886d0867f138c4ff422f82c608ba050c0a10b26496418a831b0142260c2c985430a3e14843bd877f0736089419f439b80020e6a19fcae10efa0de214ace791cee0cfc68240a18b260a5401f80a0904f13f40098477081212fa14ac29509ae150c1fc85930a3e1dfc27f83150bae0a1c8f6844d17de113439d87aa904b39e474386751b290a5627e84ff0b2601a4009831b062a0dcc2a1847b0a3e1dfc41291cb04b2373c13f8469052a1064411892b247611b2412c31b0a86148427e801308f60dcc2c9917b144a0a84118828a8443302c5f9822115210cee226873b0f99089619d82251dba0d0c69348238ee21eaa3e6c7cd1b5e3b3c3bb8e14904308cc013481f98820dec4c6481b9c1e38446fc8e130106380240cced31c1a094c6d24455849e0914711434f883610641e7844c85d30d3c1748454902b202c59847ab867a3d9c6b483431e9d0cf619e87aa902728bc55b8327189d1ade1db86b71ead203e0ca8f9e8467004c11982a2901b08ac14f480b964e2d0459e82c115f520262db8476854b00741524807801e45ea402cf9703e5200e7e283e48467072411982a08f531ea41354801a2a206da34fcf5b0d3e411c1d9473b95961cea3f7cb4f08911cee39d843108662b023d5c7ab0fdd1f5690d87d48f57400c3d5442789f6109c0be90cc8f97057c3e5463b8c7618aa1bac0e506e91ffe15882208ffb38847258e471c0a06fc71747fb8c9649a44f147f9972a279c8698b8e8d473afc74d8f291ce638bc79a86a31b911fde2fa91e68c3717cc31540ef822e4984077861b1f651fd671982531b991fce80e819a8fdf3d3c8018d528fdb1efc0cd41df99f6077c70341db83ce076c68b47eba206298a3f4c421086e299a2c3c5cd0b0d1f9e5fc8bf322162fd20eece9d1a8e077471847e58bfe1f4a1d3c027235a0e9a3f1c2cb219e47123e8cbe10fa233c23f0c1150f79))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0c7b649239ee23ddc1dc8f4e8993003455643b5914e13241da462f8c5e30023a1ca9b18461d0c5fd4455968a4adc5a342cd88aa0b32336c66d1626144c578491b92720ac44944919968e0ac4593491798162a441588bf2920336241288e5a91f333641a18dc68e3b0cbc38e445b892e13e422d889a90c3162430984b9094120967518f071e8606fc7a6433f867e006a3cacfc502911dae430891888ab115472c82411e351ba631286290c75053e0a791488c5f2ed454a8c130b0625a2279cc15176a2a5460989690c5e30021bfc37f09e51ab65688447022500d63aa8825006a1e543b58f508c1f1ab4307437f86fe3a22356c6ad1ca209446c142018dd2024c530820114ad1ba64968201124513c645b8d2a853713c414d86e9148513be5318b4720922c9a270c47d08350b2627082c88927124c27788f91aad1f9686789a91f2e2ca411487e491f72954049892091df112439e48b3996e32646d68cb08393431c0e488b291cf45242ff867091cb32c40608d3c91c700ec0188c82828f051c06280c718e9238668f8ebf0186328246fc09f10e522ce86388b281bb037490f48dd87e222c246dcad106d523661f7841091af030466148d596122c644ea8b3b022a1ef45b048b7916e297c048892a91a7249449c8327120d234670988cf99823b2a465c927127224dc475862d1195233648389390ffe24a2031c08900c522fe45f91849197008c948892491932cec52f87ff1649231e3ff8b02918b0f5c22644238f2e072c3f7429f8872108a005c9ad00160a7a461c9a70339165e2c48597070523060658a1b015a2be245fca8f0e6122f62ae83a8839307241c148bb96122c9452f92a5167522e659c877d173e2cca428c04d111902664288099012a245a428cab70122263216ec2dd10a122de04c8095120d22d630d8a80916742ec1c148b18c5612e42e047ad82061eb2457c4ab18c5144e28985dc915b09341218e2091570aa415b8c3e912b11ac1b347ab87aa113237cc89f1e461be409e8d3c8ec729b40588a5a81673d640598e568d67487c13e46ad849e1d8a307c60f1c5d0cf635986ac82270cf43d5889502250a560a1876b052922a67d5801a914f3d3c3ca8e4c914b34cc1248d56914730ec8418c5689931e5472583b91ca111fe7b88ea91ece06fc7894329865211fc17984c89143093c1208f0a829335ec0a4489f913e354c09f8cda913f050409d8dd69137184c3cd48998a56205a44ac34d123522467ca902e910b0f9c8fd48679b463b141258eac90c736ac1288eec8d6f3afc1268e128d3f0c341f940798c3e05f2020c041007e269c03c43b38d3e0ecc1e186b690b32c6c5a191d314c503c60788b06852f28744da8297141d1cb64d789cf13a64a944ef46f99afa3c0c6e246ed80022b6a299c0011e051326194833080830c64020448d9b621cb475a43c18956398a175c24d048e3ab2064ce0b1e063ae2050c4a905d61b62020c315008101862fd8b4c80830c6c2c9804123961234186800109920324050853315a246b41aa906521d201841e08f511e7a38e46a78e7917be47ca1e0d1ad06aa139c1e08e4f19ee390c6fe8485006e0d348ec8e4d000a48e437c86d90d660b7a1e0d1ad06aa0d6c781868b000a1bb442c834d0782337242cce8523b23d8a376d1ad06aa139c91c86f91b2647646ee87771ec914ce24680c90142370c186859321d246b2246c4c901420c3476a8ecb0082472c709848d0192139c2c98335066e0d5483290e91b56018473291d90dda1a5429992b4909b3e944ee41a59bb2069442644c98992218a030c061023a42044aa861b1e2d13ae4cb8556865313ac194481d958e0e1448b467b9faa184c919466d924a0e14589453383a60b2c04f4325864a21aa206c0ed02490c9620685e885df369c76d82511d7504e642c803b006e335a088ca3318ba0c9c55e40f1962e1ffc52c40c98082472c186836910ce0c54050831b027200040208069110a1f440a1811101920c543e8800105de03c43d542ef885e3c0c089cd4f068a3d0a078c533062a1f442438845061a0004034867b006a05ac345800501e223ac4eb80af017626ba078d0d1215603c408b81131e060bbc79e40c9926a277459f80af064a0494336850d0192024c534432593ba03c41268f031e4104462438155000205a44928b131616273c40e868b0c6e14c486890ab216a00e40888113064a18e2442c867014201a444289d5166e18dc86890ab01e2045c5ea8b30910b010458448579316263c1bd8c428993028416ec38106fe24d209cc8670082472c18a8ecb1a4e00dc7758485044a0b7436d863f0db21af41868ed50952010442b81390516170c26441399c2609b444281391cc922167fa82751b56091c7584867861a0da43be486381422142430c245049e388242dc4872351050e7a881431ed115c62b88e16908f1f0c41b45a58b4a255a41bcecb1c263bb43bb8daa9047276c4e9875b13a11f4e009839081bf037c32e47cd962624941098af08eab360c72886751c71180627987b88bcb36ac1298eec8b572f5c4ad45719b62094c77b44f3980e0e144b2437586ea15c2236c8910595010618a8040806b00f401a433b9cee39f41a28d04834b37646f983c11ef505b67998d69027637aa031c58f110d0106143827f0082373c19d89830142069418c88650086) (ReplayFast.packedGroup 6 0x12dc08646118dd20fcc46c861b116910461c58371006a1404301801303a60a1c142827f08220ec41fa86110c52143c313846b171227042a2841d078e18f412c8f7d08a21c5c3a7874710ca2ce45678a468e8f08fc4938747136e16b443885dc8e8f18d42e585c9090616043a287470cca1b7c34a8025235e35fc6788e3b236e38a2493c63511d6008c4934611806a0a1c142827f08220c1c11f837111160c7c08181f32022096425b89a10c221a9e0c2821a8c230ec4301841d200a0f1c2d486110815191604983508c23191422887170e261d3c38686110b92219459c8acf1a5d172631a85c88c2315242a5854d080e34d459a809314cd102e20586448b072f4c6298c55185602b4308440b881629ac5a88b390b062c02205c4510c6a1c5c38987150e9e1c3437985cb0b92120c2c087450dbe267c52f8b35164a1a9c205499f85d20d4401b80248c8b24cc49b8907125217ac31a812c896f066c0cc84bb002e186c5684103911619140818a8088230e2c27c850100260c1c1fd86e907e612dc445861b082222d600e8ad0896f1404009846b171212dc2b2899e8c8b22d44454035806a07bc82e8207071645ac18e8ad3112100d600981d3006a0ec4578831d07ea2be4191902f041a081c5c4889903da0f5c02a88370c1e191257cd05d1f2a0bcc0e18c47173a1282578c38b0a560c1c3aa89a18c36040e22181848203192c02ec961259a23c201ac05d09f21404009810902020c740818323006a07b410582070c4e40bc54d89a0806b0c74280801303a607cc7cb860f15a60fec44885c310ba151401a4ad385ee017c4cb4103942e14ac17984d507f5040627c850100260e2c29583070eaa186c2e886e907f501760e0801303a608fc142827f00ba0ec4080838b06460c741fa8103016e08340f6889912ba0154322c32d0c89040682e90db03da3e2c3aa810108861ea202ec27f050a0a1c27c850100262b4c1c5831d02060fec106820707da2e247cb805c95a7436c2958f8b0eaa0fec374861a959f29ac0498936959b32240608ce095971cdc0608492949f347c75c83431d7921a64348f26943b1b543a442db82760b6a461cf171185281e0e890bc9123224418e487f9f2e081a3aad05d15021a82269c4d3076e281a1b7c95d065b293c50e42958ee20b320cbc30710fd00d67be8755052a00d2081c501243a40bc4d48fdd13410406280816104b6040c08083d7079a2e240c2836f11c22a041968027032e0742322ca1d12ba19147278beb1c71161e78b858722dd248e2eb916e8fe31fc43ed8922958f462c11f804704b6021c3b4927507621ff20a7c26b029e17a24d4c6130b1626a22d2c27522bd0bae12182eb1c11131623a8f17098a1692275c4eb0b452b161278f031da526fe4df8968958728648ac8bec958327dc8ac8bae8e03352c63a8d491a7a340c24180310e012aee2e68f031e823e8c6614ab7a2a20c72556ce190c3a3b4a552c5ef17120e9c2234a9da2ae081a03ecd1f1d723afc1a4807c9537068c7ee4a8f809a2aaa542ca851b76094478a4a85848609146f643238646215a541c079134129ee8e0825110692386250817d0acd01f6470807c94a30d1c06c8a5e949f030437d4a4799d63c0c69048af9d86328475c88af1cbd062e0c581b6911743641c5486390c63afa1a3c34720da3ba21a3c88b1a420d1c69346498c92468a04ec25f04f901f60e98d1f1d8632847468eb900fa121404e4a459e06384a520ce150c3a3b3a517cfff21bd28a654b809312d5246e50d891b012629b2262c4c521bd286e15b8a1a826716b40994a23849e3c0c7ae490b94be0adc59d4811921638a238ec9d3102238cc6fd8e29191e468c324871c902331dc4c08810944301fc04e4a1d9922196465f4a1b855629724c7cac105562ac2387c70f1a62263c1a1886904923bea3cac79507c9282e6e98f031b0527464e889c8940b0adc1548c3c93f7262c4fd87d6940339247038e23037e394a4ffc6350c6218dc63349d195ae445456649178b9a31dc4e84221922e08824fdc9f913f638e41a68cf693f73c0c1278f5286970d2c1a38cf0902305ac781868b1e4a39c44088cb093f33d3c7818e4c93db183c8f0876a93d33f9445349e59712265c179836c91433c0c450898e93b70aa461c49d7884a28c4628911518ad228678188a093a733bc7818d3c93a317344c08f0302d60cec0a2868b0956001435e91d921ba32ea4e3cf87166d27061e6825b0acd1cf639e826a9237246c48349bf9e6e372c1dd8f22936f1e3461b85af18c926b678185cc8b773e6c8e242f985f216ea4d4d01d09411dde43488f90eee1c3a48acf11068634ea434c8691a951dae3b5891492ff1404802863d13251ff64bf87fd1e0620924d0c3f107da0bdc2b384a0933f185427c8501060e0e2c1fd844713421ba42b3899e934314041d083ef133f128423584be933b48cc39f499b883e17344b4824d1e06375a4cbc0130a0226560be8618931f38a477c82491e4d086e00985010435262e7908f031c5d086e30c86270435261e1f983070d5a0ed24c0c32f0916121c7ae497f9c5e1964790497b9c6a187479340798c4e01e2059c92d016525a67188f031e4525666668cad196a327c0df8cc892ab3c247528f55037e3d1a49aca95086e3002338d0cf0ce20a72219c42f08662a42496cf591ae6)) (q (ReplayFast.packedGroup 6 0x113411084f30c961d0c179842f10d6084c07a8ac083c30e2c1b884750382417486d8237037207b40c181e08653343417ac8f3120623d40ba890485e7192c2de8973016225820f0c1090292078212bc289050a0e2c01a847504ae189c29581eb06c2126c1fd84110fde006435d857684af0a041c580351e2e095c0f881ef036e41744d381a084af00d478b8281051211d42e0828504ae074416dc49b1f56140a14cc1ed0936004c326829d046608e20e8c4751e2e06dc0f981a11116022400c823903a10a5e668825104963bfa12bc0351e2e0a0414484750b820a141c583710382417486d8237037207b40e181831116040e08181e1059a052407289ff21d635dc2fd8115184e30d49528aa683c308843258635052e02d4966843517e1040e62d862a816b113c14b8713259a1b3c5f88a8d05322f8a01ac4f9006a040c18e82e7016a12d412b8b890a5a0bd41b281e105b6415417981f105ba183c30842f3820602d45c48035063a13e412b82e7096a140400989930a5a0bd41b281e10eda0b6c82a841d0c4e143c31482f305060fe4223841b13de406416e859085e70fec1458b9d04fa08c416e840c85b72e2420e84f90a02004c4c98629050e0fec1e3897f04b20b7441e41e197121074314850100260a14140828900da104482a83fb03e207b40b983b1078e022c112901100fa2384013821f019e0b6c1bf90e10ea218d438b81e10ada0e144ed42db9dda36ac6938ecb04a20b6a05ac103063a00d427c8501002602d44cc80790652102c145836307f2174426a81d703e22f0c802861b05e617d420f83230fa9102e141845d0f3609f41fd90050bea17bc8f0875f07c90d8e009828b07f2174426a81d70212401430d846f05e617d420f82370646220a194c0130a0213e4081831d006a02d44cc807903a609fc19481f103de462c8088a4305ba0d76563826a80f301e431d432984fe040c01a80b5050e0fec4d08363065243841c083850b06297a194c363050e0fec4d0831d0a020d7429281850bd617bc194811314be275c09e813f1a850d761fd83b1047e1404301801303a6107430a900507ae0f1c22884b9116216a438b81c90a8a43143e4840b0e9e07b418f8147109e209443286350b92172c24185810e8a1b7c3a4835d18f50d8e14383fb13420c7431e82dd06c518f62808525030a17bc194811312550d8e1fd82e7083a18541eb88b1218a1f240f6836310ca213c03e436388a21c5c3828747223624c205ac103063a00d42808013050a0a041449151036e07c40f6901114a62a0c1fd89a1016a265c30c82f301fe0c8c0898363028e14e454280e50bd6275c4dd8abf222a2ae22f5cee91ad203046654539980e2ec4235c2130a250d8e47b89650e82264205ac31d002645442808a830c06107480290550b520c7417380b506fe438431a87510e2e07841c08385157a314c9388a3283c31b2438285eb2236423c4be40b587f60ec418e82e708a21c5c38987050d921c341b180b5150a051e0a3807c816b114438c87390e261bd4325863503c211ac6068bbb016a301a235d2170a722eca0f0c35506d60c7c0f043638bd60d8c542882311fa3c846a1834313210d8e325911b12d5040e01a84f90a02004c1b8838b020602340f881ef134e40441b1850f0c4e11ac293836117121074208863d07ea2e741fc883d0c22191445a88a314d22d944ee46458c8a24da41ec4510e321ce438b850f04fe1e2c41e8f8710ca18d47c38fa50a72008c579478b924e24da31ed18b24ea111c20d89ef04d60524308441185021e2a1b1c103006a0d8c4d08fcf11150d8e27c8501060e12da081c38b06e200d42808013082218f41d883f5020618a4287846b0a4e0d845c48b9d083a0f5c1e383f911c2087c1b1828b04621036308840d116b21947c38b50881b114438c87390e2e19ac32288a3116a103453480ed23821f5a206ca6916ca030420648b58c6a26944c448a38c6a114438c87391f0e14e47d28af714ae024c5b24645926624c4483811f12510d8e1c5836306aa0dc4140806d0272143c7c38451136e1c5c364874f080e0bbc3228c37249a3192322c6350b96172424191850e561cbc00286df234e0b7c65144078c962fb43278a18820718f41fa8411080e2684280888b02062b440f9800f02fd101e14482810c7a26841d88411006a180c183888b02060c7c0f99011034607fc2d48185083a0d661b884510e2e1c4c38a87190d921d3c367870d0de61ce420388fd06b240d432288a286b318d42e4899f252222d41ac911501da09445548fc9154122d645a8c30933f18d44c4899f0a72269652589c5023e289a4cfc9fd0c8a26ca4c4ca490a72280a47ec5eb0e82269484189888e834a444be9271121d17ae47988fd1792303a203c38b06aa0dc432581e10c6a17aa0ffd00504350786325863508ae1c6439c87150de61c4c38687170e9e1c142e485cb090607fc358858103c2152429c8407177107fe32586350e821d1400286df133e1ee450881ff180517ae4b6896512c617ac21089ea916b14e45e24823a522446c4be474791e6424447e463d88220e2c1b8803509f214040098307096e189c235852706c22e2420e8447083627bc1d0901907f60a0c14485918c22114438b866b0d92208c97581210b222dc2308c7cd0cd912de009888b0c220fec141828909aa) (ReplayFast.packedGroup 6 0x7dc0de4577950a372479a824b1df915ce88d9091141915b618e81b71122041a2b5cb0d124a2c5c853843119a115464558ad705562aca29cca4105ea330c30e8c928a6727fc2fd85511aed14b64928929125e15ec49c445587f611541f683b3123113ce4d790d314c912de5668dae88d7296c96689ae88ab1d8c531444f87620cb2215c22b22f50fc65aa843914d50dbe3ed87ea86cb232c2058cd10ae6277c8ac8b2286c71154531435985560aa44e8434b9cde091474542fb853a0be60a480f085b7434c875426f97c64b3450740b58c96113c05a87170e260a3c36486cf04de16e48878a8c845f306c5fb87ff152d0786306814c83b3060c0ec4035802600d40f0822f12ae1314274825d0de108be00986132032156c12e84a12022407425c81ed03de175c7d08067036e014c117828a83c300d424b801303a607844ab84c5228e07ac274823f04ca097414285870762222c1e582dd0ff9078601a801303a6185c30981e1063a218425c85d707f6128417883ed0b160c8c7cd8fa1083e37ac7a78f710f1e0eec2f581f113f1078601a86130c2e13e430184970ad2004c1b8838b0bae0c1c05b846f0a4e407425f82f910ba226c25b888b0b520ec42cd83dd07960c7c7cd8fcf03c20a641b8829506b2275c21280ed14610a6655c8189157d0a5629c896483c3185c30181e101b20dc41ac87930842144c54341e18ad2180c0f0829905290b5630b8bcb19c2090c69b4299886e0d6214ac371052a0d643c9842104262a1a14ac91d0e8223a20f0c3710c9606241ac8a970856305a05bc4f90942165c030c5590aaa1b0a01ac035016e126c2818061063a0a5405b81e1006a018418e849b03d6451c78b829904fe05fc006836b05f90a6624d81eb0a0613940eb84751161078601a80b709360184281831d03c20a561f88faa83c300d423a80b709360a040f580610a0613940eb88b1063906364b28c0704262ec2081ca05131d02de030831d006a074c08181c1020e0b7414c81c105ba074c05b827f050618441fd860f076203945e1905513f502de05b828b0c220fe4084860e820f0a04400410380c20c7401a81d302060a040c683f505e20fb41918106831b040c141806107f60ec4140827f006a11d40e9829505ba07840c681ef040d0a56081828300c20fec1d8828104fe0c7401a847503a620fc0f781e185ba07844f6836e8207018418e803508ea074c08182dd052a02dc14cc3f505e20fb4083c44d0fe2041a14ac9ed01e102de0e9823f050e232c1fd83b112ba0cb40f780b703a3219431a82da8207018418e803503a60a1414481b722a2040c1fa8a1707da0c8c0ddc109089a0ecc083c73b13f1040e18e915100ca060c23a82371e2e17044488899016e02240dc81ef07f60ec40e9810306fe05244509055059a0d2c08881bb0a6a041c5238141131d06ee7128e33048a396a030c03506ca06ec13f81d1071600d423a8f1700c2070414a82f107ea467433881ef053216fc17d822f0212014a14cc275033a2ca433c429580c207040dd828304fe07441c58355006a11d478b82990c220c1c1fd829514760b540f78bc3219e23ba16ac3b104da074c0f9871d038e08bc4858053118a0f3448b911315a10a5659486c105290a66141827f04ea067459486c100321aec16a4061837609fc0e8838b06e200d403090db031b21bc1b1846b03c101860e880351e2e01840ce88c3002e45ea030c1bb04f209d401a81d1050609fc1c5801320ba14ac0c681ef0386018417883f5233a1d5408483a30f1101861c5905d037214ac1b8830711160fec3aa8061081e18aa030c0e5118a1cb445d886d0c6a018421a82cd05321b44583440b859a0bd419441e191a61cb20ddc1d1006a11d478b81e103760d9624d914703d6222a1b1caf5118e295a0ddc3f705160fd41f3830706e20d8c0e0819b119608fc22689ff0e9a115c16d8e151dae329c7798ecf1cce1c5c3b28753227606ec265436387ea0e2c1b284c90732067c845836283c307441c5803508ea3c5c0e981e105160fe42e88fab089a0424281849b081605247e2823704720ecc889801d2316204c568899a88172c3443583b30f9a405c3c890da83c3078420581ed09ab096414e440b850e0dc40e880351e2e07840e0819b11960fec18389ff05b6102c0f7829d219e096c25ac4490e79102e00981f3038e102c13580530452019c013440d94ae024c57b440b81ca231412d8a070fad0b6e43282db0046213216dc871163d078614380351e2e11d42e081d10716078416d8364875b327c0608d16870f39f47458e6f1b3239d4320436584d608f400e80192316067c1b1d0db22f5078614383fb076207441c58371006a231413181e1047e074c82e81b903de0d8c464886d086a18d44ef802316450d8e465832905ea385432c8ece85eb030417a43299986196464942f599f614cc6a9429993a229948e889ae84af092c01284891cda3c0436a8ca883c3039413188cb0fae21bc4ff8a130e321ce46438b01139a445457e41d187160dc401a84751e2e074c14282810512095c17883f503c2113408482f5053206dc0d080170032269c11c81d11652052431483ad130e13ca17ac475046e0dc478b8013089a0424179814903e2126c0d19147070e107c17a8297852e33446e582451b7d0bd63c782f5065236642b58dde85e7))) (q (q (ReplayFast.packedGroup 6 0x39442418e4e83ff37b46c18bcf1bd107f60fe816919ee00cc6c141fd82ce38bc67b8d831c961f0472841c39eee3dc45e78e4c819b0e9c06641bb83763dc41de8dea826717ac09940c3994e030c69541bb9bda3dcc1db8f76831b096c555416f82a20dac1918eed1d623b747738e91048a06fa0a8c2ff03f9050e22981a08223068c2574105994a384c76a84031dd5037e5458062811f061425f88e080c7006c03181b5008102260098475228e01d644a832280d326041978e41090638fa031c07500c6138c4ab801b0082006c0d7806900c60a2403681d3011201d419f828505020c6441b847506fe0dd47e28239046e0074047408980d2018c144806d050a006c03b81af0c4e01d40e9810901be04141d8831920aa105c00e918b15a208943b881fe80d3006c020801b00d201d403181af03520a24142828102860c640e0852b0c4e074c23a918b10fe08dc08883b107ea0c8c6de87af022627a404480e51e19044603a806305020a140e08475046e14ac00d81a910fe050c8c581af05120c64084811102260c8c7868220824b383c7818ec682230fec22283a312bd02264fc89c3024a19ac38b92890a65018e044801b008201d423a833f03a60e94031867305023f1411c8237003a0704047d18b08ea437c02081af063205441d883e508920ff40b7837f011e04440c6853501922ab456282511af106360c687f512f506365118900811f023c4e98811069237141298f26811f06340dd8f571bb6355c0478e4083773c0c1a48cfe831b09441278cd3069235fa0b7c3f5076201040d7831900d20d1425884c482a311340dd83b3222610fa031c07508ea0e9486f801b008206a40d78319067e01a40e980630292192c140837f0c6a0d1410682f3031a02ee1bf816f0c96070c7c681510175018e03a8475074a437c00d8041035206bc19f820d00c612be5e181f280c7006c02081a9035e0c640e981ef00c60d9c19183450ed6063482a8112874b006c1adc2850081053e1d8814e84833b447818e1683ff38543698ece838726d49438a8c82df4a1c4b041438f9e070c103410d849e09043e340b7821a1f4a03ac0750113006c144804080eb006c0ff833f03a60c6402081a900ea02240f7845f040e0da403683230689022619f81ff0036010403a8077035e0c64313850103a6022400d8041035e0cfc0ff81f3050a01dc0d48319002618a4280806903a610f486d852903860d6c1918f97016e1f3c1fd8b89095e033c1d884b11416262c37d87b90fa2050c243816e811301b41a283230a4e07cc044836886b7081c1d281c30f9d07fe19f801b03a60c640ff834506da0c8a1a2c041035206bc7658e651daa384c1a2835b07621a2c44283fa83ff006c02081a9035e0c64009833f09f214040e98285050201e41fd836d07620c8c26e81ef22d62f0c8c590111486165c3fe83cb078e07fa26ec1d300360cfc18c804106da0c8c0d780130352140427c807907f60ec44c5820d050a01a40f98f97098a12c408989f903fe15a47d083a7053107fe0c281fe898b180437d82f30c9643b451444af8a021da431188e088bf004c8c584ae880b044c54081f2868b06bc522433f861a006a155c5fb055626e49488aa0865b1f7c3f542f3943223c410989f6849320647c2840482e305c40db41c9853a0a8c2fc8238838b3c0c4524175998a092465540539a660d1478240359dda3b2c2d88ee68037014c01a832d08be07240298035002607bc0f884c1003611d48c5833f1786131414081ab04720714378814906fe05d41fa82f282eb27fc32584dd02ea284c3a1445f80a6117c01a429f91d624e44928907126603b414f8631056e435a26ec7170e9e18843c685ca824f049c0bac973121a1ffc4b14127824e172448f890f02ea2442258c3d520aa183a250c2f10645078e0f1864a88bf0a1419f444f8b4e08da1aec23104f9020e041881b0c3a20620e4c053006a17640e48bd8865b173c45441c9806a06c443c8053806a123c0e9805303e207bc8c590110bb2072433d8fbf0e7e43e42589005062e279419182350516487c8864235a31609fc521835c839317640f79011231607c4260828505022f0c11a80ff0292185c0e440ff86fe192c31a84570e2e18843a7823b17d9014e01a848f0982074c029867b0bb21cfc87c84dd096248cc18b861b200a279419180ff0226297c196853718de033444f83a71ece17ac6b48fe714410e9e09f814119b90cb607f8113064617d40e9832d13da27a2196c323047e229c20f83f51171014e01a828505020a240d581b100a6072600984d1061602dc4cb405383e6004c27c848f03a6107430b86152466128482a83170616014c033832d01120da4191845f0c1e20dc31d81c90aba192c1fd841b089e04ca044c01322b60224410432d80a607cc00981d30382083486d81c306460e9c552860f106e0ec4325832d026518f675f8eed049e384a21fc6ad10f90a4658b8a59161a10fc4e792970c96296458b8b070c5a0a42306ccc50182355a099c96112ce258c4b78965026625b22fdc9c925222aba2f7c907126e20bc49245c9a56e268c93889048b7f296c5318a6d0fc226ba2dec8d311d516e61e28eca8b2316444b54597941622b44c54591a1a623c22c3c29d145e200a2c1ca8d259a26d22bdcdeb0bd61e3a219c4331269049e0938902837b) (ReplayFast.packedGroup 6 0x3fc0a788fb148d05be6608cea82a30a6c31541338f0e0d1205dc0bb0689048e0918888820b185446e900481771f1475f4073850a012e0058073009616ac14585090212419435d801308c605bc2f3905507ea06143c080bb23c209f4099819c8097002c284807301ca054408482810026118c0b7905507ea2e240c289a11f56256c025820d041606a4540888b1121012e1bf804b07460004082416f89320f844ca4151801601cc8e385e70a12042482a8b890f0226840a883190cba27b400e88db064505460058073238e41542848781050206147d5895b02120fd435d8a8b08c602ec0db81a10267224c1838c0881ff2d6c2898b9281770e2c7f940a194b22b6c1568b06811f386476281e71a5d01ce047800b00e641ec052850901761bb41bf8adb013e46c424c80a1051503d645b8d26817705240a8828b04da09d486d928305ba183c1fd830707ce0bbc26580a783fa39aa047c07300161424145808f06fe1bb483d80a515b6027c8d88499014319b407f8275041a2c24589850f08c9023e00583b100e616ac83d80a502920a2c20182750a0e120424c815106aa010486d8f7d05ba4a0c30788190ae20c1c16f82ef0db200148ec91a7192d01ce0058073014e023c24d91b10502068c10380a0811f029c039864b0016142405284630bce0dfc14080a10176088c000808e8177278c5b78b6b16ce1a64176408f8c6a0dfc047845701fe1c5c10f823901c21b242f48a150c9e2fa2050c37f0c9618bc14a842f014202ec00082f30d32041205dc1330a2603d2053c00b08c6179c0dd800b0a12118c00980a7093205f423040a7801601cc140864b014e02ec000839b13c62dd45b381d9041902ee1fa800b0a1201cc14080a706fe029423185e70b82023c05d80ffa03221d480781968177192c31a84570e2e1b2410f823901c2101c1f285dd0a1e4012047c09f20ba023a053c37f0c9618d414a845701421c6439c804b000224f46438b5680970fd4325863506fe0a5422b80ff009605bc05d80a10e2e4b3480485130e0a1bbc8488bb6814325bc5dd822716e901ce005850908c6179c009819500e6126c283817d09ce3eac30c82810b82111c1f784e080e7065400580a508c6179c2848149050208e411b8fc5002200743c09011205646c427481cd0902123c0fa8447014e06b47cb858f0c360d540c181a90b823df41f38a1705e20dc4050800103860cf439b849315961dec039894f127e4aa448441c3800205345bf92cd1745028640c85710bd20bbc05082de832b002c23185e7032a06ee24d85071f560a0483441958016142423185e702920a0411c8237003a17d480884e9039a0fd42e0862b0a5605461c5833e82973a04165412382460e044a6414383b60772086c70f021a1732099cac102962b0a082c9e322b22d9a06fcb8322b227ca047cb7520122db2044c3211d7d012e50c851313ed006e22887150de610fc1a8400b8112002c0258ffd2396006a025c08f001607b40f8808900c6096416e9029053a010424d8503061e09541e48ac90892233446487e90bd5002e044808f08ea002c031849916c6140c0f584e509d207cc8c589a70096114c0a8836b05460c8c4f686108017023c23a801300c6037c13f849904d6140c27284e903e6462c4d3804b001608f2044c06301be023c142828109322d8c78b847503d6140c27284e9020a0a740a181af03e240a4187830104aa0f240448367159215dc0994143811e018c24c850309d211d478b8281050a1394082829d03d62d8c06f81d3002607cc0a4918b134e012c1bf814302a2009c35182cf069e0e8c22487e71d520a3c789416f975e144c5f64105847208cc11b40eb9ab635cc67d874b18f9023e047806301d63ff490581b104aa0c0435340eb81d60b74075808f01be004c0318105061e0c04189860f0c22126427c845d02de40141e9843d07f648fc223416f932e065410d416785fe0e2c3aa852b0c350416075808f051503ae04780df00c60a04082837106fe0c8c07581491f8a0c041a483d3112e0db2082c281011e13e406f801300c6126418783150626183c0db8105162a10cc17283fb03e615ec00686e90c2a401410286a8820b183c30183b107a60f247cd83a3038637ac0168cca811f09fc142823f01be018c08280eb02ce07c40f68259011e40a20b3c61904fe0a14031826b209621140b340eb86e22794191408f87920ec45c4820b030a186c009849903a60c3c180831313ca023c8e2818301d605bc432847f074e11aa0b3c99708de06145c4861b0c321e0411f84f90c0612640e9826b073a412c8a482e5019e00748c5830f06260ec419b8f7d13ca0c8c0dd81c3074e059a082c27f050a13e406f801300c612640e98615133a12c442f83cf04d644cc1d589ef07ce18ec25c85290a4e0e2c191810503a21e2a258c4f90026018c24c83d306020fec37483f2895f11443c587150de60d4c21fc093081a144c534422d8026007400c822d231608a4373885d22f504ce191864b0ee204ca0ddc60f1e6203ac0dd83b71b910e76008804f0739100e13b8faa87470e8c7f243a59eee39347428f331eea332c241824f0ea50e8e210843715310da68448df486930c041b4433f8646183a0ffcebf10c607fc54f432f911e3ba20ffceed0c123ba20fecd8d04a637e20b3c1ff01fa198c348816703fa)) (q (ReplayFast.packedGroup 6 0x4440f883cd07ae039426c83f5076213dc02581d300260e2404e80f52002097c14e8335073e049c0c8877119a2077475982451d8107761d681dd01d703ac65a41dd8aa20d2c1ac857503ee2f320c8c2210ee242f46688959125a0654060848303ca342a04ec4f709fa117404e409780fa070c26c83f5036e025c18e90b9205d025e0e184d9036e060c03e811103de0f341eb80e507ea0ec402581d300260dc429f83891f2e03d404b841503221a5c0d2c2cd021a17da0c8c64b03c6160c2f883290a720bd485e418b881642f429c416986ee1aca03ec191038613f403e818b02fe003c0259029205a1134084804100260fec0d08543063a147c3bf83ed02d2044c1d988128323070c2a0853f06e2012c03e818b03da40b42268109002613f427b828b08ba01041838839053a05a4296873b052d062e025807d0386004c145818b089a042402084fd07f606842a1847b032214841728301001a1db44d541a1899e0c2c29e880883230c741f683b306c62c320c5c1c30a8214fc025807d0212004c27e84f70516117402083fb060e467441c8149031607bc3388290831705240b4c44d023103362a18521020d025e0db853f09ee13f40c8818b0f3619348bd407d8386136427e809720ea40a4009804b03da068c0b4831d06e634e40f883fb05ee0fb423b856703ba150c6a8844d00fa0a8c1a38103019905a627b84fd0a7e0c1c1fd86e90b6e209a04bc1c309b2012c0e98013012e34e40b4831503520c344138d3907f6150c28f8d51089a0fcc1d0873b238a042c52041698026012c0e1809709b213f41fd816905ca00342a18521082105a626c81b706e634e40d0831d08ee0fb42b390630f45025e26c84f709fa14bc0e983710a7e0c3c183831900d20fec0db86e90306079c084844d07e616dc04b84770292128c10d81e1034a131c398869502d2081a0f3c1911011072689b869e8387012c00541198ad6192a075c0c11a8d012e1fc804b09fe018c144830f20524774141828707ee0b743078b13161a2c3c4e78a59160a0464343404b8b86074c0098289044613f427b84d70082012c58a902905ca0c3c18081f3001e11ec1b9854308de1de428f84ed03861df4222832d03cd012e144822309ee13f426b8041050e0a0c02581ed02fe419c006800f0022415c0e480eb0f42150a075c01309ae1134084847907ee14fc1c483070f4a12fc19a83b30e66202c46a404b8446135c226828702120a0c144804101d6150c28f83af0efa269c02540eb850e088c27b84fd0026135c0848283051211e41fb853f060e18ac07581ef231607242f082f881d7113402085c303a6089c39d80eb11aa16f40498a62844f04241d988e7117a05242a780f084470a240318b15050e3ff442181f28437086c60084311815086e21784351829081e3718d868097012c2df8a5883fb254c4b689630dee259a0f4c4970b460e3c27583fb0ab207a2004c651001201c20f5c8f91b89079e7b18ccb1c9a1d2c7ba41d189ea07420f2c0311439077e4d3845e82bf057c4d441dd84b62a3a0b0c16103c9076e2b482d883b3057c3f641d182be0faa0e1c5ff0ee900860008020837700c4130402380462bb20d6c48f09a20e0a082cb79020a27d20bec17d1c190686268831d097a06da0cecab7036d008e56e80231395065e465836f0bd5008e31a80228287050c0ef81dc832b235c6a9408f8002023a0c2ce1311fe3b2a0b6c00102da23fc0beceb903ce34820b6ce0b1c1a386470a8e090c120efc2a682d8829f0aa456f4105975a4a445c240f5801e47da066c0d910d62a52063c0d910ce0aac2a8407382923f142f4814d103a03b46d98da3049e35e202fca9721a626d2025c0cd02d900d6000926b16e9006e06380c518f9002e00d8a8b001601cc2d5885101ea012c284803507f602941cc9023063a05040c2805f029e0de43c091e680bf179c5459023063a44e40528851047e017c089810480bf2a2c811805f063904161da8b8c806b006c545800b00e6214407a804b0a120f341eb80a51712041408987f702fa08fc284860300690416025800b0a12006c1eb85250bb62e244d08781014a01cc428831f201e027c0918104830b12841fd4035806a384a0bec36b0645053e2f39139014a0f5c8ff839907f6050484c82f123ce0c8c1bc414187320fec17891ac81eb0c1c0058073003621441c580a50a120dc4025825b203203d48579283013e2b642898aea825b05042108a78820b2bac52a8ae90c6e04b207fc14d16361ed45a240f58eaa2ca4449401b801601cc2d5804b08c6179c28480130036126c7bc89830a0e2d7c0be84e711160c7413f81050c31006e005804b08c6179c2848013003612648d8817d04fe18641e9902b174e0e7200dc04b001601cc2d5801b04fe0104052831d1f160b7404c92830736083204cc0f5106d006e025826b001601cc11f84630bce14241b88319060e0e2c07f827f014a006c1fd814f0a561d5486d88930d42060c11488d9013200040e18acb12410266052832515ca02640b78d20829f002c28485e708c6012c039826b06e20e2c07f827f0036029494190af05961e04445841d0a1e271c2ee84af238220d41e28b428037029411f83b107ea17040a8850f07362e24295841d138e1e2c00d84af068605ba07fc38b06e2012c005807304fe029482e809f2506) (ReplayFast.packedGroup 6 0x120c263803b23dd009e46488cd205a419c1fa83b10a5e004c20e8255078e112415a80e30a860dc41c483070026114438b87130e321b24355850d02020c7c270841b0116128c312802700fa01540c180ff0186033c073886911ca024c0388c7482031c5437987130dea0d4420680932192298207fc4510e2a1bcc38b86c903061d5c0cd80550946033c049835306a2039c31a80ff00e21a6c43d80ad139901c62448031004a1b8436d86530c7e01c426392cd173e2c7207fcd3b1ae206fc68d40e7964209cc5a540cf88d629aa061c2011181006e8148263089a233403d873b003613ba03dc7db00f5021e13f803680f721ac66884b7078a0652033c0370386004c0438067099e14f43e4847680cf030c1fa8037010e09ac0e184fd0026019c11584090a860e2418780fe80cf040c06183b1006e021c135823f038613f40e9801304fe452406783d305c60c0418791bd0a860dcc23d85210f3a105c3f991c500ce23243be80270fd2332c0808f671bd639341d2807b0cb6039c163802d0999033e0e180c307ea00dc043826b09fa004c0678543012e11ec2908017134e10aa067c1c3018600dc043827f0f5211241fe806904d6452408183b109fa14bc02581d300260dc429f830714864314067801d231608b423b81f31efa45ec31284bf037207d40c188cd119221b42358093148e1a3c10b8cf919fe1abc37f8bbc82070a1401b41019eea37ac7b88e4d1eee120c3db40ff8fca12d2061c037010e09ac0e184f709fa012c0e98013050a09fc1fd86e9020208ac2b280c301fd040627e84f70dd211dc20482f70c76239c1f940ff87f611348a483f307661cec4b48455168903c647b8991259a25da061c30107e5021e01b81c309ee13f402581d300260394545828504b6231406183f5079a11a404384cf0a820c2c1bb8477237a3f3407881ef0efa08d2078c4050fad021e01b81c304b613f40098469076209fc14280e5047e012c0e985430712021c0e0829d038e2ca444381ef0f5a01543eb87e901e1021e03481d301fe07bc4d380870eae105446487e9065225a44aa8f031c2a37fc0f28e5681ff074c0f98f97082a233446487e90315030e0e1803704fe0a1427e804b002613241fd81a101860704512819908ee102430f40c3838600dc1cc908b03e606e4009804b07f60684462825b04fe0a1454580e509ee074c8bd8521041a030c2a1818306e203fc46487db10da0d9485e40f180d20ca40c5917d0f3238f2061c399028246f419a4083a17a290203ec62b097e11f201bc07d038613f40258013006e0a2c04180c307b63ff41808313079246f42a1847b08d208c4078877d0c1d030e0418013038613f427b807d006e012c145845d00820fd406181ef134e462c833809720fa14f40b440c389fa13dc22e804107ea030c06e84cf0a7a3ebc23b847d089215ba06ec31d0a8611ec04b8521001a005c032817f06ba45ea061c04107ea13dc27e83d71fa603d435d8097099e0c2c29e83771f5e11f48de80dd067210140d28220812f0c74046c3e90a85020e00981c309fa13dc01b804b051611742a080c3010607c40f78bc305f5020e00981c309fa13dc03e803700960a2c22e8541018614fc31585db061e0e241b883f503a6020c04681ed02fe0a740078335012e10741f2838d117603261f8843709e5025e07888bb0e5a025c0f580ed032629b204bc5511236286c5b28a6c811b01041d881d303e605247cb864b011a0f941c6805f0b22062c2f885ff01e102363cb80f0810701041fa83b101ca0f5c7e983cd01ea0cd420a81a503c61dc40c5403780fa0ec40e184fd0a5e012c0e9801309b200dc18a8319061a150c0d781a90b3214746a88069068a049412091850e56001404681ef1786077c041806f0215023625481d303e6291c7cb84671d9247c473040378386136403e804b006e0f4c1ed830f07920dcc2a185990a42354420b809701b207fc04687710035025e0f889a7082102360fd81fe806f070c26c807d07ea012c00980970502166401b81ef03da3e5c0db856d03060dc429f808d019205243ca879714a503260c183b103a6192c2c180c907ca15bc06c86f91f8a11dc2058f03203a17c42e685ff0441032620e8797016a0884064877711c902361fa81270f2e1e54080403780fa0fd40e18281012e1364025801320ce04440938037011a07c44d3918b036e10440ce86a90bc2060c1b885db029220c43258583086e192c2c1826f0256429405ac64b04de18d405a4037850204442cc84d907ea13f40f981a3006e051c1b9831d0a8612e417e80170efe01bc08980c78206088201bc1f302e613641fa83b10a5e0dc429f830700ce294c01b83e50ade0e3423b84a30312031c14b81dd0e0206460c888e483bb15440818437055506263258221045e017c06c8c6f01261c0444f82db0062338466883871ae6492424486d4806f294c1d8841d08920f1c071802701160c7c207862b0b52062401b886711ca06446818ce309561c020c8c8e310ce317c06082571905062601b855102060aac10182a901262d9451540378c96088411784510c6a06245cf87170e2a0ba424187050de615cc1a89185006e1c943974111a19e11242c340c38a7e0c1c41c40978386136403e83f5012e0c742a186bb07d102762f5801b8036030a04bc09703da070c27e8a9d00fa)))) (q (q (q (ReplayFast.packedGroup 6 0x177c3bf90e3013e089457040c780e2023401b80130167150c26787bf051501c6020808d0026039c267853d0f7e20a418580f9098213ec27a8037003618ec862861900e2031c05990191342069c10791bd0662029445c822500022b645748ae305822b7a073c08d09f600dc00d8013063a150c28f810d04fe039a086c88d04b2003407f408d80820232081ca9306f62432058cb9716fa2e540588b8c81b72dbc5d1882d14ee20bc5d240b38f92170406d408d811a133c01b801b091e1ecc27484e7002602cc052811308522322078c4cf00361ecc902827f02f502360788037063a040c08486bb07ea0232080c0a50201040e07880370036029483d81018a86147c1cd877d108d03fe23483ed07d103c600d9205006e09fc00d80130a8611ec28f849b01cf02943be87c30045038e2738f97066246b42ff82a481bb006c28440cf8cf62ffa04bc2b3054e297201bc01b014a00da022c01b0bce118c009800b092e185c37e91932362036485e8848806f00dc005801b0bce125c00d801308c62d7c37e888a806f0dc418b8307006e0e2429f804509f613d400d801301c6025c14587bf08ba1e6c40782151f6a186c0e591c5013e42f4570409781c60dc418b8307006e0e2429f804509f613d400d8013047e09fc06e809f1f2e039c04b825b018e033a073c53f03a2097480c8cce812f05f411f84fb09ea006c009809700f2365c45b816e81c70dc418b8307006e0e2429f804509f613d400d801300020374145889b0f7e117440782151f6a186c25f857f0b4a47140868ae081bb0dc418b8307006e0e2429f8045003609fc01140c78c2a0f5c44e409784d61f2441484bb203a054482580190ead011627d84f50036004c446907b04b23fa4006800f047e099413f9019235a479c833875700f20abc1fd841d08860f1c022809715c2297c5928af7004224aa04bca4f137a20d48e0848300f622dc929407b9a4a348c68e8d291a1e12a4164404580022b8456c8adf15c61bdc57440378036142404b830706320c5c1b883890a7e031c00d9205006e437c1458045041a28b4833827509d201ec83b81a501920ec408c407b839e03d417c4045a40a437c02580450fc603241d8810900f5032683b806780ce1dc400084f0809742bc46f4037818e006c829920504fe03241068a2d20ce293427481cf20ee14640cf8183047e012c32b84c9076200dc00080cfa17a05b201bc771006d012e13581510b820fbc1d9804a8193008c000809f116e42bc1658d2b20ee42f42fe40c7818e125c1ea87d8818f006c00988c50166031c7cf8a2d0f2e47e413582f8818f112406382cb013e433c43940c78f2e108c46f40b3a0a6142c273806e812f006c28483890a7e025c24d8fe90036142c83d825909d21bc4272888d001e46b4829920504ca09fc7d5820b0b8210641fa83ef0766205204bc01b0936223400791ad20a6004c037408b827209045238125068a12a42338e0d090e1d740b540458bde24e2013c5cd217a3c0c0e280c102e9006e013801b09fe018c04b80130116004c00d802701660f8c04b861309fe185c24b84410b1215642aa8557162a0b9420b81670a56011420f83230af5022e30984f9065613fc0318497018e226c22e845b2462022c102827c818f184c27c832b0516057c1af820c812f006c2eb80968187384c75f824d1b5502ce27c84970b36057c2c582e5035a01dc0b84097812e009c27f8063003613e400982850185025e009801b004e13e404b80b309fe018c13f80c387b207a2059c4ff00c6125c145825d0b36406458a880705c9025e00d802709fe018c1ec902881172c5481481f2804f006c013806307b2248a043c62d0c15020e4728083069a0304459408398ea3524681807d890a0792013c01b0bae006c013807d050a168203ec3f900fa006c24b8fa721be009c04184f707b23fec26c83730a8616646a88fcd05420cc43b8810b018e3b02041c07d003614fc2eb87a680fb0a140134037865202cc01b8abb01e1009e00d802704ce464400d83dd004d019e0208771053e020c29c89ad0329009e00d802700ce175429e849080cf009c00d91910082006c2eb80270036125c86f8555026a004c1ec83f50516025c4d380dc804f006c0098027099e14f42ab8476804f010400d825d004e019c1b982a080cf006c009813508ee019c2eb86e480cf006c2ca8027026a0974594826504fe0a740f782a10c4a0ec41b8801b07b20c1c0258183104d012e22488cb019e03642f882f518dd009e00d825d04ca08fc27b849703a6004c143827f0096150c23d851f0ab21634013844d0e9a1df4799847f03de065a025c4f70036125c29f83890fb2009c1d88371047e074c1ec83cb0f56105446588c90fd226fc194803703de25547818a00806f0bd404140279fae201200dc04b003613fc005401b80360d6c01b401b8026070c00d84cf08ee14f401b806709ee05dc0f684fd0096021c40683130616133c6198263004e01c62db83fa804f1d9c009856f083a01bc8de831f119a23243be8070803700dc03381ed09aa070c03381ed009613dc01b8177205a021c00d906704b2098c0bc823f09fa074c00988cd1192009c03e809d08f63f343f4407d91920fd41d8852f06e214fc1c4830f0ade0f9423b838d0946032466884b700aa0c7c038c10108a1015685e892d032a) (ReplayFast.packedGroup 6 0x8942f48c41131a313431a80af1d6d009e29087a300ca03fa010c011006e010427d84f509b2004c0138021006e13640208543002202c42cc801b03a21f2c0d1837109f613d400983fb0dd2109c3c0861b031e029420f8a53059a02cc8578142804300dc26c8041002213ec27a80130042009e03c83fa8043185480e842707f5004605880370082166426c852f00360fd400881b7030640bc18e81d106e214fc3e580a500421e045298027000200a407a91e7013d00a60db81830a7e1f2c0e8878114a60ec4297807300e2192a013c3b100de017403983cd0b76009c025402183060ec4301852f07ae1854221901d238a20a42a290c5203201cc325806f04de160c000808f02fa0ab452781da80230fd405880370082166427d84d900363e4400680110a7e2102008c03700821664058801b09f63e4400791ad0052004400984d90346021c0c091c707ea0ec427a852f0a861e6c1b883070bc240641078ccf004215bc41484a300aa15a41e5841300a642f406c829880a7000405a805f00f6020c04a8053016e2612029c00100fa04b4029824319b501ee07584b705aa090c0608cac80bf4824059405587620f941c6805f00aa42f403d80c91b6634bc09e8298819303246d2824b1d5d0326130848d19c501ee6d78eb304963bd202ac00100f6015404a87f9000201f40a2860d00a6120c125854d1b3a06f46e8407d86820d343b9807d1ac5025604a804b8096279a04ac33b06820d346834055896e33440ca824b00aa098478c407b9292253c86988ec80bf192c02f87fb0b22000404890bd1a4209846964021876210741ea83c708860084064800100f6025405a84ab095a338c0608cc68193219c53d8975016e0a9c1598ab0816f2e3c5c88b87023e29ca04ac00100f602543808191016b250449d894512960b044a140958002025405a860d016e090c48a8f1d037632ba05bcc8b00fa37da05ac9410552242204ac24504a236dc640807d1b8101ee000805d193601ec6c8824b1cd901ee12282511b1d0086059807b152225945d8802117e501ee00089bd106a293c0fe8095090601ea059cb6d16d62d5c5b986f716d102c61428036810f1894313821106e5017649f894f259a23b2025cb95259a2df2020c013006e006c902804b050a017408480408097136418e847b09360332020c05d008200dc2cc801b240a0a1486f828109b20dc41fd804b036e060c226886b03c20dd4900919f01c629fc85e88128097481486f849b0302142c2738fab07de17a42268ac9217a312451e804a80bb010401b85990036481414290df0502414c26c801307ea17047d58383093606dc817831d00ba3e141e683d7010e023604682cc810f039400d9053240a00dc14085c109b216640098fab0706126c0db902f063a0dc40c18041050a192c03781e306e2023405282d70b05017682992050502170429f862b00263eac1c1849b036e40bc0c18285010e192c02e807186e2029406c858280bb311420e83710c96017403780a50b061e5c04880b51a3d010601b84d900360e6c14282810002150c1b881050b32481486f8041036e060c037807107f602c406d8a3f0876042405983ef089a0eca059c39b0c5611341d988e706d101c61408285000213641cd854306e206dc0c1806f060e04142cc920520a60fd42e0862b0bb6021c07283cd07ae01c45ca843501bd01c62ba8071011b03d43b883330829021e1d881b7240a0a1486f82810a5e01cc14d8111240101ce0348db91b0229d463f8b77230901c604387610e3641ca037c64b13c64b345b34041806e006c0008599240a0a1486f828120a6004c24d90c30a16139c7d585c107ea0fbc06d806f076500de01b85d90081012e7728ef507fe3bc2020c0370bae0104038808d021200dc141804b063a0fdc04680710036170c7c582e720f602cc08080b70c1e01cc0008880816f273c58780ef14b102ce5868ae5125e298c307800107020acc457408d87f200da033c3730c31012e01b8067003601c402583f90ba20a0c1b88109011a1e040598a39029a216458640b3a0f60e6c3768a530291023683d9005088e179c1c5839b0a560d84308844f06e9019e06e804b806e006c00983f70a7e01c483d804b09ea13ec23c8391042a0fe418381d71f6a02dc23785f324021584084814907662c32025c071071200dc1fb801b07f217447d5853f0c564814829907b0506012c5268a2d20ce073c0a886c10bfe0ea405281090766019a025c2830ba214fc315907b014a1134113804b0fc60322038c287006f010405980710036033c0598037008b099c7d04037806e0c74059808d0c2601c424b801b008a12e407380f18bce168a073c6170b12146494180a514a1011601b831d016602343098071092e006c009859b0b1612e41c1816109c6039c052804481cf082c94140c79c26179446840b380e2002a046c0dd00e300dc0098071092e0234290853d0812156c020831d018e2664059828a818f01c4046801b09c6125c00984710a1502ce314827c811b01c401b801b002602340598099892e48142cf408d80e200dc046858b0a86133c414408d811a01c424b801b240a16741fa80f0811b00dc2a140718082006c038907b011a00dc00980c70166147c1cd83f50efa02940848098818f006c038907b006e031c28f8521073614f418e83e9002e)) (q (ReplayFast.packedGroup 6 0x1d200cc6d7005e30ba003c01b0002028c003828516d5001e000801b13ce01b400c8b93003e08fc003804080db0a24051401f8502028a003c637000e215c87083850a6a436c05089768033001c29080190055001e04180070fee13fc003801f1675001e00f8083000201b400d839b172e0a24142807916d603b45b58b9500ce13ec5c681090af20c24003406d803e020c0008a3709fe279a00fc083003e028c05289bb051201b451a90970aea0dc40fc40a581460a2404180a50146007c0368abf212e0dc410e82811545029600f80a3014a03b421c82b716ba3e2406292aa814b244c95b82891321028e00d87f6803f028c584827f050e010c59c863114be275458c801f017d028e7c780830b8601b484b8371050a0a044b28a91176228445f280ad057e4124366811517e6087c33b8b291809020e00d8001010502860c18f9c813b156428b40918362024204cc305004d025e77584a91da900261298008812b0fb48c140938aca483a048c043021d01867fe806120f501261288048811f0f5403e406980863e82024c609153d00ee01d83c50091015e095912321fe3f643b0815900ae054a032c3c5091203542a6919a809301240124043850a009c01fc01b1ef100f618090e8801300e433080fb00121a4a015c05f0a85008628d802100361a02011c01910ed001e0038ce5003b006c05240078036001c6458023003a362c6d98001018224840d18db3093637dc0038c8b0a5e366c02c84ab043207d40fb8d9f151242bc00780651f2100760038c8b004637dc0b2802b0a5e36cc00080c1003a24840348de0804713642a08db31bda00040628920800f006c6d9808f0e56001418d8df7007a376c1828de109520c446f680431b1638740118ce5000e0d5c01f408f863637dc01e8ddb060a378425483111bda010c6c591871b6500f618d8df70086362c01e8319061a37b46f084a9011d00fe01f8de68087010c00d81af111900fe01f80a2811f008c6d94067804e0f641e9830f09b2019a046c4e70bc5022e2728136810f0f143c1408584c60422038d1a1230a469c89e837d22cd01a608381f51065008e000885b230d007624388be80330c4c01040178736000403c8921003a005c80c85f5218a09d480e86e70fe620a400c901100d22bac8cf8385050e008a00ec39b000202142748ccf203217d410690c50c56073494182cb105209dc00e80710b6602a42f0877d0045021602f8001124201e41cd820915c2024c0528ad90702391468440178736021400b820b03b212cc02f8472802f13ec27a839b215e073c00b826900be0e4c1b9408587360004490928300be082c2748085039e005c2c9811d200a186c4bc809c81072d6c5c98213128501f62eb923080f7153406a81b280f329541448a7d14e601e41408285136229c49488a6e80f30e04484407589ce287a039c3cd226d01c628f838906d501be125925680d307b40348f79004d01a60f6849b2362068c7cf406580be0dcc928406189fe018a02fc30f004d015631a8054808301045b5405d8c5609e435440558c6e2ea2029ceeb1c26329433e8ed48097028404b814f14a901262448642806f10e45774029809205fa013c029001a0c341fb83f50162009c24b80610b45009e010802907ee002a010c029006e003403b81b5004234e402e802700d207240da81af00ca14bc1f381a9061a0fdc02a805f0096125c2d185590d85012e025803d014e014c395872f000a1b7c7de82df1db60f146d34069806e00340da81af00ba01940d480290a5e0f9c11f830d00a901960978e0d090e3b4202ac05f00961a94345868d000a18fc02a8ed91f7a39a2025c04b1c2d017e7638e611f7a1bac39791851da1017601b800d036a008400d853a8097383c6fc91fd230901065ca89e725222df2014c03705120fec013c3f9001a0c340108041006e00340d7801b004e00a42c4804b092e004c23191b10dfa01d405d404b806e00341ee85890b36125c1d8801b073600040d781a92362141c0918209217600d414082370b2d00a60058027804200dc00681b5008206bc0d4801b002614bc1b987bb0b1216646c2804b076218641eb80a5026600a4013404b806e00340da80130f760dcc2c48d39138208fc00d8d850a5e0ec40d781a9014a012c045404187f2006c284801b008202c404c4055898e46141e04053814e49cc2b8404181620084020402980d22064014813923dd012e0be809f10aa33042368e0f1bf233ac3e881d48083006c9028037001a06bc0da80690a5e0c341d881a90502150c2cc8d51014a04cc013824910a60b7c36d863f00520f5c1e68f85011900a617791850ae1009e0528103244605f404f8cc108da383c6fc8ceb1c221f4404882d080430c64006c0370512006c0068021092e02c401383f501e1009e00d8037001a0084058850505020fec2c48026802300444a7402788c617043d84021801a002a008c00124da2ea2006c00d051200da006c0370082166427d84d90a5e006c05880110042189c6a8853f063a009c01481b7238e06047c88139068e00340078817235a0fb420986b50096134c40f404b9cca3b2c6d48eea805300dc26c80210a7e0c7429081a3020d009e01b84d9004214fc18e82e71aa2143c00880b10082166427d801b0026107489f8027036e471c0c08f91001a003c40b91ad07da) (ReplayFast.packedGroup 6 0x124652802d00663bb401f8025804a3b2a019c09d005300f402480331dda0f6401b80311dd606c40144037807a00cc77683dd07b202cc6d54033807a00cc01b8e13008e0f6c3308daa808f00dc01e8569076218f446840378ad2012402383130092329401e83db1b5600b41e98ee91dce3bac241920d1d7d00ce01e803700c20f6c1e9801d1dd236ac025803280c300dc2b48049008f00c477580a90a6e36aa01bc6910e521a4c36f8569007a3b9c7098037008e02a46d583d71dd22b5475f404789160124652802f0d221ca434986650d161bfc773854b0ad200f41d883db07a636ac2f291811dd100de01e83b10092329477587491d960f6c1e98036807b3b9c0248ca5007a3bb42a580611c2600bc24580471b56179406b83bd01061a2c34986910dfe1994394839701fa1ac41fe842d0c06112c7744083808e36ac0308e13007a19847764047809232940308e13007a011c77580830c7a1b5a041c0471dd600f47768ee70092329434986df23ba479476540638c7a3302023c0611c2600f47768ee706263b2c1dc80470b0a3302023cee7007a3bb41898ecb0772018404284b3008e020c0b18313044a123c27383830abe158c7d780631f95021677683131d960ee40428047808e0632042c3131d96384c04182251e06074c0a5837881073b2c709863d05c101860308dab0092020c018803a810701843b78daa80c300f40308313015101860248eeb205200c201ec0611dce012465280451b5600b41dd80d7076e3b2c774849d06263dfc0478eeb1d7e349c04180b50f863ac41758e13248a056c07b84870d161a4c32f8655051a022404d8edd1f2e00f48ad4029808a36ac021849f0052020e05a809480c301840228daa80c3018411f80830ba645042ad8eb104863afa041c0e500923bac0378031018501be24e902900d7384c123807d1d6101a618580831949018677380591d960184032c3131dd5018602c8ecb2052384c2eb849d24623ac42a98049194a1b5c243868b0f6e1bfc05a83df209a3ba48c78edc80b301241698cc11c2600c40218eeb03622c3202bc5d7014d00de01b8ee880930c54013403b8a6e3baa018cecb194a00c426082c318da0c7403087490db21b8436e86b90dfe199c39480691b5602142b4806b083a0124758884b01aa153412580a10cde01bc032803b0b8e046c02b40498e921b6437f86bd00620b0c10f8a9b017239947738157009201648f580d717821e145f58639015a04c2035c4c1063a01847658ca50e921b6437f80691b56021435e8ee900d6087c54d80b91cca3b9c024805923d62f043c28beb015a10040ae406b9dd236ac7658eb10a9a092c035803a8173010c7e28a9b04da468c73240859d963bb404283d51d7e3ba4021813f228a0252042ceed013a3b9c8c98545072a0f9c04240b7827e3afa042c5d707f501a604280691dd902160308043009a01cc7738ecb194a1d2436e8729090a152c04283d71dd201ac2c091f51d62091475f40619d9601846d5804d00d23bb41dc8ee700f7010c03940619d960f141dd8eed013a3b9a024c6490e9100ce04a8eed1a4e00cc02180e51dd20cbc4318ebf0c12012403081b11dd6120c03d91d71d623b9c1408fc4812b027477380b71dd20edc24f80431d7e02e41ec8347012902e603e8a9504863ac205bc5d700860f5489f40b59a4e04ec75f40b39d963b9c1dd8e1301631adc66040a99dda3b9c76580a91c26094c1dd8cc081533b2c24a8043036200a469380870dc2199c8db8ebe814f15648b440a5878a2342041d1671da901ae3048ebe8097020c6934039803602343ee8366806f3b9c7768e13007236aa00bc7090e4d001e0038001002e0a0c56e40178002001c4e5839b014e2b6c0358ae70b6a18ac00b85f50149005e00089cb014e2b6c01b8ae9002e18dc03c804b01da109436240a7850e001a035c001002e272c08a85af00d61b2c3ad827115be087c80c80a580f20c9c577406b8e36284c4904037800e174400089cb00d62b9c08b839b1f8e186c56f82bb00022bbc00b863700f23e2409580370562248438990710172191a035c3f7000f01ac00b852f25060e6c000800715be029c57785f50149029e00080170a5e01ac3768703256e01e2052d0190c56083413d828a800f005c00089210a5e1c0c31980a500f204ac0948006814b0a34025806b84fe005c000892114261c5c3a786c90e3e1c4c11f83850a5e1c0c319928303ea2b7415e85ad139608ec7c990ef21ee193c08a8531098601ac05e81871aee1c8c068867f0d3a0a4c35f40178002272c0538add022a029400b8aef050e2b6c3de9264814b0004054800115d62bb40538add0b5a0e6c3018079006e02948ea40a7800201e400080a70153005c57740a780024af41418001256e2bb2052c4c1005502862a6824b0ce9025604a8913014a297c4dd8599156a0dec05040a593762af452f809512260e14050c28115464a440504095812a2afa051c3710a8502861428a90812b0a2452f40098906002203ac075127d00e601c86610d26199434586ff04a62f3c5e0842d1f59020e09e8daa80eb18d447681150b5a01d438b8751083a020c4a8807924c210944a3894b0be6149449e80ed02422e6c33485690d8e1e0495d864e81073e2403c40758c6a423c49e8285124101b62eb916880830f2c04a401f8036))) (q (q (ReplayFast.packedGroup 5 0x1402b8eec800b007c7098049194a00b4014838d18da094c24586610d161a34002863f06263bac1808ed5005e005c00c40259b56007c7098ecb004a1adc35286930dbe00c40438eec806317640148009078e029a012cdab003e009477680c311a2012c02040259d96384c12980a4803f000c02481b11dd600c43cf8028801300a4004879f0012000c024803103623baa004c02900123bb41e5801f004a3b2c50480c300b100960048eed00520f2c00f8dab1dd2127403e806b1d623afc06a813f0626384c6d58eeb090e0c0402387108013009400f8dab1c261984346863f0d16001424582531dd20f0c0248ca5005a00a41c68c6d006e3b541898eeb005e002400bd2c5227a469c8c285490a8e171c8838511002d00de1808025803e36ac70982531dd20f0c467401f9dd2000c0148049003e00940db804501263bb475885850a9a00bc1808ecb077e00da019c54d005d007e00f84c10075007e00184db06261364014801f047e148c31e401f9d96384c77481851982042c1df801f1dd9000e0018313004d000e001803d1b5600cc0258eed078a0c04765404b876200a42ac830100da2822019c03d0006011c0198dab00063bb401f85b88067000c01e8033008f36ac06180419dd6384c24381550092329476a805b058a00b4014838d18da1b5c02980190d161a4c34680e902360014328863f0c7201c4055808100fe1a0a01ec03d009e009a01ec0451dda3bac0128e13090e01240148003076232946368073031a08fc75f8eb10dae15343488729005e0fb401e857d0c0e181436b868d0c7e1d6422c84a5094e1cd201ec3b10b860fea017c049194a3bac70986d70d1a18fc34986510d160014243802f02aa00a41c68c6d1daa025c02982c52342469c8c2868900e217142e3851509be1cd2012c029009a01ea001c0031b56009401b804f00520f3481540379dd6012401888d1008a18f2012c0031b560c4c765802907a214dc0318e128007000c012801b012100960018e13062602c4765400380923294001811b00520e346368eeb006e384c01e80250cc63b5404b8041008e1b5c02987590d16001489e91a7220e02bc383870b0a1a19fc06980ca808f00a41e480e500de1792020c049063900de01f8030804b03940128eb11c26091c18088d0804b00a41f68eeb009203841d58041079200c40634003806e198c0128e1301ca011c2f2800313b200a41e380b71dd1011e01483cb13b10096014809d009232940168eed007e00943708653006201a47754037806e00f636e8691005201246528e13007a3bb41e58047093a01ac36b8064808f20ac765403d9c261a4433040378dba) (ReplayFast.packedGroup 3 0x6c0118027003a126401f801b000e002428f877c8013006c013803f0932007405180079076048a000c001000e002c008807905020a140048385001900560218050802301e44f885ed000e0a240038ba900aa1d4438b828505022dd48478b80801b004401a8001002a0032008c001002100560008075042627849488b58801b2ea43908b7480170e6c106800703560034144839b0056002a006c0070736155c24b820d031e0052004c001129e23b449e894d255224fa002c0070007012400183130019000e004801f000a00a40018049036e01140498eed0c7a00cc758400980920c0400640059b5600a400483c7004a)) (q (ReplayFast.packedGroup 2 0xc02f8021212d000e01380150002007424c800500ce0b942cc800f00ee0ae402f909707360024342809f01e50006002801b00be001c00182890001001e013801b002a023424c805f0026001419184630fba022c01c89711f2a0c0c04c805d036d0016003801b0009002629f8002800b009c1878004800f) (ReplayFast.packedGroup 0 0xd80050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28585 : (runProg 6 (evenMask 217) (s28585,get4 s28585 0) p28585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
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
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h48 h88 h94 h96 h100 h102 h108 h118 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R (R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96) u128 128)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u76 := (R u108 (R u92 (R u80 Z610 80) 92) 108)
  have u77 := (R u80 (R u79 Z742 79) 80)
  have u75 := (R u80 (R u79 Z743 79) 80)
  have u71 := (R u80 (R u79 Z744 79) 80)
  have u111 := (R u80 (R u79 Z746 79) 80)
  have u16 := (R u80 Z758 80)
  have u78 := (R u96 (R u80 (R u79 Z787 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z792 79) 80) 96)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s28585 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4164 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1154,(R Z4959 u76 76),Z1154,Z1154⟩,⟨Z2302,(R Z5552 u102 102),Z2302,Z2302⟩,⟨Z3175,(R Z7188 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z212 1),(R Z4388 u102 102),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R Z5089 u78 78),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨Z2541,Z6735,Z2541,Z2541⟩,⟨Z3462,Z7363,Z3462,Z3462⟩⟩,⟨⟨Z495,(R (R Z4748 u72 72) u76 76),Z495,Z495⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5220 u20 20),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u118 Z2797 118),Z6917,(R u118 Z2797 118),(R u118 Z2797 118)⟩,⟨Z3703,(R Z7585 u94 94),Z3703,Z3703⟩⟩,⟨⟨Z915,(R Z4836 u72 72),Z915,Z915⟩,⟨(R u48 Z2045 48),Z5349,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2990,Z7044,Z2990,Z2990⟩,(R (R Z3984 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4204 u20 20),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1236,(R Z4988 u76 76),Z1236,Z1236⟩,⟨(R u48 Z2350 48),Z5584,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3241 63),Z7220,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4452,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R (R (R Z1496 u77 77) u94 94) u95 95),(R Z5115 u78 78),(R (R (R Z1496 u77 77) u94 94) u95 95),(R (R (R Z1496 u77 77) u94 94) u95 95)⟩,⟨(R u113 Z2577 113),(R (R Z6795 u88 88) u94 94),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3506,(R Z7443 u94 94),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R Z4768 u20 20) u72 72),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z1873,(R Z5245 u20 20),Z1873,Z1873⟩,⟨(R u127 Z2841 127),(R Z6949 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3765,(R Z7690 u94 94),Z3765,Z3765⟩⟩,⟨⟨Z969,(R Z4891 u72 72),Z969,Z969⟩,⟨Z2121,Z5400,Z2121,Z2121⟩,⟨Z3014,(R Z7082 u88 88),Z3014,Z3014⟩,(R (R Z4016 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4259,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1293,(R Z5037 u76 76),Z1293,Z1293⟩,⟨Z2368,(R Z5789 u102 102),Z2368,Z2368⟩,⟨Z3323,Z7256,Z3323,Z3323⟩⟩,⟨⟨Z365,(R Z4620 u102 102),Z365,Z365⟩,⟨Z1659,(R (R Z5164 u78 78) u102 102),Z1659,Z1659⟩,⟨Z2647,Z6842,Z2647,Z2647⟩,⟨Z3561,(R (R Z7518 u88 88) u94 94),Z3561,Z3561⟩⟩,⟨⟨Z691,(R Z4787 u72 72),Z691,Z691⟩,⟨Z1929,(R Z5293 u20 20),Z1929,Z1929⟩,⟨(R u118 Z2897 118),(R Z6984 u94 94),(R u118 Z2897 118),(R u118 Z2897 118)⟩,⟨Z3842,Z7737,Z3842,Z3842⟩⟩,⟨⟨Z1051,(R (R Z4915 u76 76) u78 78),Z1051,Z1051⟩,⟨Z2154,(R Z5434 u102 102),Z2154,Z2154⟩,⟨Z3068,Z7104,Z3068,Z3068⟩,(R Z4063 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4316,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1324,(R (R Z5065 u20 20) u78 78),Z1324,Z1324⟩,⟨(R u49 Z2524 49),Z5835,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R Z7310 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z452 65),Z4704,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1737,(R (R Z5199 u20 20) u102 102),Z1737,Z1737⟩,⟨(R u49 Z2719 49),Z6897,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3641,(R Z7542 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4813 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2006,Z5321,Z2006,Z2006⟩,⟨(R u113 Z2955 113),Z7012,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3878,Z7772,Z3878,Z3878⟩⟩,⟨⟨Z1087,(R Z4937 u76 76),Z1087,Z1087⟩,⟨Z2180,Z5508,Z2180,Z2180⟩,⟨(R u63 Z3128 63),Z7144,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4182 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4964 u76 76),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2318 u47 47),(R Z5557 u102 102),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3196,(R Z7202 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z239 65),Z4404,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R Z5099 u78 78),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨(R u49 Z2549 49),Z6744,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3467,Z7387,Z3467,Z3467⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4752 u72 72) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u100 Z1851 100),(R (R Z5226 u20 20) u102 102),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6925,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩,⟨Z3722,Z7593,Z3722,Z3722⟩⟩,⟨⟨(R Z941 u20 20),(R Z4847 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z2062 100),Z5361,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2997,Z7050,Z2997,Z2997⟩,(R Z3993 u72 72)⟩⟩,⟨⟨⟨Z35,(R Z4228 u20 20),Z35,Z35⟩,⟨Z1267,(R Z5000 u76 76),Z1267,Z1267⟩,⟨Z2356,Z5595,Z2356,Z2356⟩,⟨(R u127 Z3257 127),(R Z7238 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z4480 u102 102),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1506,(R Z5122 u78 78),Z1506,Z1506⟩,⟨(R u49 Z2597 49),(R Z6807 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3530,Z7470,Z3530,Z3530⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4772 u20 20) u72 72),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1894,(R Z5253 u20 20),Z1894,Z1894⟩,⟨(R u127 Z2850 127),(R Z6953 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3774,(R Z7705 u94 94),Z3774,Z3774⟩⟩,⟨⟨(R u92 Z1004 92),(R Z4901 u72 72),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2130,Z5415,Z2130,Z2130⟩,⟨Z3018,(R Z7087 u88 88),Z3018,Z3018⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4268,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1297,(R Z5044 u76 76),Z1297,Z1297⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),(R Z5797 u102 102),(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,⟨Z3328,Z7268,Z3328,Z3328⟩⟩,⟨⟨(R Z375 u16 16),Z4640,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5176 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6859,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3575,(R Z7523 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R Z695 u16 16),(R Z4793 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1937,(R Z5300 u20 20),Z1937,Z1937⟩,⟨(R u49 Z2917 49),(R Z6989 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3854,Z7745,Z3854,Z3854⟩⟩,⟨⟨Z1058,(R (R Z4920 u76 76) u78 78),Z1058,Z1058⟩,⟨(R u108 Z2164 108),Z5441,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7121 u94 94),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4336 u102 102),Z141,Z141⟩,⟨Z1334,(R (R Z5070 u20 20) u78 78),Z1334,Z1334⟩,⟨(R u113 Z2528 113),Z6073,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3432,(R Z7317 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z463,(R (R (R Z4733 u72 72) u76 76) u78 78),Z463,Z463⟩,⟨Z1783,(R Z5203 u20 20),Z1783,Z1783⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6902,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3647,(R Z7548 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R Z886 u20 20),(R Z4819 u72 72),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R (R Z2025 u71 71) u111 111),Z5328,(R (R Z2025 u71 71) u111 111),(R (R Z2025 u71 71) u111 111)⟩,⟨Z2965,Z7018,Z2965,Z2965⟩,⟨Z3882,Z7800,Z3882,Z3882⟩⟩,⟨⟨(R Z1101 u54 54),(R Z4944 u76 76),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5514,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 Z3139 63),Z7152,(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4189 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1186,(R (R Z4970 u76 76) u102 102),Z1186,Z1186⟩,⟨Z2338,Z5565,Z2338,Z2338⟩,⟨(R Z3203 u54 54),(R Z7207 u88 88),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z261,Z4416,Z261,Z261⟩,⟨Z1456,(R (R Z5106 u78 78) u102 102),Z1456,Z1456⟩,⟨(R u113 Z2569 113),Z6757,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3493,(R Z7404 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4756 u72 72) u78 78),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u100 Z1857 100),(R Z5230 u20 20),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u63 Z2814 63),(R Z6935 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3756,Z7611,Z3756,Z3756⟩⟩,⟨⟨Z952,(R (R Z4874 u72 72) u102 102),Z952,Z952⟩,⟨Z2095,(R Z5385 u102 102),Z2095,Z2095⟩,⟨Z3005,(R Z7057 u94 94),Z3005,Z3005⟩,(R Z3997 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4243 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1274,(R (R Z5024 u76 76) u102 102),Z1274,Z1274⟩,⟨(R u48 Z2360 48),Z5640,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7244 u94 94),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4504,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1510,(R (R Z5129 u78 78) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2622 113),(R Z6829 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3546,(R Z7494 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4778 u20 20) u72 72),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1918 u102 102),(R (R Z5278 u20 20) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2866,(R Z6960 u94 94),Z2866,Z2866⟩,⟨Z3800,(R Z7712 u94 94),Z3800,Z3800⟩⟩,⟨⟨(R u92 Z1011 92),(R (R Z4905 u76 76) u78 78),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2136,(R Z5422 u102 102),Z2136,Z2136⟩,⟨(R u127 Z3045 127),(R Z7092 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4288,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1307,(R Z5054 u76 76),Z1307,Z1307⟩,⟨(R u48 (R (R (R Z2476 u16 16) u44 44) u47 47) 48),(R Z5802 u102 102),(R u48 (R (R (R Z2476 u16 16) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u16 16) u44 44) u47 47) 48)⟩,⟨Z3357,Z7277,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z408 1),Z4656,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5185 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2683 100),Z6880,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3595,(R Z7528 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z735 15),(R Z4798 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1948 u54 54),(R Z5310 u20 20),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u49 Z2930 49),Z6995,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3861,Z7751,Z3861,Z3861⟩⟩,⟨⟨Z1075,(R (R Z4924 u20 20) u76 76),Z1075,Z1075⟩,⟨Z2172,(R Z5476 u102 102),Z2172,Z2172⟩,⟨(R u108 (R u92 Z3107 92) 108),Z7129,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4348,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1364 u28 28),(R Z5075 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2532 113),Z6714,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3449,(R Z7343 u94 94),Z3449,Z3449⟩⟩,⟨⟨Z475,(R (R Z4737 u72 72) u76 76),Z475,Z475⟩,⟨(R u100 Z1796 100),(R Z5208 u20 20),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2744 113),Z6907,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3663,(R Z7556 u88 88),Z3663,Z3663⟩⟩,⟨⟨Z901,(R Z4824 u72 72),Z901,Z901⟩,⟨Z2030,Z5334,Z2030,Z2030⟩,⟨Z2976,Z7026,Z2976,Z2976⟩,⟨Z3918,Z7819,Z3918,Z3918⟩⟩,⟨⟨(R u118 Z1121 118),(R Z4949 u76 76),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u108 Z2223 108),Z5520,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3152 127),Z7162,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4135 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4194 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1205 u20 20),(R Z4976 u76 76),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2345 u77 77) u111 111),Z5574,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨(R (R Z3226 u94 94) u128 128),(R Z7214 u88 88),(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩,⟨⟨Z267,(R Z4436 u102 102),Z267,Z267⟩,⟨Z1471,(R Z5110 u78 78),Z1471,Z1471⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6768 u94 94),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3500,(R Z7436 u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4763 u72 72) u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R Z5238 u20 20) u102 102),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u63 Z2826 63),Z6943,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3761,Z7627,Z3761,Z3761⟩⟩,⟨⟨Z964,(R Z4882 u72 72),Z964,Z964⟩,⟨Z2110,Z5390,Z2110,Z2110⟩,⟨Z3009,Z7064,Z3009,Z3009⟩,(R Z4001 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4252 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1285,(R Z5029 u76 76),Z1285,Z1285⟩,⟨(R u48 Z2364 48),(R Z5677 u102 102),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,Z7250,Z3317,Z3317⟩⟩,⟨⟨Z356,(R Z4600 u102 102),Z356,Z356⟩,⟨Z1520,(R (R Z5159 u78 78) u102 102),Z1520,Z1520⟩,⟨(R u113 Z2634 113),(R Z6838 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,(R (R Z7512 u88 88) u94 94),Z3553,Z3553⟩⟩,⟨⟨Z680,(R (R Z4783 u20 20) u72 72),Z680,Z680⟩,⟨Z1923,(R (R Z5283 u20 20) u102 102),Z1923,Z1923⟩,⟨(R Z2883 u54 54),Z6968,(R Z2883 u54 54),(R Z2883 u54 54)⟩,⟨Z3829,(R Z7722 u94 94),Z3829,Z3829⟩⟩,⟨⟨Z1023,(R (R Z4909 u76 76) u78 78),Z1023,Z1023⟩,⟨Z2144,Z5426,Z2144,Z2144⟩,⟨(R u127 Z3057 127),Z7098,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4310,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1316 92),(R (R Z5059 u20 20) u78 78),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u49 Z2509 49),(R Z5810 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3392,Z7289,Z3392,Z3392⟩⟩,⟨⟨(R u1 Z423 1),Z4676,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1733 u36 36),(R Z5193 u20 20),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u100 Z2692 100),(R Z6890 u94 94),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3632,(R Z7536 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4806 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1984,Z5314,Z1984,Z1984⟩,⟨(R u113 Z2946 113),Z7002,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3869,Z7763,Z3869,Z3869⟩⟩,⟨⟨Z1079,(R (R Z4930 u20 20) u76 76),Z1079,Z1079⟩,⟨(R u108 Z2176 108),Z5486,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u108 (R u92 Z3117 92) 108),Z7134,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4368,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u92 Z1376 92),(R Z5083 u78 78),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2537 113),Z6723,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,Z7355,Z3455,Z3455⟩⟩,⟨⟨Z482,(R (R Z4743 u72 72) u76 76),Z482,Z482⟩,⟨Z1808,(R Z5214 u20 20),Z1808,Z1808⟩,⟨(R u118 Z2788 118),Z6911,(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3684,(R Z7578 u94 94),Z3684,Z3684⟩⟩,⟨⟨Z907,(R Z4830 u72 72),Z907,Z907⟩,⟨(R u48 Z2038 48),Z5339,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2981,(R Z7039 u88 88),Z2981,Z2981⟩,⟨(R (R Z3980 u72 72) u78 78),Z7839,(R (R Z3980 u72 72) u78 78),(R (R Z3980 u72 72) u78 78)⟩⟩,⟨⟨Z1132,(R Z4953 u76 76),Z1132,Z1132⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5527,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u127 Z3163 127),(R Z7174 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4144 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4168 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1155,(R Z4960 u76 76),Z1155,Z1155⟩,⟨Z2305,(R Z5553 u102 102),Z2305,Z2305⟩,⟨Z3177,(R Z7191 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z213 1),Z4392,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R (R Z5093 u78 78) u102 102),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R u49 Z2543 49),(R Z6737 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3463,Z7370,Z3463,Z3463⟩⟩,⟨⟨Z505,(R (R Z4749 u72 72) u76 76),Z505,Z505⟩,⟨(R u100 Z1847 100),(R Z5221 u20 20),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6921 u94 94),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,⟨Z3716,(R Z7587 u94 94),Z3716,Z3716⟩⟩,⟨⟨Z917,(R Z4837 u72 72),Z917,Z917⟩,⟨Z2046,Z5350,Z2046,Z2046⟩,⟨Z2992,Z7046,Z2992,Z2992⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4208 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1259,(R Z4990 u76 76),Z1259,Z1259⟩,⟨(R u48 Z2351 48),Z5585,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7223,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4460,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R (R (R Z1497 u77 77) u94 94) u95 95),(R (R Z5118 u78 78) u102 102),(R (R (R Z1497 u77 77) u94 94) u95 95),(R (R (R Z1497 u77 77) u94 94) u95 95)⟩,⟨Z2594,(R Z6796 u88 88),Z2594,Z2594⟩,⟨Z3517,Z7446,Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R Z4769 u20 20) u72 72),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1874,(R Z5246 u20 20),Z1874,Z1874⟩,⟨(R u127 Z2846 127),(R Z6950 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3767,(R Z7693 u94 94),Z3767,Z3767⟩⟩,⟨⟨(R u92 Z998 92),(R Z4893 u72 72),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2122,Z5401,Z2122,Z2122⟩,⟨Z3015,(R (R Z7084 u88 88) u94 94),Z3015,Z3015⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4260,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1294,(R Z5039 u76 76),Z1294,Z1294⟩,⟨Z2380,(R Z5793 u102 102),Z2380,Z2380⟩,⟨Z3324,Z7258,Z3324,Z3324⟩⟩,⟨⟨Z366,Z4624,Z366,Z366⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5170 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2652,Z6844,Z2652,Z2652⟩,⟨Z3564,(R (R Z7519 u88 88) u94 94),Z3564,Z3564⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4790 u72 72) u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1931,(R Z5295 u20 20),Z1931,Z1931⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z6985 u94 94),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,⟨Z3847,Z7741,Z3847,Z3847⟩⟩,⟨⟨Z1052,(R (R Z4916 u76 76) u78 78),Z1052,Z1052⟩,⟨Z2155,Z5436,Z2155,Z2155⟩,⟨Z3071,Z7106,Z3071,Z3071⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4318,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 Z1328 92),(R (R Z5066 u20 20) u78 78),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u113 Z2525 113),Z5837,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,(R Z7311 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R (R Z455 u75 75) u77 77),Z4708,(R (R Z455 u75 75) u77 77),(R (R Z455 u75 75) u77 77)⟩,⟨(R u100 Z1753 100),(R Z5200 u20 20),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6898,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3642,(R Z7543 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4814 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2009,Z5325,Z2009,Z2009⟩,⟨(R u113 Z2956 113),Z7013,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3879,Z7778,Z3879,Z3879⟩⟩,⟨⟨Z1088,(R Z4938 u76 76),Z1088,Z1088⟩,⟨Z2182,Z5509,Z2182,Z2182⟩,⟨(R u63 Z3136 63),Z7145,(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R Z4122 u20 20) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4184 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1179 u71 71) u88 88) u95 95),(R Z4965 u76 76),(R (R (R Z1179 u71 71) u88 88) u95 95),(R (R (R Z1179 u71 71) u88 88) u95 95)⟩,⟨(R Z2319 u47 47),(R Z5558 u102 102),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3198 u54 54),(R (R Z7204 u88 88) u94 94),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R (R Z244 u71 71) u77 77),Z4409,(R (R Z244 u71 71) u77 77),(R (R Z244 u71 71) u77 77)⟩,⟨(R u92 (R Z1444 u76 76) 92),(R Z5100 u78 78),(R u92 (R Z1444 u76 76) 92),(R u92 (R Z1444 u76 76) 92)⟩,⟨(R u49 Z2550 49),Z6747,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,Z7394,Z3488,Z3488⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4753 u72 72) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5227 u20 20),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6928,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩,⟨Z3724,Z7596,Z3724,Z3724⟩⟩,⟨⟨Z948,(R (R Z4868 u72 72) u102 102),Z948,Z948⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z5382 u102 102),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨Z2998,Z7052,Z2998,Z2998⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4232 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1268,(R Z5001 u76 76),Z1268,Z1268⟩,⟨Z2357,(R Z5622 u102 102),Z2357,Z2357⟩,⟨(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R Z7239 u94 94),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128)⟩⟩,⟨⟨(R u15 Z302 15),Z4484,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1507,(R Z5124 u78 78),Z1507,Z1507⟩,⟨(R u49 Z2598 49),Z6808,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,Z7478,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4775 u20 20) u72 72) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1896,(R Z5255 u20 20),Z1896,Z1896⟩,⟨(R u127 Z2852 127),(R Z6955 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3793,(R Z7706 u94 94),Z3793,Z3793⟩⟩,⟨⟨(R u92 Z1005 92),(R Z4902 u72 72),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2133,Z5416,Z2133,Z2133⟩,⟨(R u63 Z3024 63),(R Z7088 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4278 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1298,(R Z5048 u76 76),Z1298,Z1298⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z5799 u102 102),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3335,Z7272,Z3335,Z3335⟩⟩,⟨⟨(R Z377 u16 16),Z4644,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5177 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6865,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3578,(R Z7524 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R Z697 u16 16),(R Z4794 u72 72),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1939,(R Z5301 u20 20),Z1939,Z1939⟩,⟨(R u49 Z2920 49),(R Z6991 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3858,Z7747,Z3858,Z3858⟩⟩,⟨⟨Z1071,(R (R Z4921 u20 20) u76 76),Z1071,Z1071⟩,⟨(R u108 Z2165 108),Z5442,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7124 u94 94),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R (R Z4086 u76 76) u102 102)⟩⟩,⟨⟨⟨Z146,Z4338,Z146,Z146⟩,⟨(R Z1339 u94 94),(R (R Z5071 u20 20) u78 78),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2529 113),(R Z6189 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3434,(R Z7319 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z465,(R (R (R Z4734 u20 20) u72 72) u76 76),Z465,Z465⟩,⟨(R Z1786 u36 36),(R Z5205 u20 20),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2738 113),(R Z6903 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3649,(R Z7549 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R Z887 u20 20),(R Z4820 u72 72),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z2027 u71 71) u111 111),(R Z5331 u102 102),(R (R Z2027 u71 71) u111 111),(R (R Z2027 u71 71) u111 111)⟩,⟨Z2966,Z7019,Z2966,Z2966⟩,⟨Z3883,Z7804,Z3883,Z3883⟩⟩,⟨⟨Z1108,(R Z4945 u76 76),Z1108,Z1108⟩,⟨(R (R Z2214 u44 44) u47 47),Z5516,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u63 Z3140 63),Z7154,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4190 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1192,(R Z4971 u76 76),Z1192,Z1192⟩,⟨(R Z2342 u111 111),Z5569,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u118 Z3208 118),(R Z7208 u88 88),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z262,Z4418,Z262,Z262⟩,⟨Z1466,(R Z5107 u78 78),Z1466,Z1466⟩,⟨(R u113 Z2570 113),Z6760,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3495,(R Z7412 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4759 u72 72) u78 78) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5232 u20 20),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u63 Z2815 63),Z6936,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3758,Z7614,Z3758,Z3758⟩⟩,⟨⟨Z960,(R (R Z4875 u72 72) u102 102),Z960,Z960⟩,⟨Z2104,(R Z5387 u102 102),Z2104,Z2104⟩,⟨Z3006,Z7058,Z3006,Z3006⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4244 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1280,(R (R Z5026 u76 76) u102 102),Z1280,Z1280⟩,⟨(R u48 Z2361 48),Z5641,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3269 63),(R Z7245 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4512,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1517,(R Z5136 u78 78),Z1517,Z1517⟩,⟨(R u113 Z2624 113),(R Z6832 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3547,(R Z7497 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4779 u20 20) u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1919 u102 102),(R (R Z5279 u20 20) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2877,Z6961,Z2877,Z2877⟩,⟨Z3823,(R Z7714 u94 94),Z3823,Z3823⟩⟩,⟨⟨Z1012,(R (R Z4906 u76 76) u78 78),Z1012,Z1012⟩,⟨Z2141,Z5423,Z2141,Z2141⟩,⟨(R u127 Z3049 127),(R Z7094 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4052 u76 76) u78 78)⟩⟩,⟨⟨⟨Z87,Z4296,Z87,Z87⟩,⟨Z1308,(R Z5056 u76 76),Z1308,Z1308⟩,⟨(R u48 (R (R (R Z2477 u16 16) u44 44) u47 47) 48),(R Z5804 u102 102),(R u48 (R (R (R Z2477 u16 16) u44 44) u47 47) 48),(R u48 (R (R (R Z2477 u16 16) u44 44) u47 47) 48)⟩,⟨Z3359,Z7279,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z411 1),Z4664,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1712,(R Z5186 u78 78),Z1712,Z1712⟩,⟨(R u100 Z2685 100),Z6884,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3596,(R Z7530 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u47 47),(R Z4799 u72 72),(R (R (R u15 Z741 15) u16 16) u47 47),(R (R (R u15 Z741 15) u16 16) u47 47)⟩,⟨(R Z1950 u54 54),(R Z5311 u20 20),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u49 Z2932 49),Z6997,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3863,Z7753,Z3863,Z3863⟩⟩,⟨⟨Z1076,(R (R Z4925 u20 20) u76 76),Z1076,Z1076⟩,⟨(R u108 Z2173 108),(R Z5478 u102 102),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3111 108),Z7130,(R u108 Z3111 108),(R u108 Z3111 108)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4352,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1366 u28 28),(R (R Z5079 u78 78) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2533 113),Z6716,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,(R Z7346 u94 94),Z3451,Z3451⟩⟩,⟨⟨Z476,(R (R Z4738 u72 72) u76 76),Z476,Z476⟩,⟨(R u100 Z1797 100),(R Z5209 u20 20),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2745 113),Z6908,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3672,(R Z7561 u88 88),Z3672,Z3672⟩⟩,⟨⟨Z902,(R Z4825 u72 72),Z902,Z902⟩,⟨(R u48 Z2032 48),Z5335,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2977,Z7031,Z2977,Z2977⟩,⟨Z3950,Z7822,Z3950,Z3950⟩⟩,⟨⟨(R (R Z1123 u88 88) u94 94),(R Z4950 u76 76),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R (R Z2241 u75 75) u111 111),(R Z5523 u102 102),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨(R u127 Z3153 127),Z7167,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4136 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4196 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z4977 u76 76),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R (R Z2347 u77 77) u111 111),Z5576,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨(R u63 Z3233 63),(R Z7216 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z268,Z4440,Z268,Z268⟩,⟨Z1491,(R Z5112 u78 78),Z1491,Z1491⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6778,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3501,(R Z7437 u94 94),Z3501,Z3501⟩⟩,⟨⟨Z567,(R (R Z4765 u72 72) u78 78),Z567,Z567⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5240 u20 20),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u127 Z2834 127),Z6945,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3762,Z7629,Z3762,Z3762⟩⟩,⟨⟨Z965,(R Z4886 u72 72),Z965,Z965⟩,⟨Z2112,Z5394,Z2112,Z2112⟩,⟨Z3010,Z7067,Z3010,Z3010⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4254,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1286,(R Z5033 u76 76),Z1286,Z1286⟩,⟨Z2365,(R Z5678 u102 102),Z2365,Z2365⟩,⟨Z3318,Z7251,Z3318,Z3318⟩⟩,⟨⟨Z357,(R Z4604 u102 102),Z357,Z357⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5160 u78 78) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z6839,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3555,(R (R Z7513 u88 88) u94 94),Z3555,Z3555⟩⟩,⟨⟨Z688,(R Z4784 u72 72),Z688,Z688⟩,⟨Z1925,(R (R Z5284 u20 20) u102 102),Z1925,Z1925⟩,⟨Z2884,Z6970,Z2884,Z2884⟩,⟨Z3830,(R Z7729 u94 94),Z3830,Z3830⟩⟩,⟨⟨Z1025,(R (R (R Z4912 u76 76) u78 78) u102 102),Z1025,Z1025⟩,⟨Z2145,Z5428,Z2145,Z2145⟩,⟨(R u127 Z3061 127),Z7100,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4059 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4313,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1317 92),(R (R Z5060 u20 20) u78 78),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u49 Z2511 49),(R Z5814 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3394,Z7291,Z3394,Z3394⟩⟩,⟨⟨(R u1 Z426 1),Z4684,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1734 u36 36),(R Z5194 u20 20),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u100 Z2693 100),Z6891,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3633,(R Z7538 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4810 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,(R Z5318 u102 102),Z1989,Z1989⟩,⟨(R u113 Z2947 113),Z7005,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3873,Z7765,Z3873,Z3873⟩⟩,⟨⟨Z1081,(R (R Z4931 u20 20) u76 76),Z1081,Z1081⟩,⟨(R u108 Z2177 108),Z5487,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3124,Z7136,Z3124,Z3124⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨Z194,Z4372,Z194,Z194⟩,⟨Z1382,(R Z5085 u78 78),Z1382,Z1382⟩,⟨(R u113 Z2538 113),Z6724,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,Z7356,Z3456,Z3456⟩⟩,⟨⟨Z483,(R (R Z4744 u72 72) u76 76),Z483,Z483⟩,⟨Z1809,(R Z5215 u20 20),Z1809,Z1809⟩,⟨(R u118 Z2790 118),Z6913,(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3690,(R Z7580 u94 94),Z3690,Z3690⟩⟩,⟨⟨Z912,(R Z4831 u72 72),Z912,Z912⟩,⟨(R u48 Z2039 48),Z5340,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2984,Z7040,Z2984,Z2984⟩,⟨(R (R Z3981 u20 20) u72 72),Z7850,(R (R Z3981 u20 20) u72 72),(R (R Z3981 u20 20) u72 72)⟩⟩,⟨⟨Z1135,(R Z4954 u76 76),Z1135,Z1135⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z5529,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R u127 Z3164 127),(R Z7177 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4154 u78 78) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4172 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1168,(R Z4961 u76 76),Z1168,Z1168⟩,⟨Z2315,(R Z5554 u102 102),Z2315,Z2315⟩,⟨Z3184,Z7195,Z3184,Z3184⟩⟩,⟨⟨(R u65 Z226 65),Z4396,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 (R u92 Z1431 92) 96),(R Z5094 u78 78),(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨(R u49 Z2544 49),Z6738,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3464,Z7379,Z3464,Z3464⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4750 u72 72) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u100 Z1848 100),(R Z5222 u20 20),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u118 Z2801 118),Z6922,(R u118 Z2801 118),(R u118 Z2801 118)⟩,⟨Z3719,Z7589,Z3719,Z3719⟩⟩,⟨⟨Z935,(R Z4841 u72 72),Z935,Z935⟩,⟨(R u48 Z2050 48),Z5351,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2994,Z7047,Z2994,Z2994⟩,(R Z3988 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4220 u20 20) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1260,(R Z4995 u76 76),Z1260,Z1260⟩,⟨(R u48 Z2352 48),Z5586,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3253 127),Z7224,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4464,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1499 u77 77) u95 95),(R Z5119 u78 78),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨(R u49 Z2595 49),(R Z6799 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3521,Z7449,Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R Z4770 u20 20) u72 72),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z1875,(R (R Z5249 u20 20) u102 102),Z1875,Z1875⟩,⟨(R u127 Z2847 127),(R Z6951 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3771,(R Z7694 u94 94),Z3771,Z3771⟩⟩,⟨⟨Z999,(R Z4896 u72 72),Z999,Z999⟩,⟨Z2125,Z5402,Z2125,Z2125⟩,⟨Z3016,(R Z7085 u88 88),Z3016,Z3016⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4262,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1295,(R Z5040 u76 76),Z1295,Z1295⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z5794 u102 102),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3325,Z7264,Z3325,Z3325⟩⟩,⟨⟨Z369,Z4628,Z369,Z369⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5173 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2658,Z6847,Z2658,Z2658⟩,⟨Z3566,(R (R Z7521 u88 88) u94 94),Z3566,Z3566⟩⟩,⟨⟨(R Z693 u16 16),(R Z4791 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1933,(R Z5296 u20 20),Z1933,Z1933⟩,⟨Z2912,(R Z6986 u94 94),Z2912,Z2912⟩,⟨Z3848,Z7742,Z3848,Z3848⟩⟩,⟨⟨Z1053,(R (R Z4918 u76 76) u78 78),Z1053,Z1053⟩,⟨Z2156,Z5437,Z2156,Z2156⟩,⟨Z3073,(R Z7118 u94 94),Z3073,Z3073⟩,(R Z4068 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4320,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1329 92),(R (R Z5067 u20 20) u78 78),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨(R u113 Z2526 113),Z5860,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,(R Z7313 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z459,Z4724,Z459,Z459⟩,⟨(R Z1763 u102 102),(R Z5201 u20 20),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6900,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3644,(R Z7545 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z864,(R (R Z4817 u72 72) u102 102),Z864,Z864⟩,⟨Z2015,Z5326,Z2015,Z2015⟩,⟨(R u113 Z2958 113),Z7015,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3880,Z7781,Z3880,Z3880⟩⟩,⟨⟨Z1090,(R Z4939 u76 76),Z1090,Z1090⟩,⟨Z2187,(R Z5512 u102 102),Z2187,Z2187⟩,⟨(R u63 Z3137 63),Z7148,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R Z4124 u20 20) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4186 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1180 u71 71) u88 88) u95 95),(R Z4966 u76 76),(R (R (R Z1180 u71 71) u88 88) u95 95),(R (R (R Z1180 u71 71) u88 88) u95 95)⟩,⟨Z2326,Z5563,Z2326,Z2326⟩,⟨Z3200,(R Z7205 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z247,Z4411,Z247,Z247⟩,⟨Z1447,(R Z5102 u78 78),Z1447,Z1447⟩,⟨(R u49 Z2551 49),Z6751,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,(R (R Z7400 u88 88) u94 94),Z3489,Z3489⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4754 u72 72) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5228 u20 20),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6931,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩,⟨Z3733,Z7604,Z3733,Z3733⟩⟩,⟨⟨Z949,(R (R Z4869 u72 72) u102 102),Z949,Z949⟩,⟨Z2083,(R Z5383 u102 102),Z2083,Z2083⟩,⟨Z3001,(R Z7054 u88 88),Z3001,Z3001⟩,(R Z3995 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4236 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1271,(R (R Z5021 u76 76) u102 102),Z1271,Z1271⟩,⟨Z2358,(R Z5624 u102 102),Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R Z7240 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4488,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1508,(R Z5125 u78 78),Z1508,Z1508⟩,⟨(R u49 Z2610 49),Z6814,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3542,(R (R Z7490 u88 88) u94 94),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4776 u20 20) u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1912,(R Z5256 u20 20),Z1912,Z1912⟩,⟨Z2855,(R Z6956 u88 88),Z2855,Z2855⟩,⟨Z3794,(R Z7708 u94 94),Z3794,Z3794⟩⟩,⟨⟨Z1006,(R Z4903 u72 72),Z1006,Z1006⟩,⟨Z2134,Z5417,Z2134,Z2134⟩,⟨(R u63 Z3025 63),(R Z7089 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4280 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1305,(R Z5049 u76 76),Z1305,Z1305⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R Z5800 u102 102),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨Z3351,Z7274,Z3351,Z3351⟩⟩,⟨⟨(R Z378 u16 16),Z4648,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5182 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6870,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3579,(R Z7525 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z731 15),(R Z4796 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1942,(R Z5302 u20 20),Z1942,Z1942⟩,⟨(R u49 Z2921 49),Z6993,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3859,Z7748,Z3859,Z3859⟩⟩,⟨⟨Z1072,(R (R Z4922 u20 20) u76 76),Z1072,Z1072⟩,⟨(R u108 Z2166 108),Z5453,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u92 Z3101 92),(R Z7125 u94 94),(R u92 Z3101 92),(R u92 Z3101 92)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨Z152,Z4340,Z152,Z152⟩,⟨Z1341,(R (R Z5072 u20 20) u78 78),Z1341,Z1341⟩,⟨(R u113 Z2530 113),(R Z6373 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3436,(R Z7321 u94 94),Z3436,Z3436⟩⟩,⟨⟨Z471,(R (R Z4735 u72 72) u76 76),Z471,Z471⟩,⟨(R Z1788 u36 36),(R Z5206 u20 20),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),Z6904,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3651,(R Z7551 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R Z888 u20 20),(R Z4821 u72 72),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z2028 u71 71) u111 111),Z5332,(R (R Z2028 u71 71) u111 111),(R (R Z2028 u71 71) u111 111)⟩,⟨Z2969,Z7021,Z2969,Z2969⟩,⟨Z3885,Z7812,Z3885,Z3885⟩⟩,⟨⟨(R u118 Z1109 118),(R Z4946 u76 76),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u108 Z2217 108),Z5518,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3149,Z7157,Z3149,Z3149⟩,(R Z4133 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4191 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1198,(R Z4972 u76 76),Z1198,Z1198⟩,⟨(R (R Z2343 u77 77) u111 111),Z5571,(R (R Z2343 u77 77) u111 111),(R (R Z2343 u77 77) u111 111)⟩,⟨(R u118 Z3211 118),(R Z7211 u88 88),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z263,Z4420,Z263,Z263⟩,⟨Z1468,(R Z5108 u78 78),Z1468,Z1468⟩,⟨(R u113 Z2571 113),Z6763,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3496,(R Z7434 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4760 u72 72) u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5233 u20 20),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u63 Z2820 63),Z6939,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3759,Z7617,Z3759,Z3759⟩⟩,⟨⟨Z961,(R Z4880 u72 72),Z961,Z961⟩,⟨Z2107,(R Z5388 u102 102),Z2107,Z2107⟩,⟨Z3007,Z7061,Z3007,Z3007⟩,(R Z3999 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4248 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1282,(R (R Z5027 u76 76) u102 102),Z1282,Z1282⟩,⟨(R u48 Z2362 48),Z5642,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7247 u94 94),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4592 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1518,(R (R Z5157 u78 78) u102 102),Z1518,Z1518⟩,⟨(R u113 Z2632 113),(R Z6835 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3550,(R Z7498 u88 88),Z3550,Z3550⟩⟩,⟨⟨Z643,(R (R Z4781 u20 20) u72 72),Z643,Z643⟩,⟨(R Z1920 u102 102),(R (R Z5280 u20 20) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2878,Z6965,Z2878,Z2878⟩,⟨Z3826,(R Z7717 u94 94),Z3826,Z3826⟩⟩,⟨⟨(R u92 Z1016 92),(R (R Z4907 u76 76) u78 78),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2142,Z5424,Z2142,Z2142⟩,⟨(R u127 Z3050 127),(R Z7096 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4056 u20 20) u76 76)⟩⟩,⟨⟨⟨Z88,Z4306,Z88,Z88⟩,⟨(R Z1311 u28 28),(R (R Z5057 u20 20) u78 78),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u48 (R (R Z2478 u16 16) u47 47) 48),(R Z5808 u102 102),(R u48 (R (R Z2478 u16 16) u47 47) 48),(R u48 (R (R Z2478 u16 16) u47 47) 48)⟩,⟨Z3378,Z7282,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z414 1),Z4668,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1729,(R Z5190 u78 78),Z1729,Z1729⟩,⟨(R u100 Z2689 100),Z6886,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3613,(R Z7532 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4800 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,(R Z5312 u20 20),Z1977,Z1977⟩,⟨(R u113 Z2940 113),Z6998,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3866,Z7755,Z3866,Z3866⟩⟩,⟨⟨Z1077,(R (R (R Z4928 u20 20) u76 76) u102 102),Z1077,Z1077⟩,⟨(R u108 Z2174 108),(R Z5479 u102 102),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u92 Z3112 92),Z7131,(R u92 Z3112 92),(R u92 Z3112 92)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4360,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u92 Z1369 92),(R Z5080 u78 78),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2534 113),(R Z6720 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R Z7349 u94 94),Z3452,Z3452⟩⟩,⟨⟨Z478,(R (R Z4739 u72 72) u76 76),Z478,Z478⟩,⟨(R u100 Z1798 100),(R Z5210 u20 20),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u118 Z2781 118),Z6909,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3680,(R Z7563 u88 88),Z3680,Z3680⟩⟩,⟨⟨Z903,(R Z4826 u72 72),Z903,Z903⟩,⟨Z2033,Z5337,Z2033,Z2033⟩,⟨Z2978,Z7033,Z2978,Z2978⟩,⟨(R (R Z3976 u72 72) u76 76),Z7827,(R (R Z3976 u72 72) u76 76),(R (R Z3976 u72 72) u76 76)⟩⟩,⟨⟨Z1129,(R Z4951 u76 76),Z1129,Z1129⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5524,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3154 127),Z7169,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4140 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4199 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z4978 u76 76),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2348,Z5579,Z2348,Z2348⟩,⟨(R u63 Z3237 63),Z7217,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z270,Z4444,Z270,Z270⟩,⟨(R (R (R Z1494 u77 77) u94 94) u95 95),(R Z5113 u78 78),(R (R (R Z1494 u77 77) u94 94) u95 95),(R (R (R Z1494 u77 77) u94 94) u95 95)⟩,⟨(R u113 Z2575 113),(R Z6782 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3503,(R Z7440 u94 94),Z3503,Z3503⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4766 u72 72) u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u100 Z1867 100),(R Z5241 u20 20),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u127 Z2837 127),(R Z6946 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3763,Z7631,Z3763,Z3763⟩⟩,⟨⟨Z966,(R Z4887 u72 72),Z966,Z966⟩,⟨Z2115,Z5395,Z2115,Z2115⟩,⟨Z3012,Z7072,Z3012,Z3012⟩,(R Z4003 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4257,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1287,(R Z5034 u76 76),Z1287,Z1287⟩,⟨Z2366,(R Z5679 u102 102),Z2366,Z2366⟩,⟨Z3319,Z7253,Z3319,Z3319⟩⟩,⟨⟨Z359,(R Z4612 u102 102),Z359,Z359⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5162 u78 78) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6840,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3557,(R (R Z7514 u88 88) u94 94),Z3557,Z3557⟩⟩,⟨⟨Z689,(R Z4785 u72 72),Z689,Z689⟩,⟨Z1926,(R Z5285 u20 20),Z1926,Z1926⟩,⟨(R u118 Z2886 118),(R Z6982 u94 94),(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3831,Z7734,Z3831,Z3831⟩⟩,⟨⟨Z1046,(R (R Z4913 u76 76) u78 78),Z1046,Z1046⟩,⟨Z2146,Z5429,Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z7101,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4314,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u92 Z1318 92),(R (R Z5061 u20 20) u78 78),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R u49 Z2514 49),(R Z5815 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,(R Z7296 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z440 65),Z4692,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1735 u36 36),(R Z5195 u20 20),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2695,Z6894,Z2695,Z2695⟩,⟨Z3637,(R Z7539 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4811 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2001 u47 47),Z5319,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2952 113),Z7009,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3874,Z7767,Z3874,Z3874⟩⟩,⟨⟨Z1082,(R (R Z4934 u20 20) u76 76),Z1082,Z1082⟩,⟨(R u108 Z2178 108),Z5506,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3126 63),Z7138,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4117 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4374,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1393 u75 75) u95 95),(R Z5086 u78 78),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R u113 Z2539 113),Z6727,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3458,Z7358,Z3458,Z3458⟩⟩,⟨⟨Z484,(R (R Z4745 u72 72) u76 76),Z484,Z484⟩,⟨Z1817,(R Z5216 u20 20),Z1817,Z1817⟩,⟨(R u118 Z2792 118),Z6914,(R u118 Z2792 118),(R u118 Z2792 118)⟩,⟨Z3691,(R Z7581 u94 94),Z3691,Z3691⟩⟩,⟨⟨Z913,(R Z4832 u72 72),Z913,Z913⟩,⟨Z2040,(R Z5343 u102 102),Z2040,Z2040⟩,⟨Z2987,(R Z7042 u94 94),Z2987,Z2987⟩,(R (R Z3982 u20 20) u72 72)⟩,⟨⟨Z1145,(R (R Z4957 u76 76) u102 102),Z1145,Z1145⟩,⟨Z2295,Z5530,Z2295,Z2295⟩,⟨(R u127 Z3165 127),Z7181,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4156 u78 78) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4180 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1176 u71 71) u88 88) u95 95),(R Z4963 u76 76),(R (R (R Z1176 u71 71) u88 88) u95 95),(R (R (R Z1176 u71 71) u88 88) u95 95)⟩,⟨(R Z2316 u47 47),(R Z5556 u102 102),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3190,Z7198,Z3190,Z3190⟩⟩,⟨⟨(R u65 Z227 65),Z4400,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R Z5097 u78 78),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨(R u49 Z2545 49),Z6742,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,Z7382,Z3465,Z3465⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z4751 u20 20) u72 72) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5223 u20 20),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6924,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩,⟨Z3721,Z7590,Z3721,Z3721⟩⟩,⟨⟨(R Z940 u20 20),(R Z4842 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2053 u36 36),(R Z5354 u102 102),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2995,Z7049,Z2995,Z2995⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4224 u20 20),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1262,(R Z4999 u76 76),Z1262,Z1262⟩,⟨Z2353,Z5592,Z2353,Z2353⟩,⟨(R u127 Z3254 127),Z7226,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4468,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1505,(R Z5121 u78 78),Z1505,Z1505⟩,⟨(R u49 Z2596 49),(R Z6802 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3525,Z7452,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4771 u20 20) u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1891,(R Z5251 u20 20),Z1891,Z1891⟩,⟨(R u127 Z2849 127),(R Z6952 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3773,(R Z7696 u94 94),Z3773,Z3773⟩⟩,⟨⟨Z1000,(R Z4897 u72 72),Z1000,Z1000⟩,⟨Z2128,Z5410,Z2128,Z2128⟩,⟨Z3017,(R Z7086 u88 88),Z3017,Z3017⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4266,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1296,(R Z5041 u76 76),Z1296,Z1296⟩,⟨(R (R (R Z2396 u78 78) u102 102) u112 112),(R Z5795 u102 102),(R (R (R Z2396 u78 78) u102 102) u112 112),(R (R (R Z2396 u78 78) u102 102) u112 112)⟩,⟨Z3327,Z7265,Z3327,Z3327⟩⟩,⟨⟨Z372,Z4632,Z372,Z372⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5175 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6853,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3572,(R Z7522 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R Z694 u16 16),(R Z4792 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1935,(R Z5297 u20 20),Z1935,Z1935⟩,⟨(R u49 Z2914 49),(R Z6988 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3849,Z7744,Z3849,Z3849⟩⟩,⟨⟨Z1057,(R (R Z4919 u76 76) u78 78),Z1057,Z1057⟩,⟨(R u108 Z2163 108),Z5440,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3082,(R Z7120 u94 94),Z3082,Z3082⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),Z4322,(R (R Z139 u71 71) u75 75),(R (R Z139 u71 71) u75 75)⟩,⟨(R u92 Z1330 92),(R (R Z5068 u20 20) u78 78),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R u113 Z2527 113),Z5872,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,(R Z7316 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z460,Z4732,Z460,Z460⟩,⟨Z1765,(R Z5202 u20 20),Z1765,Z1765⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6901,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3645,(R Z7546 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R Z885 u20 20),(R Z4818 u72 72),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2024 u111 111),Z5327,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2961,Z7016,Z2961,Z2961⟩,⟨Z3881,Z7799,Z3881,Z3881⟩⟩,⟨⟨Z1093,(R (R Z4943 u76 76) u102 102),Z1093,Z1093⟩,⟨Z2189,Z5513,Z2189,Z2189⟩,⟨(R u63 Z3138 63),Z7151,(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4126 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4188 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1185,(R Z4967 u76 76),Z1185,Z1185⟩,⟨Z2329,Z5564,Z2329,Z2329⟩,⟨(R Z3201 u54 54),(R Z7206 u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z256,Z4414,Z256,Z256⟩,⟨Z1452,(R Z5103 u78 78),Z1452,Z1452⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6753 u94 94),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3491,(R Z7401 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4755 u72 72) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5229 u20 20),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2806,(R Z6932 u88 88),Z2806,Z2806⟩,⟨Z3735,Z7608,Z3735,Z3735⟩⟩,⟨⟨Z950,(R (R Z4873 u72 72) u102 102),Z950,Z950⟩,⟨Z2084,(R Z5384 u102 102),Z2084,Z2084⟩,⟨Z3002,Z7055,Z3002,Z3002⟩,(R Z3996 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4241 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1273,(R (R Z5022 u76 76) u102 102),Z1273,Z1273⟩,⟨(R u48 Z2359 48),Z5635,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3266 63),(R Z7241 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4496,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1509,(R Z5126 u78 78),Z1509,Z1509⟩,⟨(R u113 Z2621 113),Z6817,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3545,(R Z7491 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4777 u20 20) u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1913,(R (R Z5277 u20 20) u102 102),Z1913,Z1913⟩,⟨Z2859,(R Z6958 u88 88),Z2859,Z2859⟩,⟨Z3799,(R Z7711 u94 94),Z3799,Z3799⟩⟩,⟨⟨(R u92 Z1010 92),(R (R (R Z4904 u20 20) u76 76) u78 78),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2135,Z5418,Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R Z7091 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4284,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1306,(R Z5050 u76 76),Z1306,Z1306⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),(R Z5801 u102 102),(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨Z3352,Z7275,Z3352,Z3352⟩⟩,⟨⟨Z406,Z4652,Z406,Z406⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5184 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2679 100),Z6873,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3589,(R Z7527 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z732 15),(R Z4797 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1945 u54 54),(R Z5304 u20 20),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u49 Z2926 49),Z6994,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3860,Z7750,Z3860,Z3860⟩⟩,⟨⟨Z1074,(R (R Z4923 u20 20) u76 76),Z1074,Z1074⟩,⟨Z2167,(R Z5473 u102 102),Z2167,Z2167⟩,⟨(R u92 Z3106 92),(R Z7127 u94 94),(R u92 Z3106 92),(R u92 Z3106 92)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4344,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1363 u28 28),(R Z5074 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2531 113),Z6713,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3437,Z7328,Z3437,Z3437⟩⟩,⟨⟨Z472,(R (R Z4736 u72 72) u76 76),Z472,Z472⟩,⟨(R Z1789 u36 36),(R Z5207 u20 20),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6906 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3661,(R Z7553 u88 88),Z3661,Z3661⟩⟩,⟨⟨Z889,(R Z4823 u72 72),Z889,Z889⟩,⟨(R (R Z2029 u71 71) u111 111),Z5333,(R (R Z2029 u71 71) u111 111),(R (R Z2029 u71 71) u111 111)⟩,⟨Z2975,Z7023,Z2975,Z2975⟩,⟨(R Z3902 u78 78),Z7814,(R Z3902 u78 78),(R Z3902 u78 78)⟩⟩,⟨⟨(R u118 Z1112 118),(R Z4947 u76 76),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u108 Z2218 108),Z5519,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3151 127),Z7159,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4134 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4192 u20 20),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z4973 u76 76),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R (R Z2344 u77 77) u111 111),Z5572,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨(R u118 Z3220 118),(R Z7212 u88 88),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z265,Z4424,Z265,Z265⟩,⟨Z1470,(R Z5109 u78 78),Z1470,Z1470⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6765 u88 88),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3498,(R Z7435 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4761 u72 72) u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5234 u20 20),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u63 Z2821 63),Z6942,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3760,Z7622,Z3760,Z3760⟩⟩,⟨⟨Z962,(R Z4881 u72 72),Z962,Z962⟩,⟨Z2108,(R Z5389 u102 102),Z2108,Z2108⟩,⟨Z3008,Z7062,Z3008,Z3008⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4250 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1283,(R (R Z5028 u76 76) u102 102),Z1283,Z1283⟩,⟨(R u48 Z2363 48),Z5650,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7249,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z354,(R Z4596 u102 102),Z354,Z354⟩,⟨Z1519,(R (R Z5158 u78 78) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2633 113),(R Z6836 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3551,(R Z7500 u88 88),Z3551,Z3551⟩⟩,⟨⟨Z676,(R (R Z4782 u20 20) u72 72),Z676,Z676⟩,⟨(R Z1922 u102 102),(R (R Z5282 u20 20) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2880 u54 54),Z6967,(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z3828,(R Z7719 u94 94),Z3828,Z3828⟩⟩,⟨⟨(R Z1019 u88 88),(R (R Z4908 u76 76) u78 78),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2143,Z5425,Z2143,Z2143⟩,⟨(R u127 Z3056 127),Z7097,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4057 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4308,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1314 u28 28),(R (R Z5058 u20 20) u78 78),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R u48 (R (R (R Z2479 u16 16) u44 44) u47 47) 48),(R Z5809 u102 102),(R u48 (R (R (R Z2479 u16 16) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u16 16) u44 44) u47 47) 48)⟩,⟨Z3380,Z7287,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z415 1),Z4672,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1730,(R Z5192 u78 78),Z1730,Z1730⟩,⟨(R u100 Z2690 100),(R Z6887 u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3620,(R Z7535 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4804 u72 72) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1978,Z5313,Z1978,Z1978⟩,⟨(R u113 Z2943 113),Z7000,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3868,Z7758,Z3868,Z3868⟩⟩,⟨⟨Z1078,(R (R Z4929 u20 20) u76 76),Z1078,Z1078⟩,⟨(R u108 Z2175 108),Z5481,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 (R u92 Z3113 92) 108),Z7133,(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4364,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u92 Z1371 92),(R Z5081 u78 78),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u113 Z2535 113),Z6721,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3454,Z7354,Z3454,Z3454⟩⟩,⟨⟨Z480,(R (R (R Z4742 u72 72) u76 76) u102 102),Z480,Z480⟩,⟨(R u100 Z1799 100),(R (R Z5213 u20 20) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u118 Z2783 118),Z6910,(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3682,(R Z7565 u88 88),Z3682,Z3682⟩⟩,⟨⟨Z905,(R (R Z4829 u72 72) u102 102),Z905,Z905⟩,⟨Z2034,Z5338,Z2034,Z2034⟩,⟨Z2980,Z7035,Z2980,Z2980⟩,⟨(R (R Z3978 u72 72) u78 78),Z7829,(R (R Z3978 u72 72) u78 78),(R (R Z3978 u72 72) u78 78)⟩⟩,⟨⟨Z1130,(R Z4952 u76 76),Z1130,Z1130⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5526,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3162 127),Z7171,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4200 u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1235,(R Z4984 u76 76),Z1235,Z1235⟩,⟨(R u48 Z2349 48),Z5580,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 Z3238 63),Z7218,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4448,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5114 u78 78),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2576 113),Z6789,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3505,(R Z7441 u94 94),Z3505,Z3505⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4767 u72 72) u78 78),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1871,(R Z5244 u20 20),Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R (R Z6948 u88 88) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3764,(R Z7689 u94 94),Z3764,Z3764⟩⟩,⟨⟨Z967,(R Z4888 u72 72),Z967,Z967⟩,⟨Z2116,Z5396,Z2116,Z2116⟩,⟨Z3013,Z7081,Z3013,Z3013⟩,(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4258,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1288,(R Z5035 u76 76),Z1288,Z1288⟩,⟨Z2367,Z5707,Z2367,Z2367⟩,⟨Z3320,Z7254,Z3320,Z3320⟩⟩,⟨⟨Z363,(R Z4616 u102 102),Z363,Z363⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5163 u78 78) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,Z6841,Z2645,Z2645⟩,⟨Z3559,(R (R Z7515 u88 88) u94 94),Z3559,Z3559⟩⟩,⟨⟨Z690,(R Z4786 u72 72),Z690,Z690⟩,⟨Z1928,(R Z5289 u20 20),Z1928,Z1928⟩,⟨(R u118 Z2888 118),(R Z6983 u94 94),(R u118 Z2888 118),(R u118 Z2888 118)⟩,⟨Z3832,Z7735,Z3832,Z3832⟩⟩,⟨⟨Z1048,(R (R Z4914 u76 76) u78 78),Z1048,Z1048⟩,⟨Z2153,Z5430,Z2153,Z2153⟩,⟨(R u127 Z3063 127),Z7103,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4061 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4315,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1322,(R (R (R Z5064 u20 20) u78 78) u102 102),Z1322,Z1322⟩,⟨(R u49 Z2518 49),(R Z5816 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,(R (R Z7309 u88 88) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z441 65),Z4700,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1736 u36 36),(R Z5196 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2717 49),Z6895,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3639,(R Z7540 u88 88),Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4812 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2002 u47 47),Z5320,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2953 113),Z7010,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3875,Z7769,Z3875,Z3875⟩⟩,⟨⟨Z1084,(R (R Z4936 u20 20) u76 76),Z1084,Z1084⟩,⟨Z2179,Z5507,Z2179,Z2179⟩,⟨(R u63 Z3127 63),Z7141,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4119 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4376,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 (R u92 Z1421 92) 96),(R Z5088 u78 78),(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨(R u113 Z2540 113),Z6731,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,Z7361,Z3460,Z3460⟩⟩,⟨⟨Z485,(R (R Z4746 u72 72) u76 76),Z485,Z485⟩,⟨(R u100 Z1845 100),(R Z5219 u20 20),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u118 Z2794 118),Z6916,(R u118 Z2794 118),(R u118 Z2794 118)⟩,⟨Z3697,(R Z7584 u94 94),Z3697,Z3697⟩⟩,⟨⟨Z914,(R Z4835 u72 72),Z914,Z914⟩,⟨(R u48 Z2044 48),Z5345,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2989,Z7043,Z2989,Z2989⟩,(R (R Z3983 u20 20) u72 72)⟩,⟨⟨Z1148,(R Z4958 u76 76),Z1148,Z1148⟩,⟨Z2300,(R Z5551 u102 102),Z2300,Z2300⟩,⟨(R u127 Z3166 127),Z7184,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4160 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28585 ok28585)
