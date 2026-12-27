import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s26425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211609) (lf 57349) (lf 57349)) (node (lf 1564833) (lf 9150449851752004452406) (lf 1564833) (lf 1564833)) (node (lf 1564859) (lf 801715505831755784) (lf 1564859) (lf 1564859)) (node (lf 2023655) (lf 945866977925791818) (lf 2023655) (lf 2023655))) (node (node (lf 110510650499207) (lf 98966985670700) (lf 110510650499207) (lf 110510650499207)) (node (lf 22542605918217) (lf 74773166751752) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460469257547055112) (lf 990868890010189836) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16712114419)) (node (node (lf 44531361882121) (lf 810731499300421656) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412517) (lf 122606687223846) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434573) (lf 7453331372673524531236) (lf 62127843434573) (lf 62127843434573)) (lf 909407)) (node (node (lf 84122774184073) (lf 98963563118632) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542185) (lf 108858027147334) (lf 35737953542185) (lf 35737953542185)) (node (lf 120410684874907) (lf 846774592386596914) (lf 120410684874907) (lf 120410684874907)) (lf 3326245))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 4362346513) (lf 123158188130368) (lf 4362346513) (lf 4362346513)) (node (lf 581699) (lf 891787498379329544) (lf 581699) (lf 581699)) (lf 1958123)) (node (node (lf 9597722763) (lf 123157382455348) (lf 9597722763) (lf 9597722763)) (node (lf 129204361715851) (lf 122604942393356) (lf 129204361715851) (lf 129204361715851)) (node (lf 129206509478091) (lf 7231952420594004721684) (lf 129206509478091) (lf 129206509478091)) (lf 16577880279)) (node (node (lf 10403094675) (lf 7527136356769936703512) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025331) (lf 1099000916034355242) (lf 134702591025331) (lf 134702591025331)) (node (lf 102158438020456222074355730) (lf 9002902910864219226148) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 9445859000902036996286)) (node (node (lf 6107389979) (lf 123159932780584) (lf 6107389979) (lf 6107389979)) (node (lf 106115288703129) (lf 115455096930384) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832853197) (lf 8117414170323392626744) (lf 14832853197) (lf 14832853197)) (lf 3522863))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 1400995) (lf 1117015866581385292) (lf 1400995) (lf 1400995)) (node (lf 13758931077) (lf 6272640659568023879692) (lf 13758931077) (lf 13758931077)) (lf 16040943791)) (node (node (lf 81000833945388945089052676) (lf 136354475565176) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 81370236452884) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921869) (lf 6789149506826970382372) (lf 44535388921869) (lf 44535388921869)) (lf 17249018101)) (node (node (lf 12147925139) (lf 900805692213264412) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 1004411580903374904) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443482261) (lf 6936777503711955402790) (lf 16443482261) (lf 16443482261)) (lf 3293443)) (node (node (lf 51131384569869) (lf 123159127375916) (lf 51131384569869) (lf 51131384569869)) (node (lf 102816351084699) (lf 134155384815704) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 945857082723811384) (lf 778319) (lf 778319)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 89620667007004) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 1004384089891045384) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093634) (lf 846753701128798220) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16443662547)) (node (node (lf 918820095354028164) (lf 1008919575892967440) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 100617462112403) (lf 1004413778584485924) (lf 100617462112403) (lf 100617462112403)) (node (lf 13758931085) (lf 7305712384087305895972) (lf 13758931085) (lf 13758931085)) (lf 2056437)) (node (node (lf 12282159251) (lf 8043708243428550230044) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 1004423675799896124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 6936804527508742930474) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195157)) (node (node (lf 6936696433977169445004) (lf 1008908583192444980) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 33538661785629) (lf 6936714436824497684488) (lf 33538661785629) (lf 33538661785629)) (node (lf 106994141370981130044981282) (lf 891820483728162884) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244363)))) (node (node (node (node (lf 548869) (lf 3178845) (lf 548869) (lf 548869)) (node (lf 1564827) (lf 123157517041718) (lf 1564827) (lf 1564827)) (node (lf 11806208975238779568160) (lf 7231952413996934955016) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 990902974870650954) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187370117) (lf 15033720876) (lf 110511187370117) (lf 110511187370117)) (node (lf 1333096278779019300) (lf 1099000913752653832) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 13490495625) (lf 7231862348601457147924) (lf 13490495625) (lf 13490495625)) (lf 2040053)) (node (node (lf 10035389081661512712200) (lf 6715398552731947221016) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 64325524332597) (lf 1098969576328912934) (lf 64325524332597) (lf 64325524332597)) (node (lf 62127843434513) (lf 9002857874867945439268) (lf 62127843434513) (lf 62127843434513)) (lf 2105583)) (node (node (lf 101715631349909) (lf 1116992771199516712) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279119913) (lf 108858027212870) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675162) (lf 9002893911361545863218) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326247))) (node (node (node (lf 1089541) (lf 3195253) (lf 1089541) (lf 1089541)) (node (lf 15100813469) (lf 1008919579651063880) (lf 15100813469) (lf 15100813469)) (node (lf 1630403) (lf 1098953083654373384) (lf 1630403) (lf 1630403)) (lf 16040943819)) (node (node (lf 11476787339) (lf 123157785894970) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578863022218) (lf 1004423672578670604) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 129206375243915) (lf 828743701202665492) (lf 129206375243915) (lf 129206375243915)) (lf 16577650871)) (node (node (lf 14161207443) (lf 1008918476918194200) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573477) (lf 1004411580500721714) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309248211) (lf 9002920925262728740900) (lf 16309248211) (lf 16309248211)) (lf 2105593)) (node (node (lf 14698127515) (lf 819754091852234796) (lf 14698127515) (lf 14698127515)) (node (lf 864792845495992472) (lf 120952655151184) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14832853149) (lf 882806687940509752) (lf 14832853149) (lf 14832853149)) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 24741763391493) (lf 123159127654478) (lf 24741763391493) (lf 24741763391493)) (node (lf 56630687883271) (lf 765688907835981836) (lf 56630687883271) (lf 56630687883271)) (lf 1076488969238724782)) (node (node (lf 81000834017453136398098436) (lf 810727101253877776) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12886327440) (lf 122605479329812) (lf 12886327440) (lf 12886327440)) (node (lf 51132727140421) (lf 747687703466000420) (lf 51132727140421) (lf 51132727140421)) (lf 1153058410315284664)) (node (node (lf 10537312389) (lf 1008906382558543900) (lf 10537312389) (lf 10537312389)) (node (lf 9002857885867424645268) (lf 1004418177973239864) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134155184259220) (lf 7231952430489609371686) (lf 134155184259220) (lf 134155184259220)) (lf 3260681)) (node (node (lf 85837127663781805736230924) (lf 7379508373079091216430) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150620029082) (lf 6051162634893771505672) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 9002893916859104002108) (lf 1827023) (lf 1827023)) (lf 3227973))) (node (node (node (lf 13356032135) (lf 837759151358033948) (lf 13356032135) (lf 13356032135)) (node (lf 56628540153895) (lf 1004403881100640264) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 882782498147827724) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16846315731)) (node (node (lf 5301985295) (lf 123154966904848) (lf 5301985295) (lf 5301985295)) (node (lf 8929043885775664726162) (lf 1004418176631062564) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523139655) (lf 801730899531415588) (lf 44535523139655) (lf 44535523139655)) (lf 17248985309)) (node (node (lf 14429905047) (lf 1008926173768138780) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 1004411581708681284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106505241) (lf 7231970447087142141994) (lf 48934106505241) (lf 48934106505241)) (lf 3375385)) (node (node (lf 8117414155484147122316) (lf 900818889037381684) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107381) (lf 738665111048454152) (lf 12685107381) (lf 12685107381)) (node (lf 1892515) (lf 909834882774548548) (lf 1892515) (lf 1892515)) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 1008918479199895610) (lf 1826967) (lf 1826967)) (node (lf 11806492703664705568800) (lf 7231970428395444469768) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16711999689) (lf 134148203937872) (lf 16711999689) (lf 16711999689))) (node (node (lf 900799099506311300) (lf 810743601377476654) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32438747504683) (lf 1004396184787566604) (lf 32438747504683) (lf 32438747504683)) (node (lf 50032947060747) (lf 6789149498030877360148) (lf 50032947060747) (lf 50032947060747)) (lf 2023543)) (node (node (lf 10805715085) (lf 7379508360984463310872) (lf 10805715085) (lf 10805715085)) (node (lf 33538661720085) (lf 1004411579963850794) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843385361) (lf 882795692824231972) (lf 62127843385361) (lf 62127843385361)) (lf 2056431)) (node (node (lf 720660063086346376) (lf 123158187737128) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 66524816023577) (lf 1099000917913403462) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398229021) (lf 97862441107506) (lf 51133398229021) (lf 51133398229021)) (lf 3506473))) (node (node (node (lf 1409392645) (lf 3342709) (lf 1409392645) (lf 1409392645)) (node (lf 15100813457) (lf 123158725001288) (lf 15100813457) (lf 15100813457)) (node (lf 11953940561512800755778) (lf 666609716570521612) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 15772246187)) (node (node (lf 13624500363) (lf 123158994116684) (lf 13624500363) (lf 13624500363)) (node (lf 33538124898317) (lf 1004393986301149204) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634058124478226456770) (lf 846758099712180244) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 70926621122649)) (node (node (lf 1220629) (lf 1008926173499703320) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 1004418177570586674) (lf 134702859493557) (lf 134702859493557)) (node (lf 14832787653) (lf 1098968476817162276) (lf 14832787653) (lf 14832787653)) (lf 17249018049)) (node (node (lf 14698111115) (lf 123157516566572) (lf 14698111115) (lf 14698111115)) (node (lf 1116998273120764056) (lf 115455096979538) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 15101305037) (lf 891813887195267128) (lf 15101305037) (lf 15101305037)) (lf 3359035))) (node (node (node (lf 1105927) (lf 123154966274064) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044227608610) (lf 123159664525398) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217821732469624815622) (lf 6936804511016068513804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1657395039200723024)) (node (node (lf 86321394720901) (lf 7379508356586416799760) (lf 86321394720901) (lf 86321394720901)) (node (lf 1573008) (lf 1004393987374891044) (lf 1573008) (lf 1573008)) (node (lf 121509793849541) (lf 6936741473815424745508) (lf 121509793849541) (lf 121509793849541)) (lf 2056427)) (node (node (lf 1237015) (lf 1008911880116764700) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 1099000916973879352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 846767995316830246) (lf 1761367) (lf 1761367)) (lf 3244301)) (node (node (lf 103914386186381) (lf 1008918478394589230) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026797) (lf 630578719991365640) (lf 35738222026797) (lf 35738222026797)) (node (lf 140752589668512) (lf 909830484728037436) (lf 140752589668512) (lf 140752589668512)) (lf 3162439))) (node (node (node (lf 22541666230281) (lf 1116982328255512604) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 891787499385962504) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 7748524300655548481548) (lf 40136939708425) (lf 40136939708425)) (lf 2007157)) (node (node (lf 13892722831) (lf 9150287705672744402968) (lf 13892722831) (lf 13892722831)) (node (lf 33538930286643) (lf 1099000915631702052) (lf 33538930286643) (lf 33538930286643)) (node (lf 113813078204559) (lf 7231952429390097743908) (lf 113813078204559) (lf 113813078204559)) (lf 2007229)) (node (node (lf 31337759285257) (lf 102258474057768) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813337) (lf 122608700489796) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549287205854838808) (lf 9002857878166480322602) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3391773)) (node (node (lf 778273) (lf 1008919578308886580) (lf 778273) (lf 778273)) (node (lf 12953559197) (lf 747672310840082440) (lf 12953559197) (lf 12953559197)) (node (lf 1990819) (lf 1098986069003206724) (lf 1990819) (lf 1990819)) (lf 3195219)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 2214830105) (lf 1008918479602548800) (lf 2214830105) (lf 2214830105)) (node (lf 12953526433) (lf 7305793433487435923464) (lf 12953526433) (lf 12953526433)) (lf 16644882632)) (node (node (lf 1138699) (lf 1116988376039227438) (lf 1138699) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 1004410478438940684) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99740291179273090748661770) (lf 801722102901522452) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16712130803)) (node (node (lf 3422724115) (lf 7527091320773662916632) (lf 3422724115) (lf 3422724115)) (node (lf 93089501971846011145191444) (lf 1004418177033715754) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12470512453668972421186) (lf 891802891542118436) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2023647)) (node (node (lf 828750302635262088) (lf 123158993141800) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 136901614297269) (lf 122609103208522) (lf 136901614297269) (lf 136901614297269)) (node (lf 1567303803656044572) (lf 9003001997752602951730) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 352291) (lf 1008923977966075980) (lf 352291) (lf 352291)) (node (lf 11953940561512599404548) (lf 738667310071709708) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7584211023)) (node (node (lf 24740957921293) (lf 123159665205334) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 1004406080929234964) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8634058124478159274122) (lf 990873288056700948) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13872528070710259286072)) (node (node (lf 10182836929063844724740) (lf 810733698323644444) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 1098976173398679602) (lf 103915996881045) (lf 103915996881045)) (node (lf 14161584277) (lf 1098968476817227812) (lf 14161584277) (lf 14161584277)) (lf 3219847)) (node (node (lf 51129505521685) (lf 123158187737132) (lf 51129505521685) (lf 51129505521685)) (node (lf 94905178124558541550600218) (lf 1098993765584724050) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832738461) (lf 945857082321141816) (lf 14832738461) (lf 14832738461)) (lf 3408193))) (node (node (node (lf 9597689991) (lf 89620398571544) (lf 9597689991) (lf 9597689991)) (node (lf 12080947362) (lf 1117012562409291866) (lf 12080947362) (lf 12080947362)) (node (lf 113812943986823) (lf 828739303156154380) (lf 113812943986823) (lf 113812943986823)) (lf 7852679219)) (node (node (lf 702640716170477700) (lf 1008916277358034960) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 63225878470707) (lf 1004403882979688484) (lf 63225878470707) (lf 63225878470707)) (node (lf 121509793849485) (lf 8117333094534983532580) (lf 121509793849485) (lf 121509793849485)) (lf 16846315707)) (node (node (lf 10268893331) (lf 7600977378459460927516) (lf 10268893331) (lf 10268893331)) (node (lf 101717107859607) (lf 103360469008444) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 91265371340838) (lf 118211661586583) (lf 118211661586583)) (lf 3375377)) (node (node (lf 103914386137229) (lf 7379517383576880857140) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064438813) (lf 6125057697579801018376) (lf 33539064438813) (lf 33539064438813)) (node (lf 827427) (lf 1098981670956695612) (lf 827427) (lf 827427)) (lf 3342663))) (node (node (node (lf 79791760533807327459983364) (lf 100066497314856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035927981531652258) (lf 74773166686216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933703852101) (lf 945832893065330700) (lf 48933703852101) (lf 48933703852101)) (lf 13724918087124272316468)) (node (node (lf 13892706439) (lf 864774695634141208) (lf 13892706439) (lf 13892706439)) (node (lf 33538661834789) (lf 1004406082137194534) (lf 33538661834789) (lf 33538661834789)) (node (lf 1071978770998050958) (lf 828752497295687716) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1056879)) (node (node (lf 48932092846089) (lf 837768490630152232) (lf 48932092846089) (lf 48932092846089)) (node (lf 66524816023607) (lf 1004423676336767044) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825607806998102042) (lf 828760193877082162) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195173)) (node (node (lf 86441664369572614215221262) (lf 123157382823988) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516155) (lf 765686709349597192) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 990900775847329862) (lf 6778560549) (lf 6778560549)) (lf 3342675))))) (node (node (node (node (node (lf 90117) (lf 3277145) (lf 90117) (lf 90117)) (node (lf 1826977) (lf 1008916279908171830) (lf 1826977) (lf 1826977)) (node (lf 1564855) (lf 801715506368626696) (lf 1564855) (lf 1564855)) (node (lf 1892551) (lf 990902974870585418) (lf 1892551) (lf 1892551))) (node (node (lf 110511187370119) (lf 100066497314860) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833174537) (lf 122604674023432) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512069) (lf 6567779561946705330196) (lf 13490512069) (lf 13490512069)) (lf 136905641320629)) (node (node (lf 10035389073414974177288) (lf 819738698689380376) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64324987412501) (lf 1004418176765280294) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523155985) (lf 846766895268331556) (lf 44535523155985) (lf 44535523155985)) (lf 115457138689183988937637950)) (node (node (lf 101715094462613) (lf 864791188308672552) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542169) (lf 122608834707526) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003407855771) (lf 8117414167024857743410) (lf 138003407855771) (lf 138003407855771)) (lf 3162407))) (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (node (lf 10805813401) (lf 7600977402648716738632) (lf 10805813401) (lf 10805813401)) (node (lf 614467) (lf 891787498916200456) (lf 614467) (lf 614467)) (lf 2056427)) (node (node (lf 10403029131) (lf 837769597188259894) (lf 10403029131) (lf 10403029131)) (node (lf 837765199679471754) (lf 945832893937762316) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113813212455051) (lf 7305739396888977145876) (lf 113813212455051) (lf 113813212455051)) (lf 16577880247)) (node (node (lf 12013707411) (lf 1008911879848329240) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995749) (lf 1004403883919212594) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698602707) (lf 909817290051633188) (lf 14698602707) (lf 14698602707)) (lf 8658034801)) (node (node (lf 10537361555) (lf 15033303080) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184565) (lf 122609640030288) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810651) (lf 9002857885863061717048) (lf 1810651) (lf 1810651)) (lf 3162419))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 1008923978100293710) (lf 1466531) (lf 1466531)) (node (lf 918844288368394372) (lf 6936723446222775697420) (lf 918844288368394372) (lf 918844288368394372)) (lf 16040911055)) (node (node (lf 81000834017446539126980612) (lf 6641512492847125954576) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971407) (lf 122605479264276) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132458688581) (lf 6936723459416915230756) (lf 51132458688581) (lf 51132458688581)) (lf 141303956283577)) (node (node (lf 10537345173) (lf 123155771654172) (lf 10537345173) (lf 10537345173)) (node (lf 9002857885867424759956) (lf 1004413779926663224) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443285653) (lf 7231925408891845099558) (lf 16443285653) (lf 16443285653)) (lf 3350935)) (node (node (lf 85835946946058649289785356) (lf 123159664312364) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001260044443) (lf 1098999263142862940) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843423) (lf 1098979471933505592) (lf 1843423) (lf 1843423)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 783715955829489692) (lf 13355835527) (lf 13355835527)) (node (lf 30239724216359) (lf 1004392885984198664) (lf 30239724216359) (lf 30239724216359)) (node (lf 7896134315035445444742) (lf 846753701665669132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16443662515)) (node (node (lf 918820095555379332) (lf 1008923973939544080) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 133602945179827) (lf 90166329475108) (lf 133602945179827) (lf 133602945179827)) (node (lf 14832738445) (lf 7453286336677250744356) (lf 14832738445) (lf 14832738445)) (lf 2056413)) (node (node (lf 14429642899) (lf 1008919576698273820) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 1098981670956818492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 7231952432688632627242) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3277077)) (node (node (lf 8117288054694580748428) (lf 1008911881727377460) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557187765) (lf 7231862342004387381256) (lf 106115557187765) (lf 106115557187765)) (node (lf 1925351) (lf 891820484265033796) (lf 1925351) (lf 1925351)) (lf 3260747)))) (node (node (node (node (lf 90119) (lf 3244381) (lf 90119) (lf 90119)) (node (lf 1826971) (lf 7379562422871689527354) (lf 1826971) (lf 1826971)) (node (lf 11806492703664705601592) (lf 828737103596027912) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 115454627168336) (lf 16577781959) (lf 16577781959))) (node (node (lf 110511187435657) (lf 15033983020) (lf 110511187435657) (lf 110511187435657)) (node (lf 1333096278779019272) (lf 1004384090159480844) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 110514207752328) (lf 738671708118220820) (lf 110514207752328) (lf 110514207752328)) (lf 16712114357)) (node (node (lf 9731956877) (lf 1008901984243531800) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 1099000915765919782) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 7305793448880598712356) (lf 62127843418185) (lf 62127843418185)) (lf 2105567)) (node (node (lf 101715094446217) (lf 981886979388424232) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524279119897) (lf 122608834773062) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029609626) (lf 7748524321546269409330) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375401))) (node (node (node (lf 1409359877) (lf 3228021) (lf 1409359877) (lf 1409359877)) (node (lf 10805780625) (lf 1008923977697640520) (lf 10805780625) (lf 10805780625)) (node (lf 1663171) (lf 1098953083654438920) (lf 1663171) (lf 1663171)) (lf 16040943787)) (node (node (lf 13624270987) (lf 123158188548160) (lf 13624270987) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 1098955282677751820) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314800843) (lf 8117396136133673811988) (lf 129207314800843) (lf 129207314800843)) (lf 9150697582724241866934)) (node (node (lf 12013756563) (lf 1008919576429838360) (lf 12013756563) (lf 12013756563)) (node (lf 134702322573461) (lf 1004413779524010034) (lf 134702322573461) (lf 134702322573461)) (node (lf 14698569875) (lf 945846087204864036) (lf 14698569875) (lf 14698569875)) (lf 2105569)) (node (node (lf 12550627475) (lf 864790088797028396) (lf 12550627475) (lf 12550627475)) (node (lf 1116998273120780468) (lf 122610311200848) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101305037) (lf 8117450199120411656248) (lf 15101305037) (lf 15101305037)) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 55528357437477) (lf 1117015866715603022) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768226848834) (lf 765688908372852748) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 202318730371182)) (node (node (lf 86321394720907) (lf 123154966315024) (lf 86321394720907) (lf 86321394720907)) (node (lf 1573038) (lf 1004423673115541524) (lf 1573038) (lf 1573038)) (node (lf 44535388872717) (lf 7748380198661611896868) (lf 44535388872717) (lf 44535388872717)) (lf 2056315)) (node (node (lf 12147990677) (lf 7379535384781250838556) (lf 12147990677) (lf 12147990677)) (node (lf 1499191) (lf 105015709204536) (lf 1499191) (lf 1499191)) (node (lf 134154513055892) (lf 828753596270444582) (lf 134154513055892) (lf 134154513055892)) (lf 3293449)) (node (node (lf 86322065875085) (lf 1008905284254859310) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 6272523563778688778248) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752589668572) (lf 891816085681651772) (lf 140752589668572) (lf 140752589668572)) (lf 3260741))) (node (node (node (lf 7305658333200028598407) (lf 864780749122306076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88858040197222780681601030) (lf 1004406080123928584) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 882782498684698636) (lf 1646665) (lf 1646665)) (lf 16846315699)) (node (node (lf 9731956875) (lf 1117015862554853392) (lf 9731956875) (lf 9731956875)) (node (lf 8929061900174174208146) (lf 122606553071652) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 61028331806791) (lf 8117369123332002562084) (lf 61028331806791) (lf 61028331806791)) (lf 2105565)) (node (node (lf 7896026202252887867526) (lf 123155772211228) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 1004413780731969604) (lf 1515577) (lf 1515577)) (node (lf 66526426882073) (lf 846770193803214890) (lf 66526426882073) (lf 66526426882073)) (lf 3408153)) (node (node (lf 8117414157133615890572) (lf 7896125296833490157620) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107357) (lf 738665111585325064) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 8117477227315245695044) (lf 1990891) (lf 1990891)) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 1564815) (lf 1008919578711539770) (lf 1564815) (lf 1564815)) (node (lf 12953559225) (lf 7305757404690416893960) (lf 12953559225) (lf 12953559225)) (node (lf 16644882632) (lf 1098999263142838352) (lf 16644882632) (lf 16644882632))) (node (node (lf 900803497552822404) (lf 819750800632234030) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 32438613270539) (lf 1004400582834143244) (lf 32438613270539) (lf 32438613270539)) (node (lf 50033081278475) (lf 6789167512429386874900) (lf 50033081278475) (lf 50033081278475)) (lf 8121147479)) (node (node (lf 10805715081) (lf 7896017195049270280216) (lf 10805715081) (lf 10805715081)) (node (lf 64325524299813) (lf 93464864358442) (lf 64325524299813) (lf 64325524299813)) (node (lf 12396716465226540220488) (lf 8117450188125295378468) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 2056415)) (node (node (lf 828750302635278484) (lf 1116998268757737512) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 66524279021593) (lf 111057050402890) (lf 66524279021593) (lf 66524279021593)) (node (lf 191321265094732) (lf 1098976173398556722) (lf 191321265094732) (lf 191321265094732)) (lf 3522857))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 15101075617) (lf 1117015866312949832) (lf 15101075617) (lf 15101075617)) (node (lf 11953832472922519257092) (lf 6125057699778824273932) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1925325)) (node (node (lf 7453250302387237781643) (lf 123159128072270) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 1004396185324437524) (lf 33538124849165) (lf 33538124849165)) (node (lf 8043708269824413548682) (lf 9002857866071852417044) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 70926621122617)) (node (node (lf 29138736029715) (lf 123155503775768) (lf 29138736029715) (lf 29138736029715)) (node (lf 101716973625493) (lf 122607492595762) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482323) (lf 945846087607533604) (lf 16443482323) (lf 16443482323)) (lf 17248821441)) (node (node (lf 14698373275) (lf 900822184887795756) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 122609640079442) (lf 1531963) (lf 1531963)) (node (lf 1810637) (lf 909828285167910968) (lf 1810637) (lf 1810637)) (lf 3391803))) (node (node (node (lf 2617319431) (lf 123156242235408) (lf 2617319431) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 1117015867252473942) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 7231952416195958210572) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 202318730371152)) (node (node (lf 112709673787525) (lf 1008905282241593360) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466419) (lf 1004396186398179364) (lf 1466419) (lf 1466419)) (node (lf 13758980293) (lf 7231889378995314442276) (lf 13758980293) (lf 13758980293)) (lf 2056411)) (node (node (lf 3691192343) (lf 7600959364060951412764) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957927) (lf 1004410481660166204) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587207) (lf 882796791798988838) (lf 48934106587207) (lf 48934106587207)) (lf 3260685)) (node (node (lf 88521223348365) (lf 1008919577906233390) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026781) (lf 630578720528236552) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 945859281344397372) (lf 843877) (lf 843877)) (lf 3211591))) (node (node (node (lf 40133852274697) (lf 10939105320) (lf 40133852274697) (lf 40133852274697)) (node (lf 100617059360903) (lf 1004411577682149384) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852103) (lf 909804095912099852) (lf 48933703852103) (lf 48933703852103)) (lf 1675405039932162148)) (node (node (lf 11745222795) (lf 83565836828696) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579237) (lf 1004396186532397094) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405532717199) (lf 7305739405685070168100) (lf 131405532717199) (lf 131405532717199)) (lf 16443482301)) (node (node (lf 48929945329673) (lf 105557411594280) (lf 48929945329673) (lf 48929945329673)) (node (lf 66524279136309) (lf 1004418178778546244) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900403601495359512) (lf 882798990822244394) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3490077)) (node (node (lf 188431) (lf 8043744285419708792884) (lf 188431) (lf 188431)) (node (lf 12685058205) (lf 9002758780282980319240) (lf 12685058205) (lf 12685058205)) (node (lf 1089999768120737954) (lf 990899676335767620) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3227987)))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 4362346525) (lf 1008919579114192960) (lf 4362346525) (lf 4362346525)) (node (lf 17248559289) (lf 882780299124572168) (lf 17248559289) (lf 17248559289)) (lf 2031816)) (node (node (lf 2885787659) (lf 819754099167117364) (lf 2885787659) (lf 2885787659)) (node (lf 90068884532267569981440010) (lf 1004411577950584844) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233316286277107722) (lf 801722103438393364) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16712130791)) (node (node (lf 5570207763) (lf 1008906382290108440) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447603) (lf 122606955724842) (lf 103916265447603) (lf 103916265447603)) (node (lf 12470404365078690807826) (lf 7748524313849688014884) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2023615)) (node (node (lf 1269787) (lf 123159127375912) (lf 1269787) (lf 1269787)) (node (lf 106115288719513) (lf 1004423676739420234) (lf 106115288719513) (lf 106115288719513)) (node (lf 191321264979996) (lf 7305757431078695960632) (lf 191321264979996) (lf 191321264979996)) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 417827) (lf 1008926176989364300) (lf 417827) (lf 417827)) (node (lf 13758963909) (lf 738667310608580620) (lf 13758963909) (lf 13758963909)) (lf 7584210991)) (node (node (lf 42334217707533) (lf 123159933378650) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452199) (lf 1004410478975811604) (lf 11745452199) (lf 11745452199)) (node (lf 1679437) (lf 1098959680724205588) (lf 1679437) (lf 1679437)) (lf 16712130805)) (node (node (lf 10182836931262867980292) (lf 837755296490520604) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702859460773) (lf 1099000916571226162) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443400341) (lf 9003001990056021557284) (lf 16443400341) (lf 16443400341)) (lf 3227907)) (node (node (lf 33537050976269) (lf 927851479636181036) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399648939) (lf 1099000918718709842) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 101160975990840) (lf 1826911) (lf 1826911)) (lf 3440961))) (node (node (node (lf 10134560903) (lf 783715955561054232) (lf 10134560903) (lf 10134560903)) (node (lf 11074289796) (lf 122604942254092) (lf 11074289796) (lf 11074289796)) (node (lf 127008023060679) (lf 8117396131735627300876) (lf 127008023060679) (lf 127008023060679)) (lf 7718199347)) (node (node (lf 7526974222789667537028) (lf 7600977371862391160848) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 92487031301390908245950482) (lf 1004406082002976804) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 13758980237) (lf 6789203550022498926628) (lf 13758980237) (lf 13758980237)) (lf 16846250203)) (node (node (lf 10268893319) (lf 7896125283639350624284) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669479) (lf 945859282216828988) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 1098969576328790054) (lf 135804116066455) (lf 135804116066455)) (lf 3490065)) (node (node (lf 121506572181645) (lf 7600878312461798129716) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738221977645) (lf 6272631650169745866760) (lf 35738221977645) (lf 35738221977645)) (node (lf 876647) (lf 990895278289256508) (lf 876647) (lf 876647)) (lf 3375433))) (node (node (node (lf 79791760605864921497911300) (lf 102265520603176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 122604673957896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 76971720179724) (lf 44535120437257) (lf 44535120437257)) (lf 1675403390463279156)) (node (node (lf 13892968591) (lf 918817891967893528) (lf 13892968591) (lf 13892968591)) (node (lf 33538661834773) (lf 1004410480183771174) (lf 33538661834773) (lf 33538661834773)) (node (lf 1071978770998018190) (lf 9002839860469435924516) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1056863)) (node (node (lf 84626873552489231146975240) (lf 864790088797028392) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339772715033) (lf 1098986069003329604) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733439179) (lf 9002839868166017318962) (lf 121510733439179) (lf 121510733439179)) (lf 3227941)) (node (node (lf 1319067) (lf 1117015864970772532) (lf 1319067) (lf 1319067)) (node (lf 516151) (lf 6789203534629336137736) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 9002956972751445442630) (lf 1892455) (lf 1892455)) (lf 3359063))))) (node (node (node (node (node (lf 155653) (lf 3293529) (lf 155653) (lf 155653)) (node (lf 1269911) (lf 1008918478931460150) (lf 1269911) (lf 1269911)) (node (lf 1564847) (lf 9002812823478508863496) (lf 1564847) (lf 1564847)) (node (lf 1892519) (lf 1098989367538090058) (lf 1892519) (lf 1892519))) (node (node (lf 84122371432581) (lf 102265520603180) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833158153) (lf 1004423672310235144) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514274869385) (lf 6789140490831622602772) (lf 110514274869385) (lf 110514274869385)) (lf 2007283)) (node (node (lf 10035389081661512728588) (lf 864774695634173976) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 33538930286629) (lf 122606687289382) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843434569) (lf 846766895805202468) (lf 62127843434569) (lf 62127843434569)) (lf 2105595)) (node (node (lf 101715094462601) (lf 918834384642424872) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524816023605) (lf 945864779774967878) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029675210) (lf 9002857882564526833714) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3539313) (lf 1335443) (lf 1335443)) (node (lf 10805813393) (lf 1008918480139419720) (lf 10805813393) (lf 10805813393)) (node (lf 680003) (lf 9002902895471056437256) (lf 680003) (lf 680003)) (lf 1925323)) (node (node (lf 11476770955) (lf 123157517459510) (lf 11476770955) (lf 11476770955)) (node (lf 1053944579064422562) (lf 1004418175020449804) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129207314784459) (lf 7453313349478921994260) (lf 129207314784459) (lf 129207314784459)) (lf 16577781975)) (node (node (lf 14161191059) (lf 9150449835259330035736) (lf 14161191059) (lf 14161191059)) (node (lf 103915996995733) (lf 1004406082942500914) (lf 103915996995733) (lf 103915996995733)) (node (lf 16309215443) (lf 909817290588504100) (lf 16309215443) (lf 16309215443)) (lf 8658034753)) (node (node (lf 10537361547) (lf 136354475212840) (lf 10537361547) (lf 10537361547)) (node (lf 136901614280857) (lf 6376063056) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832853149) (lf 7453367412465659838520) (lf 14832853149) (lf 14832853149)) (lf 3227955))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 1008926177123582030) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 6936741460621285212172) (lf 1630279) (lf 1630279)) (lf 16040911023)) (node (node (lf 81000834017453136398098442) (lf 1008889889078575120) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8781505959233624260750) (lf 945837291984273428) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 42336231399437) (lf 7231871364596804927524) (lf 42336231399437) (lf 42336231399437)) (lf 16712114361)) (node (node (lf 10268876933) (lf 1008901984511967260) (lf 10268876933) (lf 10268876933)) (node (lf 9002839869819446395028) (lf 101161445752888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134155184259268) (lf 9002812839971183280166) (lf 134155184259268) (lf 134155184259268)) (lf 3178761)) (node (node (lf 85837127663781805736280076) (lf 15033303084) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 1099000919389798492) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 882808886426894396) (lf 1827035) (lf 1827035)) (lf 3178821))) (node (node (node (lf 11208417415) (lf 810737553593761820) (lf 11208417415) (lf 11208417415)) (node (lf 56628003282983) (lf 1004393985495842824) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486430125394151096454) (lf 8117414146134136815628) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16577880275)) (node (node (lf 3154255887) (lf 1008926172962832400) (lf 3154255887) (lf 3154255887)) (node (lf 6863008549520194945170) (lf 122606553006116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 990904631520952460) (lf 801730898994544676) (lf 990904631520952460) (lf 990904631520952460)) (lf 2056381)) (node (node (lf 12282159239) (lf 8043744272225569259548) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 1099000917242314812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 828755795830571050) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293461)) (node (node (lf 8117414157133615939732) (lf 7600959377255090946100) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557187741) (lf 7305649318299359805448) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 9002902928456405270596) (lf 1990887) (lf 1990887)) (lf 3342667)))) (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (node (lf 1237135) (lf 1008911882130030650) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 828737104132898824) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 990907372917112912) (lf 16577781927) (lf 16577781927))) (node (node (lf 684626317392527492) (lf 10939662380) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1333096278779002888) (lf 1004392886252634124) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 1663051) (lf 738671708655091732) (lf 1663051) (lf 1663051)) (lf 16712114357)) (node (node (lf 9731956873) (lf 6715425574329711493144) (lf 9731956873) (lf 9731956873)) (node (lf 64325255864357) (lf 1004400584847409194) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535388905489) (lf 7453367401470543560740) (lf 44535388905489) (lf 44535388905489)) (lf 2105535)) (node (node (lf 101715631349897) (lf 123157785034792) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737953443865) (lf 1004423676470984774) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956382669815962) (lf 9002902918560800620594) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424553))) (node (node (node (lf 2483101701) (lf 3277173) (lf 2483101701) (lf 2483101701)) (node (lf 12953329817) (lf 1008926176720928840) (lf 12953329817) (lf 12953329817)) (node (lf 1728707) (lf 6789068428839538032652) (lf 1728707) (lf 1728707)) (lf 16846250187)) (node (node (lf 11476885643) (lf 123158725419080) (lf 11476885643) (lf 11476885643)) (node (lf 33538124898341) (lf 1099000914021089292) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410416439435) (lf 9002839851673342902292) (lf 120410416439435) (lf 120410416439435)) (lf 2039929)) (node (node (lf 14161240211) (lf 1008923974476415000) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 97862910869554) (lf 103916265447589) (lf 103916265447589)) (node (lf 133605361377491) (lf 90165859713060) (lf 133605361377491) (lf 133605361377491)) (lf 2105537)) (node (node (lf 14698111123) (lf 123157382332460) (lf 14698111123) (lf 14698111123)) (node (lf 1116994424628740248) (lf 134148203995216) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1843421) (lf 9002893914660080746552) (lf 1843421) (lf 1843421)) (lf 3424567))) (node (node (node (lf 13221666949) (lf 95668450910254) (lf 13221666949) (lf 13221666949)) (node (lf 29139809902597) (lf 1008926177660452950) (lf 29139809902597) (lf 29139809902597)) (node (lf 98530627489893313900199942) (lf 8117333081340843999244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 202317723713616)) (node (node (lf 112709673787531) (lf 810727101253910544) (lf 112709673787531) (lf 112709673787531)) (node (lf 1425552) (lf 1098959680724262932) (lf 1425552) (lf 1425552)) (node (lf 51132727140365) (lf 747687704002871332) (lf 51132727140365) (lf 51132727140365)) (lf 8255135803)) (node (node (lf 12147925125) (lf 1008908581581832220) (lf 12147925125) (lf 12147925125)) (node (lf 31339772796967) (lf 122607895248952) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269451923604) (lf 828753596807315494) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3326217)) (node (node (lf 103914386186389) (lf 1008906383766503470) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 6789032397843495747592) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709958095008) (lf 891816086218522684) (lf 123709958095008) (lf 123709958095008)) (lf 3293509))) (node (node (node (lf 1122313) (lf 123156242333724) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 882780300131205128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 8117450174931155845132) (lf 44535120453701) (lf 44535120453701)) (lf 16309182643)) (node (node (lf 9731956871) (lf 6641530511643681980440) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 1004423674189283364) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100949364644900102929432590) (lf 9002812838871671652388) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2105533)) (node (node (lf 1253401) (lf 98959536521256) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 107757508788287) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426767385) (lf 846770194340085802) (lf 66526426767385) (lf 66526426767385)) (lf 3473689)) (node (node (lf 270363) (lf 1008918478797242420) (lf 270363) (lf 270363)) (node (lf 106115557138589) (lf 9002749773083725561864) (lf 106115557138589) (lf 106115557138589)) (node (lf 1925315) (lf 107758045757508) (lf 1925315) (lf 1925315)) (lf 3260753)))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 1138821) (lf 1138821)) (node (lf 1826959) (lf 1008923976758116410) (lf 1826959) (lf 1826959)) (node (lf 12953559201) (lf 846751502105542664) (lf 12953559201) (lf 12953559201)) (node (lf 2031846) (lf 1098999263142838360) (lf 2031846) (lf 2031846))) (node (node (lf 900803498022609030) (lf 837765199141748782) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 58827831877675) (lf 1004403881369075724) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385855918146) (lf 6936741465019331723284) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 8121147447)) (node (node (lf 720655664502898824) (lf 1008905282778464280) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325524299797) (lf 122606955659306) (lf 64325524299797) (lf 64325524299797)) (node (lf 12396576851988690042896) (lf 9002893903664964468772) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2056383)) (node (node (lf 828746454143238280) (lf 927851479636181032) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719541) (lf 122609103142986) (lf 106115288719541) (lf 106115288719541)) (node (lf 1567303803656044572) (lf 9002956961756329164850) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 303139) (lf 1008919579919499340) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 6789140486433576091660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1917132)) (node (node (lf 1155085) (lf 123159128334414) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1004400583371014164) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 990873288056635412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 66528305946681)) (node (node (lf 29139004497941) (lf 1117015863091724312) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 1004423675128807474) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832787605) (lf 9002956954059747770404) (lf 14832787605) (lf 14832787605)) (lf 3162371)) (node (node (lf 8043618171440365453450) (lf 123157785034796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 67624059232299) (lf 990907373118521426) (lf 67624059232299) (lf 67624059232299)) (node (lf 14832738461) (lf 909828285704781880) (lf 14832738461) (lf 14832738461)) (lf 3522875))) (node (node (node (lf 4764803079) (lf 123154966536208) (lf 4764803079) (lf 4764803079)) (node (lf 88255274414891845003001860) (lf 123159932960858) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118211393167559) (lf 7453313345080875483148) (lf 118211393167559) (lf 118211393167559)) (lf 1990771)) (node (node (lf 112710479126669) (lf 1008906381753237520) (lf 112710479126669) (lf 112710479126669)) (node (lf 32439284441139) (lf 1004400584444756004) (lf 32439284441139) (lf 32439284441139)) (node (lf 112713566560397) (lf 765702101975515172) (lf 112713566560397) (lf 112713566560397)) (lf 2056379)) (node (node (lf 5838675991) (lf 8043681221830785957916) (lf 5838675991) (lf 5838675991)) (node (lf 101717107957911) (lf 1004411581171810364) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215052822) (lf 882796792335859750) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3293453)) (node (node (lf 103914654638229) (lf 1008923975952810030) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064504365) (lf 6051198663690790535176) (lf 33539064504365) (lf 33539064504365)) (node (lf 876645) (lf 103359999246396) (lf 876645) (lf 876645)) (lf 3227975))) (node (node (node (lf 40134926016521) (lf 95668450738216) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005875364007) (lf 909801897895477256) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 909804096448970764) (lf 44535120453641) (lf 44535120453641)) (lf 13724918087124272316468)) (node (node (lf 13892706443) (lf 810731499300388888) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579221) (lf 1004400584578973734) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071978770998051014) (lf 828752496758816804) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1810621)) (node (node (lf 48932092846101) (lf 15032746024) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558569) (lf 107758515585092) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549304248486395928) (lf 6936804531906789441586) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3408159)) (node (node (lf 778263) (lf 1008923976355463220) (lf 778263) (lf 778263)) (node (lf 864795044787683484) (lf 6789167505832317108232) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7852564549) (lf 1098986069003272260) (lf 7852564549) (lf 7852564549)) (lf 3277139)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 2214797329) (lf 1008923977160769600) (lf 2214797329) (lf 2214797329)) (node (lf 9445602264933595545760) (lf 882780299661443080) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1925227)) (node (node (lf 5033271307) (lf 837768497676632116) (lf 5033271307) (lf 5033271307)) (node (lf 102816082649227) (lf 1004413776973873164) (lf 102816082649227) (lf 102816082649227)) (node (lf 99740291233317385788735498) (lf 9002812830075578630164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712130775)) (node (node (lf 5570453523) (lf 9150404799263056248856) (lf 5570453523) (lf 5570453523)) (node (lf 101716973740197) (lf 1004423674591936554) (lf 101716973740197) (lf 101716973740197)) (node (lf 12470512451469747699730) (lf 891802892078989348) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 1958111)) (node (node (lf 3959660571) (lf 123159664312360) (lf 3959660571) (lf 3959660571)) (node (lf 136902151184567) (lf 1098989367538212938) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 846777890384609336) (lf 15101305051) (lf 15101305051)) (lf 3359023))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 9150566957436944203852) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 8117306059743079727116) (lf 112713432342661) (lf 112713432342661)) (lf 7449731119)) (node (node (lf 42334217805837) (lf 123159933640794) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452175) (lf 1004411578487455764) (lf 11745452175) (lf 11745452175)) (node (lf 44535388921925) (lf 6272640672762163413028) (lf 44535388921925) (lf 44535388921925)) (lf 136905775554745)) (node (node (lf 10268876947) (lf 123155771621404) (lf 10268876947) (lf 10268876947)) (node (lf 134702859460757) (lf 1004406083345154104) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443482309) (lf 6936741474914936373286) (lf 16443482309) (lf 16443482309)) (lf 3260675)) (node (node (lf 51129237020685) (lf 123158724673580) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399648923) (lf 122610311200856) (lf 103916399648923) (lf 103916399648923)) (node (lf 778331) (lf 990893079265935416) (lf 778331) (lf 778331)) (lf 3473729))) (node (node (node (lf 11208302727) (lf 123156242300952) (lf 11208302727) (lf 11208302727)) (node (lf 98967120789636) (lf 105015709261880) (lf 98967120789636) (lf 98967120789636)) (node (lf 118210990497927) (lf 9002839847275296391180) (lf 118210990497927) (lf 118210990497927)) (lf 16577896691)) (node (node (lf 918813498284261508) (lf 1008918476381323280) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 92487031319405306755432466) (lf 1004410480049553444) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832738501) (lf 6936777502612443775012) (lf 14832738501) (lf 14832738501)) (lf 16846250171)) (node (node (lf 12282175639) (lf 8043699236229295472668) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669463) (lf 1004418178241675324) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951430) (lf 6936777505910978658346) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3522833)) (node (node (lf 121508719730837) (lf 1008906384169156660) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738221977629) (lf 6567779555349635563528) (lf 35738221977629) (lf 35738221977629)) (node (lf 942183) (lf 1098981670956761148) (lf 942183) (lf 942183)) (lf 3162443))) (node (node (node (lf 79791760605869319544422404) (lf 15033720872) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035927981061849222) (lf 945830694914506760) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166948361) (lf 990868890010124300) (lf 48933166948361) (lf 48933166948361)) (lf 1675405039932047412)) (node (node (lf 7600842263877932630150) (lf 123155503185944) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299827) (lf 1004411579695415334) (lf 64325524299827) (lf 64325524299827)) (node (lf 8781650092016033906830) (lf 7231970443788607258660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1007735)) (node (node (lf 84628054252200188107210772) (lf 900818886352863272) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524279136297) (lf 1099000917779185732) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439131) (lf 7231970451485188653106) (lf 121510733439131) (lf 121510733439131)) (lf 3260709)) (node (node (lf 1319063) (lf 7527136373262611120182) (lf 1319063) (lf 1319063)) (node (lf 516143) (lf 7231925392399170682888) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 1098987168514900038) (lf 6912794663) (lf 6912794663)) (lf 3424599))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 286725) (lf 286725)) (node (lf 1269903) (lf 1008919578443104310) (lf 1269903) (lf 1269903)) (node (lf 1581121) (lf 6936804508817045258248) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 945866978328461386) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499205) (lf 105564055535660) (lf 110510650499205) (lf 110510650499205)) (node (lf 10920724715757726105608) (lf 1098953083654496264) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490512009) (lf 6936714443421567451156) (lf 13490512009) (lf 13490512009)) (lf 16443662517)) (node (node (lf 10035389081661512728584) (lf 123155503218712) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 33538930286613) (lf 1004423674323501094) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535523123217) (lf 8117414159328276348964) (lf 44535523123217) (lf 44535523123217)) (lf 2105591)) (node (node (lf 88520954912905) (lf 123157516566568) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339638497305) (lf 1004418178912763974) (lf 31339638497305) (lf 31339638497305)) (node (lf 8191345281055680184474) (lf 7305793456577180106802) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 7896134315027861192776) (lf 12953329821) (lf 12953329821)) (node (lf 1614019) (lf 74772696924168) (lf 1614019) (lf 1614019)) (lf 1925291)) (node (node (lf 13624254603) (lf 864793393975787578) (lf 13624254603) (lf 13624254603)) (node (lf 1053937981793255562) (lf 122604942458892) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410282221707) (lf 828743700665794580) (lf 120410282221707) (lf 120410282221707)) (lf 16577781943)) (node (node (lf 12013723795) (lf 1008916277894905880) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 1004410480989077554) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 8117477209723059650596) (lf 14430134419) (lf 14430134419)) (lf 8657969217)) (node (node (lf 12550643867) (lf 123156979630124) (lf 12550643867) (lf 12550643867)) (node (lf 136902151184537) (lf 14965997648) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832853197) (lf 882806687403638840) (lf 14832853197) (lf 14832853197)) (lf 3309875))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 981897975981359182) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 7231889365801174908940) (lf 47834058006599) (lf 47834058006599)) (lf 16040714415)) (node (node (lf 81000834017453136196747268) (lf 1008892088101863440) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12953444497) (lf 1004418175557320724) (lf 12953444497) (lf 12953444497)) (node (lf 51132458688525) (lf 7453232293481722200100) (lf 51132458688525) (lf 51132458688525)) (lf 17249018041)) (node (node (lf 12147957909) (lf 1008905283046899740) (lf 12147957909) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 122607895183416) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120960373522580) (lf 6936804525309719674918) (lf 120960373522580) (lf 120960373522580)) (lf 3211529)) (node (node (lf 85837127663780156267462668) (lf 136354475212844) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150620029098) (lf 5460866824533992112136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 882808886963765308) (lf 1827031) (lf 1827031)) (lf 3195205))) (node (node (node (lf 13355901063) (lf 819744752848519196) (lf 13355901063) (lf 13355901063)) (node (lf 30239321546759) (lf 1004400582565707784) (lf 30239321546759) (lf 30239321546759)) (node (lf 8486466154191170060422) (lf 7453367388276404027404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577880243)) (node (node (lf 5301739535) (lf 9150566924451595370512) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 945846088077295652) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1695823) (lf 7748434241857140441124) (lf 1695823) (lf 1695823)) (lf 2105589)) (node (node (lf 14429642887) (lf 1008923974744850460) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 891820484734795844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882121) (lf 9002839863767970807850) (lf 66526426882121) (lf 66526426882121)) (lf 3326229)) (node (node (lf 8117414157133615939724) (lf 1008916279773954100) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559227) (lf 7453223270889304653832) (lf 12953559227) (lf 12953559227)) (node (lf 1892547) (lf 909834882237677636) (lf 1892547) (lf 1892547)) (lf 3359055)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 1564823) (lf 1008916280176607290) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705601568) (lf 9002839845076273135624) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 1098993765584617552) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379382255801213173892) (lf 136350381572140) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 1004393985764278284) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 9002749779680795328532) (lf 50033081294923) (lf 50033081294923)) (lf 2007221)) (node (node (lf 9731940489) (lf 7084360455804573614104) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864341) (lf 1004410480452206634) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843418129) (lf 882795692287361060) (lf 62127843418129) (lf 62127843418129)) (lf 2056439)) (node (node (lf 6789122479188201341064) (lf 918839882200645672) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524816023593) (lf 1098987168514957382) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810525) (lf 9002920932959310135346) (lf 1810525) (lf 1810525)) (lf 3457321))) (node (node (node (lf 4630585349) (lf 3309941) (lf 4630585349) (lf 4630585349)) (node (lf 12953329809) (lf 9150566955237920948296) (lf 12953329809) (lf 12953329809)) (node (lf 1613893) (lf 666609716033650700) (lf 1613893) (lf 1613893)) (lf 16846250155)) (node (node (lf 13624369291) (lf 123158993854540) (lf 13624369291) (lf 13624369291)) (node (lf 24741897609229) (lf 1004392886789505044) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314768011) (lf 846758099175309332) (lf 129207314768011) (lf 129207314768011)) (lf 66528440393785)) (node (node (lf 14161436819) (lf 9150548914451132366872) (lf 14161436819) (lf 14161436819)) (node (lf 103916265447573) (lf 122607492530226) (lf 103916265447573) (lf 103916265447573)) (node (lf 8929206034056095482002) (lf 990882084149657636) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 17249018081)) (node (node (lf 12550627467) (lf 864791188308672556) (lf 12550627467) (lf 12550627467)) (node (lf 1116998273120780440) (lf 134155384815696) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101304989) (lf 891813886658396216) (lf 15101304989) (lf 15101304989)) (lf 3473719))) (node (node (node (lf 13221798021) (lf 89619861700624) (lf 13221798021) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 9150566962934502342742) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 9002812825677532119052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1657395039200723024)) (node (node (lf 112710479093899) (lf 123154966347792) (lf 112710479093899) (lf 112710479093899)) (node (lf 12886327440) (lf 1099000914557960212) (lf 12886327440) (lf 12886327440)) (node (lf 51132458639373) (lf 8117315080136474017828) (lf 51132458639373) (lf 51132458639373)) (lf 2056435)) (node (node (lf 6641530511650192507012) (lf 7379562406379015110684) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855638) (lf 1004423675531460664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134155184144532) (lf 7231970444888118886438) (lf 134155184144532) (lf 134155184144532)) (lf 3178765)) (node (node (lf 121506572230805) (lf 1008916279371300910) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548349) (lf 6936606350433440595976) (lf 1548349) (lf 1548349)) (node (lf 1153045214564941984) (lf 909830484191166524) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3342661))) (node (node (node (lf 22541666164741) (lf 89620667564060) (lf 22541666164741) (lf 22541666164741)) (node (lf 88859811120682653817520134) (lf 1004410478170505224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 891789697402585100) (lf 48933166964805) (lf 48933166964805)) (lf 9224480056519836713138)) (node (node (lf 11745239183) (lf 1008892088638734360) (lf 11745239183) (lf 11745239183)) (node (lf 1482805) (lf 1098968476817285156) (lf 1482805) (lf 1482805)) (node (lf 131405532717255) (lf 6936804524210208047140) (lf 131405532717255) (lf 131405532717255)) (lf 2007261)) (node (node (lf 48929945346057) (lf 100059182366760) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813353) (lf 107758515519556) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549304248486510664) (lf 8117414162626811232298) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3490073)) (node (node (lf 270351) (lf 8043708256622689763380) (lf 270351) (lf 270351)) (node (lf 12953559221) (lf 747672310303211528) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 990899676335702084) (lf 1925283) (lf 1925283)) (lf 3162451)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 8191210140627507527822) (lf 1008916280579260480) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 17248559293) (lf 846751502642413576) (lf 17248559293) (lf 17248559293)) (lf 1884360)) (node (node (lf 900803498022609028) (lf 963865988708352046) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 90068884478223274941366282) (lf 1004406080392364044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 6936777493816350752788) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986667575)) (node (node (lf 1204243) (lf 7084369463003828371480) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 945849386612178986) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 7453376408669798318116) (lf 1728595) (lf 1728595)) (lf 2023663)) (node (node (lf 828750302635278472) (lf 123158724673576) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 101717107974297) (lf 1004418179181199434) (lf 101717107974297) (lf 101717107974297)) (node (lf 1567303803656044572) (lf 1098976173398622258) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3195179))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 319523) (lf 8043744298613848326220) (lf 319523) (lf 319523)) (node (lf 11953940559313576148996) (lf 7231862344203410636812) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1957999)) (node (node (lf 24740957888523) (lf 123159664943190) (lf 24740957888523) (lf 24740957888523)) (node (lf 11142328850567594852390) (lf 1004403881905946644) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8634058123378647646346) (lf 1098959680724140052) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 13872528070710259515448)) (node (node (lf 10182728842672787832836) (lf 85764860084252) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 134702591025301) (lf 1098983324385181746) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443400389) (lf 990882084149723172) (lf 16443400389) (lf 16443400389)) (lf 3187075)) (node (node (lf 1286173) (lf 900825483422728236) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 1004423677276291154) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810589) (lf 8117477220718175928376) (lf 1810589) (lf 1810589)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 734172511369134104) (lf 4765048839) (lf 4765048839)) (node (lf 88255274414894044026257412) (lf 1117015867520909402) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127007486189767) (lf 828739302619283468) (lf 127007486189767) (lf 127007486189767)) (lf 7852679251)) (node (node (lf 112710479093893) (lf 1008908580776525840) (lf 112710479093893) (lf 112710479093893)) (node (lf 32439284424723) (lf 860288694903832612) (lf 32439284424723) (lf 32439284424723)) (node (lf 14832738507) (lf 765702102512386084) (lf 14832738507) (lf 14832738507)) (lf 16846315739)) (node (node (lf 5838921751) (lf 1008916278163341340) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669491) (lf 1004413780195098684) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 9002893904764476096550) (lf 135804116164807) (lf 135804116164807)) (lf 3326221)) (node (node (lf 103914654638221) (lf 7084369478396991160372) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504349) (lf 6789068426640514777096) (lf 33539064504349) (lf 33539064504349)) (node (lf 942181) (lf 990895278289190972) (lf 942181) (lf 942181)) (lf 3260743))) (node (node (node (lf 40134926082057) (lf 98966985670696) (lf 40134926082057) (lf 40134926082057)) (node (lf 819750800901554310) (lf 1004413776705437704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 8117477196528920117260) (lf 48933166964745) (lf 48933166964745)) (lf 1675405039932162100)) (node (node (lf 11745222791) (lf 819738698689347608) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864371) (lf 1004403883113906214) (lf 64325255864371) (lf 64325255864371)) (node (lf 999912930287337614) (lf 7748461263454904713252) (lf 999912930287337614) (lf 999912930287337614)) (lf 1153058959936684220)) (node (node (lf 48930482233353) (lf 123156979630120) (lf 48930482233353) (lf 48930482233353)) (node (lf 35737953558553) (lf 122608700555332) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278219) (lf 828760193340211250) (lf 51133398278219) (lf 51133398278219)) (lf 3178789)) (node (node (lf 778255) (lf 1008926175378751540) (lf 778255) (lf 778255)) (node (lf 532543) (lf 6936741458422261956616) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 108857557385286) (lf 7852564517) (lf 7852564517)) (lf 3293523)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 4362346521) (lf 1008926176184057920) (lf 4362346521) (lf 4362346521)) (node (lf 565315) (lf 9002893888271801679880) (lf 565315) (lf 565315)) (lf 7181262891)) (node (node (lf 5033517067) (lf 123157383241780) (lf 5033517067) (lf 5033517067)) (node (lf 129205167055019) (lf 76972189941772) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416455883) (lf 6936804515414115024916) (lf 120410416455883) (lf 120410416455883)) (lf 16712130743)) (node (node (lf 10134659219) (lf 7379562404179991855128) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 1098971775352168490) (lf 101716973740181) (lf 101716973740181)) (node (lf 12470512453668770955282) (lf 8117459195324550135844) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 1958079)) (node (node (lf 6107144219) (lf 1117010363385823272) (lf 6107144219) (lf 6107144219)) (node (lf 136901614297241) (lf 1099000918181838922) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709890977949) (lf 846777890921480248) (lf 123709890977949) (lf 123709890977949)) (lf 3457327))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 123158993436748) (lf 1368227) (lf 1368227)) (node (lf 13490495621) (lf 9002749775282748817420) (lf 13490495621) (lf 13490495621)) (lf 16040943823)) (node (node (lf 80999653353768227677749252) (lf 15033720944) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 1004413777510744084) (lf 16040452267) (lf 16040452267)) (node (lf 51132727140427) (lf 6567788577942053109796) (lf 51132727140427) (lf 51132727140427)) (lf 16712130745)) (node (node (lf 10537312403) (lf 810733698323677212) (lf 10537312403) (lf 10537312403)) (node (lf 134702322458773) (lf 1004410481391730744) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832672917) (lf 6789203551122010554406) (lf 14832672917) (lf 14832672917)) (lf 3285391)) (node (node (lf 51131384569877) (lf 123158993141804) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399583387) (lf 134148203995224) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 1098979471933440056) (lf 778327) (lf 778327)) (lf 3506497))) (node (node (node (lf 13355786375) (lf 89620666974236) (lf 13355786375) (lf 13355786375)) (node (lf 98967120789636) (lf 1004379691844468744) (lf 98967120789636) (lf 98967120789636)) (node (lf 127008023109831) (lf 7231970430594467725324) (lf 127008023109831) (lf 127008023109831)) (lf 16846332147)) (node (node (lf 918820095555379338) (lf 8043708236831480463376) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 102816619602099) (lf 1004411579561197604) (lf 102816619602099) (lf 102816619602099)) (node (lf 121509793800333) (lf 7231925407792333471780) (lf 121509793800333) (lf 121509793800333)) (lf 16846119099)) (node (node (lf 14429659287) (lf 1008918477186629660) (lf 14429659287) (lf 14429659287)) (node (lf 100617327796375) (lf 122608163684412) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 9002812842170206535722) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178773)) (node (node (lf 121508719730829) (lf 819754095744565300) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221912093) (lf 6789140484234552836104) (lf 35738221912093) (lf 35738221912093)) (node (lf 942187) (lf 9003002003250161090620) (lf 942187) (lf 942187)) (lf 3195211))) (node (node (node (lf 84122371432583) (lf 95668450738220) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833174565) (lf 1004418174752014344) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852041) (lf 1098955282677628940) (lf 48933703852041) (lf 48933703852041)) (lf 16712114419)) (node (node (lf 1187857) (lf 1116976278524985368) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 91265841102886) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523156041) (lf 7305757420083579682852) (lf 44535523156041) (lf 44535523156041)) (lf 974943)) (node (node (lf 84628054252200188107210760) (lf 123157382332456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524279136281) (lf 1004413780866187334) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855819) (lf 846774591849726002) (lf 138003407855819) (lf 138003407855819)) (lf 3309861)) (node (node (lf 1319055) (lf 1008911881861595190) (lf 1319055) (lf 1319055)) (node (lf 1581247) (lf 7305712368694143107080) (lf 1581247) (lf 1581247)) (node (lf 1958119) (lf 9003002008747719229510) (lf 1958119) (lf 1958119)) (lf 3178841))))))
set_option maxRecDepth 524288 in
private def p26425 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19b47424e6b885639aa725c41f1c9539261218e4883430fe40d044b5885612d272dc4211cb5397e2138e5e9c7b109c71e4e258b523892162c4050589096611e825889fb172427e42a384820a8a153c241054d0a9612082a48887109c22145858b8a161225cc42b097112c621584b0870b090c1c244f78b9213da27ac5c909e913ee2e484fa86c7100c1b1436788060d9a1b4c40306d10f3620083cc878f10041e343c588020f1213ec23f04f909e611f82788553090415442e584860b92174c24305d114be216852e84ef08fc13b44678852119a2b2c5c70ac9158e2e385628ac3171c2b0436188060d821b2c40306c90bb612182ec85cf090c17342eb84860baa155c241055511a6214846888cb10a4232446188521182231c42908c512de21584b68abb171c2ae455f8b8e157a20ec3ff083916362e2858c8b1317142c445878b8a161a2c5c5c50b1517362e185cc8b97170c2e545cf8b86173a770c4291dc13b6e1cf8eda9d670904759425d847a0972722c5c71c8907ae12181ea9df3181413e47758286064213dc60f04f507e63ba81f89def046c48e478d90721e3277ac15f140206423d6c8390f593bce03082169de33bac33c4eef8cf23bb621b8eeb8f9a20ba774c11912390af615e80a9054d3b9e3ce878a9dcb1d944174ee3836238ea770c0690c1e11a276fc2430daa1b3c1764edd81ee03cc0134437883e10da76dc4030d3e05741b24ed9847a181412d801304f93b5e0d880eb042d063e115818e906f1b541e34391880605741b0438f907220da1bcc38f072223e41bc88f687230e441bf8982871f0e4c1be838f122d3b5630286149da7017401f808c9da30aec1524ecf85820b2a48ec41f007204e4751843691ff247447f4ecd8b8e1a9422d85629403171c7118ec70d4a158a4c9c42b0c6217ca4c4c045012d0f2620083c8923b24741c68377131124764c9837b140123fe48e88ff06ea2492765cec51d8d3b2600e808c9d8f017413e4ec58c1a182439042db84760b6a761c6d507913b06396841c8e97203c3a54ebf8456065a75ec23f0c0a09e275dc3ff045a0fbc20e4eb981ca0ae21e5c40107953ade20086d507953ad60d381e69d6718c405882a89d63191432085f28ae7154c2b94eaf8ada28aa756c56b0ad228ca755ceab02f205cc6164eab98b205c46184deb899a132c2608dea97eb2fd464981731ac93aa60af85609d4f07ec1028190853308e404f829884bf08f412f47cd901e1f32752c1fb040a065a12ec04f04b91d96407876484bf011c12f4ea38f9e1d9e3db87669d43013c12d4e238c1e388a74fc6051ce93a7638a87110e1e09d41b4820d05893a6e39985ce9d1308f419f8e889d33196408c813905b61e8c3af4e979cea1ca43904e95885217242e384688ba31ccc2e84e9382f205cc6504e918d7e1b1c3904e8f82e604e2746c09f052d1e8e41f87a29d1708f41998e89809609722e8c5c304661742743c22b033303c408a4195832a07f40cc4e85825e14ba1a7c3fb069d3a0e017843500f23a063a387c69cff00bc21a4e7d8852018c07d846884f708fc03482c104f512ce05384b28f3b211c3ce4e7b8402084c08a477190861dc273cc22d1cef057c0cb4e658d2a399273ac6d10d9e17ca071c6290c91037e06f801501c539ce11f827a896b029c25a4e23847e388a738c6890c2939be36286149cdb18ec13182b889f3172407d84f89cd7029c25b4e698c4a18d2733c04704b539961fd82630c760ae40f983509cc7011471980269cc30574116839b032d068636681a1076d397e02684429cbb1a2437b41eb8cda04bc17441e983d207ec0f549fd871a0dec4fe4e5b8bfa015c2284e5980f6395e3bc874790821d1a72ac7370f89394e37a854e8863107c2184e51807a043c06e4e4f836e04ea726c23506260ab412b4439883e10e239fc73f105a19ea3eec7dd107e1f12129c03504720abc2fc8252830f061c0c082169c9717d401c84389c9319ac36f82ea9c8f046c09d4e458d5205a42b04e43827639063be876390321d8a71fc6bb0d821c8271ec049088538ee3698588812f029406c4095812e004c04a4e398b861742717ce2f0312053a717ce33042e060c0a74cad86760cb46564007800e00147174e37814a0aec1534e35829e0084719811101b138ce090811f042d13e632384f89c63172432384fc9c43090c1958e209c5f196416d47898b9213e23a1c7430f1121163818651108a211c40d47d1907e1f7239bc7370fa11e5641f879499131ce43ef47f588260ec23e9c15f042d1e5e39f87f48e731ce43e947858f0a21043cb47a5991233c41978cfc84b708f412d4783907e1e0a3ccc5dd0bb6001c002800305ba0a6c3d288330f3138b611e825e80130024002851c9c57058c0b380269c5305940b080269c4f056c0ac80269c4b1b4c0d485889c4701a413e440f87ee103a1c2c31f02460ba21b9c3851c460e2c1b989169c470e14500837112490e161c2836d07062472710c1230cc60ba270fc1fd040a079a6d5ce1f1b5613146db4e1f898e133c6d24e1d83fe081c0f34da3846a094a178c2f11b46387c68482f31b090bc670e830905e20c146764e1f85ee0c3466e4da39b46387670e82fd0626336a70eccfb05f235ea6d1ccef1aea0c046d14e1b8a0a28d270cc50d09fe238270bc50b0a0228a2219c41f0865) (q (ReplayFast.packedGroup 6 0x15ac494495d8aee25727f8c4510bba14727f7c51d1fdb1e5c3eb4feb902e19ca7f4c5f7060209527f3c56b11c53f962a9892e802300443bf4fe39c3228a428188d89fc318947354fdf850a3f760bc807c9fb715ec7354fd980be119a7ebc09f0c3e126a7eac73f0ef93f4e097866d05d93f462448fcf8086110a7e6c4e108851e863d087029f8310042028fc09f97012c12d4fc9880210147934fc782723b9433c4fc583b20fd23bdc7510ef53f0e23e84369f8302941514e41806e04e472082549f7f00ec7c44fbd8c06119a7ddc65b023a14727dcc17502713ede12b86791f6b205c3be4fb38cb219e27d8c3ff1f5f10141654fad874a3eae0a381929f53100c202805d04ed3e9e5188a290a1223627d2c03b08623c846d14f2d8cd63cb27d1cca71b7e0c5c67a4fa1840a16327cfc15f03213e7606a822503cd3e6e01682850bee0c3472bc07d1cae09527ccc053005e01f47cbce8108653e560d986df0b113e4e39486890d913e4607580ed004d068e0d281a31f1f021403f80269e033c041fb4233846620b27c6c6a706d13e2e3978e3882af1a5c0ab8350902b1ecc40a4f898bf210da170ce29004e0b841b24e63814a09047314eaf8d2a0dfc35b4ead9d5a24d4493856712593ab67568eaf14a530c60df81c118613e1e0b48564825304b409482169f0b148c2ae4f8391d6140c5254f818802069c10b4f6f834e0f2a06bc5b501ae3dbc0134f43854e18fc7a14f7f8c8e03ec27d4f6382ae3d8a3dcc2ef1ed60bc21dcc3b90f661ee27bec0a51ef7189c1534f3387d63cca7bcc13d028a009a7bbc03d01b13dd629185609ee70bac724866d0b113dc601f808e9edf068c09f81e29edb0b540d04f6b82460b927b4c1690ac53d9e0af85629ecb148c38785889ec71a5c1a74f61894e06c42c54f5f803a053a7aec49f1eb51dae3b581c29eb71c143848f598b163d5e10387889eab011406c4f5385a60d927a8c2070b153d3e0618f4d8eae1f3a7a5c0110f353d260f48e1d03ce045401f80811e693d1e01f8e99004d3d1674c808c9e8718c43c44f3f8a2e152a4fdcf3f13f63d0639585ca9e7f16b44fd4f3d82ba064a79dc2311e55103e11885cc838b103c0e28f398ee61efa79bcf21086d3cd60d181a5004d0d7e10b835f05893cce0d38eb69e63068c09f81e49e5f1a843904f2d8cce1c82795c72b1c713ca671d81eb1d853c9e31382a48fa7171c3e94f2585220ee206bc0d70292078a78dc7271e353c8e39585aa9e431e043e747598f3a1d6278fce2906cd3c76223869702ae155206dc04501b53c6e7828f198ee2193a78bc43b09153c560ff820d03213c4e0ae83669e231814787c05d1ce53c363028e729e1706a42c5422984521732784c207022916be11485af0b993c1e05884e48b6316c42e546f98446050c0f145cf888a122a2d5c2310b56173a329c1b30dbe162a326c6530df21932782c21b1e071c9c2074f018eb61efa77fc5c70a46389277ec4f905993bee21d875c9dd73bac21848259dd619f23dbc0a701c11dc63db88248ed71dc43b54ef9846238e277ac76f0f7d3bbe74c80909daf18f415c4ed18c0a3b1a3c9c28d0c961e4c4124ecb8f2e1f2a75cc4e301bd3a7e10681968e831f343a04e9b809638b274cc05900b6085a747c0110e811d7624586030c290416082864f0eba2092746c03d01b23a0e00d808c9cff17d477745e1902e1782732c26319811dd611187749cbb11542b14e4d808238b271bc12f0cda0baa71ac0451c69280611f8ef891ff08fc77a484b847e3b2a424c23b1d31211e20f8e8286fb0df47324843847e2802420c02b1d1d20fe2e28ed6907308fc768483387fa3ae21bcc37911fd20b62e18e9a904308fc74f481f883e39fa408c61f1d19203e2fb8e4c8f871ca472e4411848238da127c235049d0fde1fb8410853708e414d429784720a5a24ec4230939112e210844a88a31084228435187f60d42137c23704dd09b611b826c84d708dc1354271846e09c215cc3fd057112662118498856f0ff415b4255846a0952128c23504a1095e11a825685bb08ec16e440d87ee1032205c3f7081510261fb8408886b107c21a47c1807210ca28ec4250a391136210844c889f108422744538842114a28cc4250a31148621285208a37109428d47b78f861f023dac7c30f691e863e187a08f271f0c3c9475d8f861d723b9c8110ee51d6e408875a8edf20443b747818f6e1e023abc7b70ead1d363db874c8023203c0084805901e20123aac80f0ea91fde40787f69033208440f479f90421e7a3c7c8210f1d1ff641c87fc8f67210c3d94807908e201a3fdc8470ff51f9e42387e68f63211c3d847ab908e1eaa40bc8191059203640c880c90072064401480b9066202a3f0c8330fc11d4641987509003210440047eb90821faa409c83f10251cd641f87348fdf20fc3f7470390961c0a40ac8490e05178640a85e09027204c2f04741902e1782008c74100211cf639e80108e771cec00847358e6a00421dbc3f9076d0ee61fc83b88af316f42bc45558b7e1552276c5c109d9386e2858e1a892f108c24b449b8846126a24ac4230929147e212851e857b090415e4ee38b8a3b8a41bc401106d38ee2e28e3a9d830ffc7604ec7847e3b1a754c5c71d51264e12089929d8710047614ebb87423aea14cc61f053112ce21584b29d0b) (ReplayFast.packedGroup 6 0xe9c04a51559c6e0da28a9c0691ce545460299138a29f0ef4175514d802a006c049514b802641c28a4cd3105ee33928a3c38312e52f8e2b589c281b3011406c47858f0a09b23fdc7fb228e2f8c2378be4a28f11dc23e8d0aa28b06142b151438146074407047fb97d634442388d1c8fb71fec3ed514182460ba20efc1df01bd44fe719814e81b307640a7802101b144f6029900a819304a429740c58192000c0625139805e44e289dc48700be40f289cc07b226f3a0440f51358132030a1c7c38f103944ce05280dca263027439e512f87963dbc0d780e0a25b017c2324fa980360a9a39ec23b0e79031e04d80c690973ea442548498606212288dc5ff223544ae0878f76a1db00dc876507f806a41fa836c03520d939b61fe8e6ca25317e4894482d87be3c12408c22f105908e611c88109d771cb475d4e258b8a3892894c03b086941ee2fc907a9f8717d47e151278af612da7a4c2251e91449625180f509ed3da63548f68a24717fc3008720a0831814820511d8b4a4472890c695069d4476291911e9bc7378c5164fa7a23a3e9a88fc1a90b11378e47285071489308e611847b08ea378a611cc2308da307288ed11d0a0e1444524511d91c21414474511b8c4217ca88cc063042d386670c88dd0a0e28d288bd11711d2142c46e51178a22143451f5115844a03b410b4e43873209e26f2c1191c85326664c82ff062e364a64cccb7060232626c3cde50602361a779cec504fa056c77951139e5a0baa888c23f0852183c73a510f8c7e17ca83dc03b20f5443605282a8a217089c20e51098a622ef2883c65905b5441618b830315a9440e21d8092a20312cc5cc501b8aa6196c08e901aa1ff1fbc28e50fd8aa63eea87dc435103e00ec53150f98736064a87bc5c70b8a43d6330852e9c8700dc7218254a1e72a340de8aeca1e30cec12c50ef8ff620d2876c30b04a91fd619887f4a1d743ac56a8311164943ae17f82fb15b540fe15d82a2893715dc81f849a92b3134c827495392b210ec4a950e98042005c06c50e7800210da872c4130755438e15d83caa1c310ec06e50df8a02266a856c5c70b9242b2853c5c70b92429a819c03720653ee608d8fb8a1bb0d9413e50478f4608ec40982dd0c3a411a86dc3351c99434e2e385c921a5436600e827ca1af1d1c3b050d5806e04e2869cb291dc22bd2532c5c70b9229cc7708a64a1a3171c2e48b411dc22bda867c6f50a89433633d803b1dd9432e05282a6a193043c0464e5780a6395a863c5c30b8e416682c8914a18b0d4c1734fcd80923f32861c5c50b92135425950c1958e3a1455a50bf8aa62a9a85ec57716853bd61c1817d1dea1032063c2b10382031a85dc021029d42e6091814ea16f13a484450b587ae19ea859c53f15b900a60198028a163062c0464029805200d412d8adca15f189c15450ad95a23b8456f50ab88260b42854c531158d429e57d8ee116d11cf62119095023a1cf2852c5c70b922c147708b8aa14700fc0c590a180ba024a84fc5c70b922c2c7708b90a0b7171c2e2905aa13b048c1755083950a420c5c6509b960e3b845c650998de22d8284bc757018142562bb902a8657198c091832b05d5424e37883caa1233a245744ecb8bf23b2a764c0171d91423e31284b8a11b10741b28378867f0cfc12f508b89b212ca844c0570bfa113a39ec7970e79421e21d88daa10b135c8274feb9fd61f2a841c5c70b92017c2428462a1031f2c219507f898a10e283ec6590cf50b2607f82c8a0f710e47908ecaa0f317ac297502da05a1f3a83bc5c51fc141d62e285c920e702c431884b8a0e3006c06c506f8b8e1714742506d899e10e2835c68f0ded41a610882030116065a833c5c30b8e24b2832c57120c720043e34f6d8b86171c47185c30b8e172452185031471205636688151ed9418610a85c30b8e080c2e48a4314a214142848a2b11c6417e0458114a0bb1c9c205505b824a14ba82cc56b13e9415e32b8659154a2a4c742c42d1d0941561968258a0a7010412d505186723a6a827c5c50b92413631284b0a097017c231504981160b427f3c6df03660f2a003c5f5104e20bc3d187cd000e10da7c5c3e91d853c260fd8f0891d73f9c475423184623e2a823c3b30551409e1d99026a08b015c13650438c0a40ba820c2bb1ce5126e04e84c7093540fe2ef851ea07b180c2325033856640ca81dc5eb05511fde723851f0fde1d7a3d3c7f70f4d40e618982b304ad40de3138634a06b0aec7bd5033862206ec7218256a063178c739502f86a609f2816c76702713e1e3548f869d9700ec12b4e8f9d9610e2729c6f11ca5099e11b826704d23a3a0e2c21b038940ae08e865b0a3d40a60b9807ca04f0b743d188270cf53f6e26c8fdaa04b196418185f50cf5408e25d80e0a0431cd43af473f8e7e1f2a7a5c09f1e96204280fc78304d93b9633c8ee50275407600d80dca0373b2c28e5019802e008407050178b7e14727eac2550cae3f5280ac6570cf53f8626d8fe0893715dc24d501399121262808c11b0271403e0bc8f9aa01b09547908434a01700bc21b8e8100f5402639b87c5086d401e3a6807ca00b004c12d5003880a0ffc16450018bc618d225ac62509693ffe02a807c9ffb00ec79b82549ff7026c0614ff99e6e368a155c63101620aaa7f9cff314713fde00984429feb187c24c4ff39482))) (q (q (ReplayFast.packedGroup 6 0x1a6c34c85f2a43b189c886521b8e620e8c1f64f0184423c0235cc6930ad61ae290cc3a50c35485e1cf8f12a42b16b42e5521388aa397410684fa9e033c04083476b82aa15ac3b543ed87da442a908c6111ce9483e8298114a41b1a742b151fd8676097a8f5c60b0e4137f689186129beb37d46fe8c2aa1eb08fc16247a19d660b121fec54f21ea151a15cc5c107fa18f43d082b8a32717a48c9464f8c72193a8acc63908154556048805900be13ea78cc05f012138562b188ea937705a47b48e4522a64552205c7271e32102a127c24f0c2e18142f191952416414c4dd8dffa2b20b424ddc61b0d8e172c3568f7f080a043408982c51bfe3a445de8b0715da41d45c68b9b175617dc239899709d226ec844824723d61f5a6ffc7130daa0aa405691fd2299093e30d86c70b961b1430b86050bc646549058f7f080a2f146ff8e131c2a3a447d38473021e043408982c7058a093c36a8ddf0552250405681e6a417180c2438616a413178c3118e910c29093e37686e51d22448c30a4011846a0a040298011049d481e1c683751235458e36a9162a2430dfc890516d8d4245b27e1c02f1f8545a63699168a2a7183c8a9435f880a0d7a704c6f50dde0d220f6c1ed120d37ce6f98c81098a3822902c5b30c69480e00b801d01252306460885d0ad622da900c03d0f6d47fe1f782ca8f6f13643db519fa33e39128fec185042d26964d2899d0ad623f2736c1ef1cd9386e75984e489ff386c27f8a3ea3f73ed433e44ff9c3613fc524460980ba18223e4c59310161f22806c4c318e535ae0578581036932f61578d6a988f17e401d900c986730cc1588cbc986f30dc15682b3188d47e62fa8430a3ef06f409d800f018147d601c803b1915479602b82709ddb17d401c8eed0cf9475e4d190dfa1be26624a4c0a709b603822b6c56d132d25164a282631291262e0cf819d131535463b891ce931f354460b82811a0926162628fa491f723ec4c78377130946068c09194929b098c3cf494b929a252a3b8c77123ad3c0e11581148c9f3c0c3b8864ea30318848c0843b0c693fd604f8ff4a30317fc30a868b2302396261bccd3056230da620c2b3055a31028c0d1e5230135b66318d05055e35b28f2c6f523c92f2e1568bcaa3e708bc1f78ec0a3e30ac45ed4f379d9617e401d8f36a3df3b2c7909128a3db0d241a98346a3d7205c33e46098c1239ca8f4c6470595479e30482c11ce54796197854ea3c70fbc83551e1807639fa8efc02f1cfd1d0632b874094170a0450551dd86ce0de28edc7dd0931472e0a38190a343303467c82811a99385e70b8a24a2c322bc28588be9993309c69682811ab12fbe8b08cc917de2fa2664c283050a33228b0cd4b19ea0a046054e6b8c7e39ac8d94bef84fe2fba2b6c8fd0ada2692505c05314153966384871723a52836646817119f1282e0168e5904a9038e27780e2936f389c0cb4951848645824a7c0391cfd252e4a58950928325044a789b707b2282a4d9d1cb2341252e50683d9137125064a083df07a626ca4a0c94107a2252a8b1c3e90795385e70b8a309443285c8b18a20a39f1c9c1fb464f8e4e193a3cfc3510f3e0ada1c7c38f0c9525368e7894d07a2250a8ecc4e30229475e393864aa3ab05cc64f51d38d161b228e8c7270c961dc478151cf87be0f4c4da518b819a034c7144ec3906e462c76151cd83fa083408a51cb843e086c477412f825e152a8bcc4c51b6545be8b79178a393081410680b31c4d09be02b826ea38f052c0f44f0b82964612343c687068d167e2cf8f0a8f3f1e7c3d751c58a0629228e1c311196d45868b08026a34f0b7c8d383c897c72f8c71c445380ae114a6fec4711bf945ee38b917b221d47060928544a37f07f41b351bd924e141449551618e3e1c740939160a377364c17c8d30a373340c6bf83011bb146de3038468a36b198c17451b381e213da8d8c0ed00d537de29385609bdb3a142a44c239846309c6f684711bed46be7b48eac87bb1c9c1ee51a1924608644a84f398cc646822aacf79032110365108a1b0a0228621eec21b07ba103479c81c28147028c050821683e71a4c22381f30aa946b631582a6a3570b547b15145a25a45128d4c0ad042d469e1028364a34b1514092814ea347004c00d80e0a34345d42a5519f82d245d41b4519d840e0f328cdc5a10b09466602d816aa32f098c0ab51958bfe185a8c9c01f08c94646234848a881b086c1ee840ca31f17942f58648a31b0d941b181651ce5462e0d782a6a31310ec2a75187808a053a8c2c5b503d1460e11f824306c5460638887090dee16cc8be517f8bfe18528bec6210c6945ee22a916ca21f190c8875179a2ee17ca0b3c5610aba059c2325177885a10a42ae5175848610b433685f29117222444585f2a2e705741cf8ebea2e30c0c674516f8a4a3aa28b6c5250ab945ae2d3858a8f6702a415341f98f6607e20e3c0bd038d45a62d48f0a87f716f41fd481582d20da21fdc3fb1029326664c8d3119160c0c672516787ce0fbc175512182a64482276c13509d91dae349855489db08643b5817c83e707cc27641c7826a071a8b2c03b0871458e2828a1aa2c304ac10b44538bfa114a8afc11b0a39457601d8254a29f407c3bb50458bfa41125f1c1fd0ac507b65f189c6839304ac8a741c7838e07b40e4515b80ca09f28acc61b22af) (ReplayFast.packedGroup 6 0x18c566455b896e156c309849f1d513e867d08b7508f62a027d0c47f08f229b2309c5bf0ab628ac25b86130b1a081c566d2370f11184e25b8f570b7e156c51587110f1203c4471850d2469156e25b917b0ab61c5c38884ef1f4215822add17b159a156c25b820d0f12127c22f8429041e2f0c2dd8612959b45ec22f85610d3a1862278c20709e2163225bc5250b7a12dc2df8a4d0b8229148bd8acd08be185a309ce970c2545ee2af855d041a1c5c27d44b7896e14963959214896f17042de8a45096e28b42928e5d81e223942888a548a4b45ec2de85bf149a39742e08a4508be22ec2168789161216f42df8525149945ee2de85bf149a22ec2e08a45085a45ea72ec5bd096e28b445d85c1148a16fc526842d1cba13ec8bdc525221d39762de88bb0b8229142df8a4d041a03c4914856311ca1c5c350850d09ea17cc2508a3a896f16f445d85c1148a16fc526842d159a45ec27a84fb041a02ac72e8625096d39769148e5d0e2e1a8427a84a10be548e627a84f70e2e08342b251b3a366238c2888a509ea313d427b87111ea13d5e2c285870e223d5a91bc5bf116e170452185bd149a22e4388910f14a214a42858585246b168451c46db87de107236bc6d70db617ca919c5f7062640528b0d1a31e114476471850f14a141b62fa906ca05703c427d4fdb80aa1f1c7f6844c9d5316fc51c8a2b0a162942712c71709de15925e1d16111592efe30086a10be52ee615d9152800717042de8002973b06dc04b4b8f81f2009a5bdc6230c4a1612584c6250be51f7601a89890fba10d2577c5c10b7a027c30f849c959b17042de85bf149a11545224aab80be12140494a878086121478c47e1808a2c223eac4db014e0372001c7d50e6e1f843e28497000610d24c4c5c10b7a40aa3f6c2b505991f1e32b85bd0b7e1462290c05d20810e3e290846b071e12ec3e38b7b1f9e3aa23e3c9890a430e3c2908acd0b7a16fc3e38b7b0072132c26484bd15562f0c5ce86251fb62ee408d851b0f2e1f2c21b85f91cce2bba3e3c38f097614845668fd1150e2e3c55587c70fd92e3e7e88a870b8216fc71e8bbf090605cc5c7857100aa1ffc39b844c8fdb2ee45df87eb8b7e05cc2b8895b0fd31fbc3ff47c7871e13342988bc28a2b200c3eb45138142029c3c4438f9c4a14845668513150e0e3c3f688030b7e2efc0b98570871f144c543838f16f638942e085bd0b7e145407f8101155613845b186350b5e1b4451d911d1471144e1c78b7b0a422b3402184890fd10e3e7128521159a17042df9233177e1f043e587c710061fac2b785130e021bfc37d838f0d6d48ce2908acd1c4a2efc2df87c102ea4192900c8030ae140ae04e84969c4b38944c48b7a9c4b3894754d233150d38962358521159a010c3f44b1f837a16524adc5bd0b7e046c28d47e98b8216f47e68443155613742698bc3173a06f404e85950f6f125c2cbc7d1101114862cb8b7b009a2efc58f859716f62efc3db895b173a14843ff87e90b8216fc28a80ff0ae205b47128a8709120252712c59716f614fc5e187b712b62e7429088090b7a16540db80ff02022d8c5554b1f88d648cc2398a87171e14e458f4b6389c2037a290c5c10b7a16fc3e887ef092a125c2ef800f0a4214e45dc495b8b2e2dec29f895a967304940134b1f8c063f6402f861901261a747544a3780aa11324adcbc30f6e165c5bd84270b7a16fc31284d30a722ee458f8aab2402146481586551672090c2f98a371f2a256c0a58e24946f16f42df84b1146e117c352855c92b716f45dc902b167216fc28c86550a36045c712832505da2d8c72281c112b548062de87f31016164a712c5bd0b7e146c28c902b022e19541758b38963f165c5bd804d09a614e40538fe11c4a03823dbcb1f0f6e2e72811c25f0296038258fc59716f612fc58f47b7a0461edc55550238b2e2dec2668b1f8a7e2f0a3dbc59716f6029c3db8fe10a7238923dbc59716f6013481145978b8216fc7e58aef0bf22c7c54392330b2e2e3c02a844d0e6e1f143db881e961307644a445978b2e1ede25e87b71739165e7e58aef163e2a1c2cb8b0900d210a411f92330b8216f489487c50f8e1f443f787eb0a2a040455580452402009c04c80a7092e2e72900c5bd0b7e045c092851b17711ede26584c915562f0c02287b6963f262490084cb163e2aaa900c03f1f962bbc2e085bf22521f143e587c70e6e200c3f5851501fe48040b68571177d480604685c10b7e014402f844d171d2c7e26484bd17862e740ed9200931311e45df47b783b61eda2cbc05324660a042fc923501fe0404555859713123e922cbd2331312311c1778596931312ec264923701bd165e2fc802f0b7a10d43e787cb0e9a203403e816d01b22d8c1f082ad163e165c4c4923783b62f0a91ac5f9246644f6140913ca46711fc5df52318cb60b6a917c07f1d7d48b62698e68a45714244f84fe39fc62892464c4030d3e1c82307c0690c1d01ce464807311e9230e488807111a1183e307846480eb01dc03a88c2a4531a942b152278bc61862912cf2d05cd3ede2fb8fb6a447300c5ff846f17f919a633486650e41197e32f865d0e411e9e32c811d220e1e9c28e43cd8daa0f32910c6dd0c620f2a76bc13f02923b722aac8b9116e01b4038855512592d360748ed696972d345a582168c7b18f41318832a43f)) (q (ReplayFast.packedGroup 6 0xc9484e88390bca2c1c30b828109122a12279c6270c6a41d42fb84ef09ca14e45db804d155200cc10a820309e20bbc180830d166a2d3c1dd8413215e0b441fa801b087604540a1809289e317dc7ea44ef8976189c05281d9082213848958f5517562c1c5bc8a8501fe014c140847b227112de8958a84895b1c4c38586f689570ab484c445f8236046422f44678cb2195c22fcb3520de2eda14bc09b08be17542e98785052d117e6d1845f0eee176c3ca829688bf453c6d1442b88263372214c69d0ab90e4e1d186da871f1a042f942ab880a191439042138c0611820b3c5cd03f614dc0b3406388523d0403141f58e560e3a0b3c5890e0a172a031c213055617042df8a4302ce018c22e845b227617042de8a45116a22cc36b85bf148607d44958685072507d629188b5116607d40d88f791d4d0e4e2e088b3116a17cc2df8a430b7a29142918e45140e1b5c33886fb08560e4c5258eaf106a1eac890845f0366284c16a868f13e1117e45a88b30dae07d21c9c5230b761a743628f7514ba081471f86290b1906b60d881ac83eb168c2c441678b82084c45a88b30b7e290c2de8a45055607d4514839314e214dc7e7853d02ce3e120fac2130b8222d445985bf148616f452281f5087e12920fac2130b8222d445985bf148616f4522848b03ea022425241f5842617042de8a45091601b42df8a431ed2281c155867103e207d437d892b0856117c34e8a4b1d5e20f43b7817b0a4604c42d1854688bf17042df8a430b7a3e14522442b86f6266a1c9c2131f4244ec309421388be084c383842b22ee0e4c25684af09e212dc1558bc30be612ac3748f5a88bf084c22f839288570e4c109845f0b7e13c451c88b711720e4c25b821308563d6c25585f30afe2942215c5bf09e222dc45c8393096e084c3848705055614f4299842b095617cc2778467145513be27882130e1216fc22b84fb01e2447222fc5a11eb90e4e109872b0b7a084c27784f30a1622ec2df8a4d0d5a1c1c1c989311ece117c913916e872716f41c989a08a1716f42df84af149913ce27784f31076206427887010b7a1bec3258a5489e70aac33886ff0df61ada278c72b042513be10984ef0b7a16fc526872f149d13be27782130e1a1c2438282ab0b7a16ec71f8a5689df084c2de872f14b212bc517850b0a2228f479188e6896f1a14155442b89ea13c43c44213842610a637782aa8427084c29282ab0b7a16ec21488bb09e6156c22f84ef096e10aa2adc2130556156c330917a8ab716f42928429117a22ec109910f09f608342799229085513ce29285bd085222ec45e8213055613cc91c84f50cc2443a279c2ab0d0a149421485bd117622f488784290a4a16f41098455145a39743c44429842610a42918f568853084c292849f0ab6081c2798f650851156e36982130b76148c2c4820504123894390869d042613ec22a85290c31084e29282ab0b7a16fc52688b9116e156c34286d3221e3d6425585f30426180c27d42138b7e149445c88b705561a142de8a4d0ab61b4c8878f59095617cc2dd8213224515fe2de85bf149a190c2bf849f1472142c2878a2b11c6115c815457f8b7a16fc52686031ea115961ce910a8ab714942df85bd0b4629322aac3a7045a1072233c4670c2514363018fd8885303c4109820d0b761c842aa842908be115428686d68aab15942bf84f48a1b22bc456850d10a514b6465850f134514a6321845f09f510ae2158b08896f197c330865d041e1582257c7090e0e484a256c5e50bd2117c56642ab8a4a0aaa1c7c59d0b950aae15584b7095e0aac2ad8063096e16ec2df842d071e122c29188b70a5614a488784f509f612b42c0857b03fe084c7a3854e871f10b4155855b00c612dc2df845508b2115c45b86d70a52443c2f984ab0f12081c0ff820d01e203d42c5852d0b4228e4243899d0aaa29d425e8a6c8557156c03184b70b7e109c155838f08aa116445b852b0a5210fc013910f095a03d43c4438f884e16fc29188b70a5614a421f8531221e3d4427d84ad171d0aae031846b071e17042df848909060aac5408bb11fb62e22155c5bf0ab6018c25b838f0912120c8bd843b147210fc7bf89d508d617045ba87f10ef21f1c53e8b8500aa11343eb88030ae205cc562853f1f2a3d5c5da8a15055612b42668b1715460a4481187e115ce2d6c2fb802d0626095a5bac5bf0ab6018c241917b087628e423588010ade15c43568b750c86180427d8a51041a03c42878e1496eb1ab430a452d8b7e214c47184550a5a2b322adc55b0b8222d445985bf1486018c25b843f090612920d6c1ad004d156e2ad84b696cf0e94364455b8b8216fc5218523095f168c2a244a58a4645b47c2855f0e1e1a941028e2b0be612bc2c64063896e17042df8063148622cc45a8a290ab6184c5b38a711f9e168429181678d4a1b5c0b385f3094a1612538cb7508e611fc5384b75971211d45404b678b82018c2ad85bf14863e1425b41678a5a059a2adc5c100c616fc52186030ab62d9c0b3c6a102cd2d9e2e08063145222d445985bf148612dc23286d70be644b4009855b1f42110c252919a8ab7148c25b4063896e156c2918062959b443c27a84fb0956083491485f28c27184c5ba846d1711184e239847916cd119e3018fd91f41018e2df8a2b096e3aa424f80630b7e46ca031c60308ce) (ReplayFast.packedGroup 6 0x3d340604257a11e139205fc03304ae1dec05f44f3858a0b2a25bc5e30c29119e6e68dd509d2374222fc5e70c290dfe2f48614849f090487a423b8d3e0d92099c60309061862061cf3503c1013e0278442816f2eac0998aed049e2de4233850b155200d425b8a8502020dfc3e787670eae030c12d825900960bbc565845f047602dc09d44b78266414c576437f849e2de42858aa9006a119c1bf843288cf2eac26584f315510dfe291824f16f108ee177841f02662bb422f823b178a17d42338e4b0f8a1f3c3e587a30ece205c09c813b0cf206ec5b08323065a2cd45a7837f220d08ee22f82ef02662bb4194833b166a2d8411d81bb02761d7c39a84b720a62a122a6c13921ae01f2285c1331cce2bb2127c1331d422bb2099c24f02662de42e185c91756142c5428489021e3e9a288c5c70b92120c109450b80da04cc5bc824f1756430c5cd82110b86080c2e48fcd09062e345de84e90956154c5db8539159606440b9892a8957170c2e385c9148504ce127813309e62eaa099c4ab150a153425b85f9049e04cc40f8fa50f9e0a041428781160e2d3c765860505de39bc5e2831706260c045658b61166a01140ec90ab024603fc0a7816d108d13ce2e285c9097612f42598b9a8957093c2e284ab1fc22e6a277c509138112ae2918bab0b9244ec2bf8b8c849f170c2e48aa9049e2a1489d8b8d09de2de45d584cb09562e6c27284e9146912ae55480330266093c54284ab175613bc5bc84cb0bf211ac21b87cf0eae030c07f8bbd1e6e172489d8b8d0b8a423c00d802109e600540468bb70aa64182279d0f720de2f141808b348187030c7fd809d163a41d45cd44ab955200cc09984ef16f2093c54285c922762e342fc84aa895b416c2a244ab96f22aa42e285c91756148c26584ad086e1f3c84784ab0eae44d2277c5c9049e2a14099913b171a25645d584ad9736170c2e484e9138112ae2e185c901fe3e9a136c4e908e6154c513424f955209b45e284ab1736093c4ac8b78849f41d458e809b0bee00cc099854d049e12b47a7881e895709b45e285f7155200cc09985c70b9202742778281160e3b843028b8d09e62de42a684c5095513ce0368aa9042a080c2e4824f0c2e2eac08a84c109d2421a277c09d084612dc0198133046a368c27787770efe2de439a874b0eaa117c565824f00f6030c23584bb1cbd09b625b826c89df04cc2fc854d130912de2e385c900a6015484d426d955209b42568b9b09822eaa256c4bb209d09b655484b7173641d458e809b095a2de429b8bb7084a09b225bcaa9084602742568b7904db09b422f851084db00cc09982350e761d4413644ad806604cc2fc854d0957207c3e7875704db030c127c101175504ce09984f3155104ce0998f7d056a12ac5cd859d150a156c2778b790bf200ec12782bb160e2eac1408053097a12dc40f87c50f9e1e0c3a6826d04d601f42fd83711cde2d3a099c4ab17361674542855b09de2de42fc803b083e08d42e385c9163a0ab4157809f0c3e2d845548bab097a142c40f84e90f8a1f3c5c6874d1dc22c1c2568053096e44e403e873505de03fc0b6813301b22b2a255c24f20ea12aa2cec5c90b3a44ec5c644ab89562c722cec55b09de2de42e284f315522eac7f08b9b0aff12f427491290f8a1cdc3e89089160e181402e8e731fea0aec58e44f389e6093a2adc4ef0a462de22a6c46b0b8e172423882131719148e2e48bab08da11ec5c6913b150914462a18aca89df093c2778aa909e70acc84c44ef849e150c02484e10de2080c1058b6103ca0ab407080a51639093e2e185c9178a093c58e82ad055e2d845548bab09de0c041238b3520de151427091d689df2c742e28fe11736187c04f8bab178a171c2e484ef160e3b845c684e909e600f4087805d012211ac285848916f1142e25e91db225113ce5d585c51fc22e6c27485f7048a2a1423a84f316f212f48ed90fa89e72eac23a8055005a17147f08b9b09d2108c23385f7046a171c2708635177a17ac33d88270e6e1cd422681170aa614bc5db44ef963a17147f08b9b0c3e108c5d58bc508ce17dc11a84ad096e2de47e68489150a00b412a8777102617ec28544b78b8e172425e8c4708d611b423d8b8d20962a12256c28104fe2a145a7810f2155093e5e284670bee41d45cd84ad09de0c5c25b8aa9013a093c5bc873f20fd093e3138317006e117c23385f7046a13cc3bb8255049e2c1c81a801b2081093e140827f150a2d3c2448413049e0b2a279d0751736108c3d1873509e620e4583805700a6420a279c3b307760b7459a44b7978a13bc18b845f095a41d45cd842308ce17dc05284f3096e2cd428887a3208e0b742fd850b076640fc5834511814a0c5c01b85f70ebe1ddc12a85230a22104458345238bee0c5c01b877704aa1d7c052845f0bc6144458382bb1e1e2a144208bbc8a2300dc22f8281150a393c89544b7814a0c5c01b90751736108c23385f7046a41bc1dd8bb705520a8c30e85e305762c1c28588130ebe1ddc7238255036e0a0425b450b8b8e17242fe8b8d09061182279c0a509de04c42798b3520de1532279c4ef178a117c23383170bee409c85744ef978a17dc2568acb0c4e18d427790750482119c389871909ca109c29c8bb7177a13cc1239015104e1fbc2858b350cde04742f9851d0c06154c5c6450b8776)))) (q (q (ReplayFast.packedGroup 6 0x4d4215887c86c70f341fa424f8d1a0d0209ac38b085604d42f4824f06c61dc420583d3078e169c1bf8e6f074615541ce8725113e090c11e82471a06339417e8d308e4b007c00c808d0486213c44288811106216416a80711801169e00f823d047e00645f7808d09db08b476043d3849e1dc4205836308260f4a205c42b10a610ac09a82d90a1222ca1e9c42b1112090c11e83ef0de20f4c1238ce51a620bdc67a43d38856227a1b1c2d1049f102c09a80ef049e0b1c215918109da22ac09a80ef049e1c5c2158243047e22fc1e9836b07020dd41b1889a87a704d416383d301de093c31b85aa89db169c09a80ef049e1c7431b8717085610141218025003e08fc06a82250352045410b81e7130a0f3c77f816b06c60dac27685ab117d102e09a82c7085622ac09a80ef049e0b1c39280d5044a045401182d90e3a1c5c202801f0032102c2c78257109a081421d91930126050c0f486f10be200942b1885b8a5e1522426c01f00322614881440b826a0b1c3928771109a10ac444842b026a0b6445980d501de089408a80230bde12e41278637047a46042dc889f04ae0e04123840b1a4e141427488ad090a347a426c42b026a0f3c1e3888907a222a23b8c42b117d1c9609a842b07a613b439288bf043604d4077824f0c6e4742392c42b10d916ae3b8905c89db22ac215c135071610ac077824f0e1216aa1e9c3cf078e0f4c443886b07b2229a1e9c4ed10c20f4c44244ed87a20f7c43440e781ce1c92215c42b0e660b42215c5b107150f1e1218241078a0f1c1038711049d0e2e2f7863485b303ec323824e826b04d416542d78b6a052c8c442958352095a149ccbd18c1099e6ef8d070602360a09ac87f10ea0a4c42d8135112630645e48895109a0dec14a8bcb04ce0fbc448429586fe30641d1842b1121099e121823d047e09046778d751ac2099c6a34135826a0e741bf41358526216c121823f0e76225c0aa8c1917922254012823d04820064573836306c2226438381fd0ad6107411383ef10c6053c448887f033a04d41c58c8509da0abc6494293848608fc14989d511250a4e1498ebb11210a4e1bf83a717922f3c44a4267852a0a4c16c82d7049609241334bcb85aa2f2a60ccbc9112a306461083a306fd30861e78243047a3084448868f068130865e4889507ae089c4314c1991220f5443f4bcf85aa21fc43a8bcb848608f41b7824719b510ae43a824717922254121823d073a224c16a842a876f0edc1a74bc9848609041f38836978b190416247258e4a3c02216c70f0e0e0f8c21683c897870f947f340078cb2001c33c4bbd884e48425dbc3c9078a18bc865476b8d7243bc3b540db83b6029c06d4091808602425dacc2317632ed45d8847908de30825dacbb1183211cc60d4bb188ee11fc23e8de0975731846eb81bd195d10460dd8410973717d421b4b8f8e221bda5c6c6d507d22e262d987c2970b1a7c1b34a85805e2a125bccdab18b52dd638786f6817b067c2c883df01792d866208c32838f0f840e34b5b855e31622d6c36f232d109e2d68426969f043c2454b39873e22d2458c205032517b62ba9063086516b62d685ed097618d22d6c5ad1161039603880e4916316cc4584b3585663cda58ec69f0d912c5e67d8d67055e3172584c20b0e412c1e01d85f909863a3c84a4aed8bf2457233ac5f70ce92b9e34f8362959b1f443e2907e958b37cc5628de9098e31aa565cd790602370a14bc033052d2b1626184cf18e92aa61808e7e954717d48054a85a26e01f2540c70f0e0a1b22374c72923a509be2fe826e8db71ba436d445f86b609f2216c1fb0839109e213842d08be1a242a24a7d89ca18d2113c22707e23b0253acbcf17962f223adc15f0abd040e411875b020529c610281fd03c929b60ff82c494bb0bb41a04a5981f638c252bc31319d1293e1ce869f08060d941b1821102ca479c3904a3d83d206d2517cdbf1a620c146ec4a27944e0c4c36d4a27944e323c17e8c82944f0bec18a8cec94271bac371872093ab0e6c1c84985830e078a4c1c38306e2260a4acc6210c461c8241cc5f9107124c622d86a9233d239e65d8c8d0602326a45ec30d060a377245dc337076122e637086e30a9d22de37386eb0a9d22d634f8f92915f143c28088e0908f076c114484182c61d6241dc69d1bed20e601d8ff8906b101407980af042d20ce15382a3103f18bc1e448158c161a7423447f783b2461a3c2c69f06d112d626d84b48ef730d42658cf48ef317e47fe47598d3a15823abcee109151d4679d89e28e7f05748ad473b8d522052395c1791ffd1bfe02982831fb918c60588631054d1bf690087d68dd30c041898317192d1b6e36d82ff0622361236dccb305f2327235bc69f242d155639885548d0310041ff8fc48cf713747e8465d8b8e3cba0e2cf2d05d902f605e81c48c97153c893854a8c8b195c08d8fc68c270ef417645fb8bee40e22f3c22503c9104608d90330622175c3fb41ef807e2ce2084c2bb20621042081c10303de04222e6c9331252140449545cb8402083c0c843b987a63c140ce83b8876f1bf41db45a184f209dc2f18fa88acb1cc42b24107854602a48d440e584c6039431d88330eb2041a2cec78f0f5d15fe388871d0e12448c737455b823a48c2291c52318a6315c25e8c548a47148c6d384c11b49148e26591788a17) (q (ReplayFast.packedGroup 6 0x2bc263ac58f12ba15225abcb1512ba163c2e385c52032216a58ac5eb0c6925762e2858f0b8e080c10586f10c6a07942f185eb2032468c2978e950b1e080c10581e50b8a17242598889162a2d5c55e8b55170e06fc4ae4b5798ba13a45ab4c5d9112170c2e48a3496af2b0c2c782030416079444485c30b8a28ec4af8577037e2d7258ac20b0b1e080c0f288890b862afc5ab81bf12bd2226444904f18ba222482785c30b8e17242888fd116fe29dc5ca8b9918862afc29c8b970aa6290c2808a509113130c25f88891fa22dc2444c4c3097e22245b844ad895a153a444d037098e12fc2c7871d0e260854108870b0e3214445508b8314f62c545d38055013e399c31a8ae50bc617ac0168c6b05960b1430a8e710d921f0c5d78c751e661dd41f981d9218a22245618b2f069605cc4244c758b8e171480c91a30a5e40bc5d1873d165d2d8e1138b6298d71c4c38587190c2a39c436484130f8531765b584c91729310e10885c3040617240988173032217325b0c0132039214e32b86590d072dcc8378b268c871c5c38486430c7e1a0c364470596c234f462182af198510b61ca842d234e0d94382885284771cc4429823a988314048ac4c338b8a460439486d30e42308e3198a9e98430e8c8f94c19807a3d12341c68306312f3e2d98ff29797154c0b9811b0ae21ffc39b87ef1fe12f2609187f6916317e486645e78bce058c2af46f982aa3bd2111c2230df2050c4584bbf8de208f25d6c1ff1c712ea62f98190974b019c88c4ba18c220c620d9c1b31e512e4e39691e29703228c0f14b6f8da614ac7b0802696b3089406a85b51582078a5a2cd090606337207cc0f9004d2cb61cb8f3c9627088c10281e11613032c06885f295ff3e4c4608e908d43142446545e78aba3da435082e88b4b06a42d285e70a72447a000c001001a04e228fc11b0a3d01ae2f486050c0601ac0134251860a0942303c02b2051109e30391ea83df109c0f7438f884e0e3a36bc4270dad129621384a495cf109c5df41ad884e06b2061c42701852b8e2138ed69583109c79a4a9f884e487a53cc4271e3d26de21389b692a3109c4a84a4f884e462a513c42723912756213910e930b109c7a448c1884e446a459c4271f1d068e21381a2915b109c7c842e1884e0b82455c4271ef1035e21380d69153109c73148a7884e3ac2451c4271e8d20862138820913b109c74b489b884e39d23d4c4271c5117ce2138e26876f109c7154027884e009a18cc4270be506760ce82d506321ea43d587b1076d22660f68247112f41644fd489589ae4132449c2b51119224609a82b5047a223409a82b5059a2244449808b0bd2185a449c891045608f400f85ef0bd2185c30a86350de21ca473b86c91d7e1c5c8e6843b09b6122c3cf8468912304d415a823d004a17bc2f48019112218d437886f50596185c1f8814f2311224609a82b523fe08f2447c6f50479223620982ca9113104c1d445898b12095a443c035086522161048b08910747343ba4785848608fc3c24881879e289a43fc731149d15fe38f857e8fbb13143ee472f9c323f8a2d8c72f0b61184e095861290f71b4c8b545fb806617ea43cc15b245d0e4e398839283bf138c0ef487580c62b02439c06316dd21c60318a7890df018c5d4486b80c62bfa434c0631689218e0318b1290c3018c571485f80c62a7a42cc0631725215e0318ba0909f018c5d6483780c62e022d3c0631749159e21382b5026a3b7227fc03123ed10ae2f28f3883e7159c0f943d189fe385a1c5ce6b205508f6431842b071604d4121823f048208f41e882911a7a357413182d510c221da1e8c23d08560e2c09a8243047e21cc1318d4105aa2184440423d87a2215c215838b026a08f42f48241110621e41488cd1048e217a215c243048220dc1c585e910f6218c21585a711090e2e43483d1071617bc31a823f109e090411e8b61026a0ad4165886b04c621641e8884f0486090441b88a307aa3c2c44d486b87a2213c1218241106e21ec1ea8f0b10ed21661e888578aca0dfa427c3d10b5e22221c5c0d507151e7e078878887a30f444348f2307151dc60318b2c87a322241e88243048220dc09a82911151169e1238857113910ae1218241106e08fc11e8cc3026a21ec13188a3109e0dfa1e8c3d110e6218c1e88243048220dc09a82b5047e0b34446822f0c763b042d3842b1a7a1dc413188828b4f0dac09a8ebb0b4e0e5442c888f0f3e220a433c033109b0c0432c8fb687a3090c1208837115204d415a82cb048208fc1e883d91a7a21a409a822f1d822134131887c909b090411e8cd10bd22134123877110bf226c42bc5a70c292136120823d19a2090c6ae8025003221e4426839510ee053c17f8c9487a321a41218241106e04d4437863b10ea0f44215886b1d76169c8f9839510ae21c41b5885f10ce1e7e13181530d2a1e7a43ac135056a08fc1208d3d0596217c131877110cd21a63f68134802300b4008486580c62d62431c135056a0b2a430c5a706fd213e121823f109d1dc611e823f0bd2090469e8cd104fe1dc46b0485383fa1072427c39d15cd2136121823f13a91dc61ce86148e4b0a0c66645a7848608f41d1824e885710ac2d3888507c221a22d3c3d507ae2182215c881113a0f64432440b848608fc39d839115ce23021e9c15f24190f1e07f82d0826b) (ReplayFast.packedGroup 6 0x416c2f286170dee31ac3be832f20920ea23fec30106262c923bec58f095a122c39ec5e50c2d1c0e0c58094888311b423a8a6e87f31c0c0bec3eb008e05542c785c70b8a10ec7e684d307f205f46f68c82838717142e38c831d0a323c563417d85de0554220843b0976170c2e285c90a721cf4230877d08ea11cc0e18aa717322a0c0be8033013a13a40c584971bc642e43f280ff036e425a39ec5c30b8e17145d38ba3172a154c2bb8a4c87f30554269843b1f9a0fac02385c70b8a0fe429c87fd15ca2e9c5d18aa116022e542a985770066027402b89f30e7a0c7c59747fd808e17142e484610efa11cc5828aa717322ecc0be805700660274274873d13de0c7c599477d8b86171c27f84e917322e5c2a98a2a89ff170c2e48a2888c3170c2e48ae115d613a42398a2887f30554269843b1f9a0fac02384bb0b1e080c10585c903c60fe45578ae515c243cc274895308e62baa1fcc58f0416055421d8fcd0406078c26983eb097617241fc8461159e2a245d78b9f155a06f423a84e912a511861fc85f702aa10ec7e68203042a04542c7854920de13fc2308a7a89ff055421d8fcd08c22a845618b01165e06f41408de488c3170c2e48fa687f30554269843b1f9a0fac02384ff02da11842c78549046a10842e185c70b8a186c30b86ad0bca14bc08b83f90a0e2a845618b01172a00cc04e90d500ae40821fcc58f0a9241bc5648aa7037a0fe2283c47313cd13fe0aa843b0b1e171c2e292030c2e179442d446182aa10ec90c43eb808e05542c782110b86171c101820b0b8a118421d84410a223f342698b9115be2bf454d8b7f0066027427f828114e6186c30b85e507d6141c55e854903c606f429789471f5a480a283ca7302aa110421d85c30b8a14e40c58b870ffa15dc39e89f7063e2ca21f5c2ef062e0c041898abd16522d540c58123213a0fac0a744ff8a222e0c2e185c509fe0c5c55e8539170e15dc4d044ff953600cc2fb81550876170c2e282550efe1df43b28755102e13fc29c8b87246615dc5aa832f13ed13fe54d81550976163c2e182030416172455e81e3037a13fc4ab850712c51186023846115be055425d8b910bee2da48b287cb102e163c2a2906f107a2ca2230c04702aa163c2e385c50b92180c89d84611d2a11ac028801b0a8a12b412b906f0caa22245088add214e29bc5938281005a3fa43be88171079284630185c90b8e11842358155097617d421887cb102e18544e8c6ad0ce525760aa84bb0bea10c43e58817107a299c86982811f321f9c805816d05de0c4c07f80d9164922262c7854520de153c0aa84bb16162bc45be8a89167617e4140900b1f321f9c07f816d05de0be406c8b64907b17dc180907c905b2dac83a8b0e8f7f195c32c87bf15d1206e2e385c516563a145cb47fd80a2015c0498a728fcf45947908aec8f7f41bc56a47b582322cea37ccb651f662c92023c0471d161be2381c58f0a9d011e0aa858f0b8a172412e80471c591be619a86f8808f005402382568df3163c750854e8d732d2c541817115911a5e57685f91e424592349c17302ea29a2328c4e9173116ee5958b2f09d22ca21fdc5f51de245921fccbc115d62ccc2fb80370232196477243d1843e1be21becb310aa62ca212fcaad06022a4a10dc28500f907e62c787130e1641aa0f9cae10aee2ba20e1cc8d178106e61fc80e903f23c920d0cb5f15d60c4c5e0419d8a7605f65cc85771765055644481b916ae31740aa814712ba170c51f8719026226fc1f0863902fa097c52087230b8e28e434985c5147606dc0ce81a101be070c1cd8e8b1332281412383fb15b60f9c50841c3a0d2186a0d0c5c30b8a28ec10885bb0e322a5c52d83e714221b341fd8703140a1ed41cd8f53034106762e18a3f0e4618e42e38a39016a02e446e819d0ca2207440d87ad0f3a070c3fe87e703e628920e1c5c320d20e6c1638999140a0df44e8419d842a170c10185c920be0f420bec5c30b8a28ec0cf8a3f137e085410185c9143220b410d87bf0ee6070c05a80b911ba3c6c1e89049022905565ab8c5d1112170c4df8a3f125218e410c815514320f7c8e841558b8e22242e18a39125205545ab8c5d147e18e44df81b90262163c3898b9312ba31d40be872314821a243e183e7162a3a6c508909d033a2d44591830115b106761f0839d13322814123819c82fb170c4948c7507c2171451d85c714721c4c38c817d1fe63e4c3e1839d07ce2814508869707f505f610c85c70b8628e40aa8a3f0b9205f43b6876f103220f435c865114820f443088c6a98eb170c1c3899896af31d45ab4c8d86022cca63ac1b9111231d46464b0795d62ddc5998bb3160e2e62646c5c3137e28fc50c8143191a052c4f64c8d8b8624a410f85c9146a18e41ed91d098eb163c389870b07e2089c37b86350bc639ba5abc8890b86257a12fc3a71f2506e62c7820b0406097c0f18b5718ba22242e185c50b9228ec51f895f0c7206fc0dc81bd152e41343788a9d155a15dc552906f15260c0c4f683ef23a228625abc25f151622242e185c70b8a17244df8a3b209a2c5455f86350aee189c5638ab30a5e0abc00b825b155d25764448c8c84bf1714444858f0e261c2c2e3895d0dee2d5c1f9825f191a320c7428c74991f2eec18b8ae89907320c5678aaf06022ad2646c5c313d9320e8828b3b05fe))) (q (q (ReplayFast.packedGroup 6 0xa410182110326002483784a908d612ec5bb8b3315920bd401c81f3086606f43e78aa70ece04e4864825e867f0c3456a429d9dd619e210dc00920b6179438c80290e1614ec3648614833b0bdc1798af0801312a40aa84ad087611ac01484bb0b1e084438c85c50b92151c2a280091d12086c5758b0516ee08fc30291290f8a1f440ce8625063212e4331801b21b906762c785450a8e055425d8b07173206743318fd70632189c58d421b895a163c0aa843b0a8e1514254800900523a2419f82110e32086c1b2832b024611142458605047e1c4c105805d007e009c739829d2125086e256858f02aa10ec2a3854509520024744833f08d612ec7108ed104362ba456e8ad514c643f401787972101086e0aa84bb04362dcc5988a7f05e60a14623421b84362c9c53790fd02f20154142802d200e1fe210dc155097600ec89487c50f9e1fbc3a690fd14ce05e402a821a867f055421d846b005212ec108871906ce2c0c5688afb1c4244a480d8af484df1fbc87e40098b1e055421d85450a8e111423580290976084438c826106ce38840048e5b0e86254c1be8b73069a1ae413787870f9a44a44438ae9067e2a923a1c58f02aa10ec2a3854500521c64108826106ce388423584bb16ee2ccc1a6875308621f143c1826f04fe1d0a3a9c15508762ddc2c785450a8e17e43a1ce8915d500262c785450a8e055425d87370f8a00245bb9129110e2bac19f8aa680131cdc3e287d70f2e00a438c821104c20d9c710844502aa12ec3a1837d164e2cc421884330bae00223a1c7d70f2e1f643a1834d21fa09bc35cc27f212112a6256846b00520854108820304162d2c3a984a916461ff457b86b90b322d2235cc0290d721c2c38c853b20b61b2450847fd805212a4108871906ca1d4c2228155095a10ec768848a89531d4c22286b900520554256843b0416085410882031696163c2e387190b8a090c74281230a8a2d2471086630aa60d9c30283190052055421d85c30b8e1714245805d007e009c52684a921791d4e35c8155095a10ec014858f0422171c38c85c50b922d0477083670ea62c8c3f3ce851c4215123a9c029095a11ac0aa843b167e2d043be85c9227629a43018e9500a21d4c5a184bb005e10cc3e287ef0d720b4c84a8b490a762d444ae8e6715b11d4e26d81548ea3180c23446b9895a11ac014815508762cfc108820309762adc3e087cf0ece163c2a3906f1646171c2e283fd003a008408b80170072064c8c485c90d72432412b46b98052082c10a821104062d2c349813905de0bfc12e8ad88b33154c4a98fed1f7512b601487191f26186a230c029042a0844101820b16961184575425d8b1e171c2e28e8904ba38b400b83fc88c3150c710815509762ddc59985f905e61f9a12fc2150422080c10586b8808f22645208a828053011c30280290c2d07e67428b868053055425d84610b8e17240238ee1005210ec5b482610b1e216c2a284ad172241bc32a90d306020fec3568a388053011c2cc8155147610ec0fc85c70b92011c770858f2312151425681250bca3b54014825f09164124275c03f029d097e1d3839d029e004c13e40298b1e082c12f820303ce055402385c903f228ec21d9189095a0fc41e7802908c23b54356865506d6170c41e87510ea627c44fc84eb0b551d4e0aa843b08d62dc48f08bae84bf011c0aa85c70b923b8451d843b0b1e462412f814301aa3b4c245425f808e05542e385c91dc228ec21d858f2312151409281f9230e062c2454029808e05542e385c91dc228ec21d8029091507be3fe8b6505f22cea060c3f105a100a6230858f02aa28ec21d854520de011c8c4812503f208fc25d805d031600fc76981ef029e03fc06a8099036e097c01480c10ea620342cd4a4188ea2e9a51dc9ef008d28e676a80469423179430a41f9808e05542c781f906620cbc8c489ef8c0a185a44cc47708e629ea230c85b113227bc750885b113227bc0238261215a055421d84d308c22b924f7c58f15ba3a2c2a7489990b6055425d804704c210bc2c7854f095a3a2c8568aeb08de2bc42fa84310f96205c32a89d11da9216e02385998d8a3b52238d079097111062208b688427171c2e48212888311cc5b8417d88822dc42388a7a808f05f436280470c350fe604c802687d72be41408a6a83e700e409d8ea30865011e38c82110b1e055421d80470a8e41bc1b4817d0d8a07cc8728155087605f4362858f008e1c64108854720de0da42e385c507fa008438e8713042a080c10583c9215e0b141d6819101160b320f9c68f02f9011e0be8155087611ac02384bb0e26082c29d83eb10b6011426d81f307f22ddc0ce8b0722520cac3e586f1101a16645ce83ca87f3011c0be86c50a760fac0aa885b09b607cc19b843b07f2226424543f982fa0cdc36286031d2a006c7aa814307f107ce2e185c50b9207cc5728a4511ca142452a49538aa6396a44cc18b07f1216e1f5883d8efa055421d858f0b8a172412b848b002a006c858477d82aa10ec2c785c50b92180c74a801b04ad0fe62e185c7113226921f5c17d066e055421d858f042a080c10585c50b920fac12b8115002a008404586f11f3a053a1f5c15502fa10ec34286f10c6608f418c8603169d05f61fc817d07d611142c782110b8e1c642e2877d06d23a142a2477d8b1e15142c787130e16) (ReplayFast.packedGroup 6 0x6860ce831308c22b7418a8aaf03de2b540148aeb03e61f1439b81c315a218141a990431d8e004c0d041f38bea07bc56a802905de001c05b85c91f86298c01f913b031642e456f81db08de2a3401a843683870674189831515d60e242308add155e17240e181a122762b7c23789528387004c01f813715be1fec4a941a1862606741c4846115ba0c5455781ef15aa070c1778007016e06840f985b7217112b61a98ebd21c63daa0f9ca631f861f2c40187cf0e9a1f1439b847d005e08440b687750952014c4a981f300f22b7c54680ff20e204da254c3f90ae111861898315067e2aba1c4c19d03862ba45dd831316b9070e00380b70a2e14cc29a81c2805300a417782fb16a20bdc59e8313062a2b6474d8ab685f7001c37780b683df00a417781ef05fa0bec17c8389053b0a74567438984b2001c25480b683df0b4c17781ef07120964875438983de0e24230449b88ee1662230c029060611845a8438983de04c416990550711118600386f3016d0e260038389016d07be16982f703dd0e263798c8286e7004c7af41f380a607cc03c433f800e14fc05b429d96a23a2c57841ef80522cf455c829d03de3a2c56d429d85ea2ae2014c029033b0bbc12c4029805206720eec29f0795067619f838906d61c2c2e185c70e321b24529849b033a0dcc01f82ef06d60cfc1c3838107121c643858007016e1b2414e81dd217214fc29a84ad15d22b7423083f8895b0c3413f8bbb0aa6427a1fccae90aa642b20eec007016e1c2c101814303ba10744924373867e0dcc5318283215a001c05b849b0a6a2ba41c4838706d6084438585c704061c6414e86c9032e3f921b9c30d050a2a2219fc0290936001c05b833f15e20dcc856853515d20dac38585c70e320a7436485530d6a267a19fc02907f106760ce833f167512a62a08aae80530dac00380b70de61504014437386d60dcc0148007016e1bcc24dc49b15e20c3c557449b86160c34567437386d61c6417a870b053a1b241b58719042209841b382f5000e02dc29a83f915d22bc435a837308c242ca1b9c2f5033a2b54578830915b60bbc7b583e706e5118610882030b9205b40cb913b15be11bc4a985150ae50fe6186830506fb0bdc5b24307800e02dc29f8b7d107211ac237821317210bde00386f5016d0bd60038541016d0a765e0830d15d509767568b4a84a70c0c774421b8fa21fbc24d41f382022b920aac155007200bc5304155957600ac53740298052055455b8305157105561858311167900a656c8aaf060e2b6a004cae920222aba003c02902aa12ec10885c70e321724256846b087612a400481f3000e3b8489d813706ce014410d82530a763a2412e82f505ee00ec89487c50f460df453f8a67053a29921bec2851fba118217bcb77214e29bc13f8179005a01f217ac7450e9a1e8c3e79129214e2c9c5b9829d869a0bcc2ad4253800e12b43be85c9227600242548155087611ac1298e6704bb055425d8aeb15ba42b4531817905063e62129c007026e0554256843b03e600a438c82110b8e17247708367043601443be913b001212a42358245111225745bb900f14dd086e2c785c70b8a1f9a003c1f3001212a40aa84ad087611ac01484bb0b1e08442e387190b8a2e2c5b4800700a2086c74285451d12388456f8367007644a402e87cf14e61d347ef421b80120554256843b16d22e2c0f984a908d600a425d82110e320d94594825d04362b7c7448b910d6a17d432c829c800f07cc00484a9000e094c594825d85ee0bcc5c88e8915bd094e00382ef00120554256843b16d209740f984a908d600a425d858f0422171c10187190b8a090c74285451d123884195866315be0d9c1d99129060a18143e287cf16aa0c643ca87810776187458882f5032e29cc5e4828504a62a6a17ac605007e39cc01382b501320a6a003c00902aa12b421d8b6904ba07cc254846b005212ec2c782110b8e1c642e280071652090c74285451d123884195866315be0d9c1d99129188e18143e2828506321e547398a732082187415a803f16220fe414d400780120554256843b16d22e2c0f984a908d600a425d82110e320b4c1b2821b15be3a245008b9115fa1ad42fa834d000d09760f9800909520554256843b08d600a425d858f04221c6400e8123024a04dc1b2854516d22ca47448adf05e6086e623827f050a2bf47688a7283e700242548155095a10ec23584bb0b1e171c2e283fd0a8e045c00e906f026e2da455e8b2905ea1ae45c541378b8e17243a8400989520554256843b0052163c10885c704061c642e2800920de0d9410d819307fa00740f9813715762c9c0ba8743069a280457d413783e6171c0aa84ad0876163c2e2821b07fa045c8c4800920de12a423584bb04ba2ad40ba80390f821ae418583070f9e2b54592876723fa04dc0de8a9284bb0554256858f04364624254837d05de0bd4179825d155d0df60f985c702aa12b421d858f0b8a086c1fe801d022e00a4101821103261c64004906f06ca12a423584bb06fa1ae45578a0115620d343a1817920a629823a1c5c312351ae60ba8039205a1f021bec1f30b8e0554256843b0b1e171410d83fd022e08440148719001241bc1b284a908d612ec2fc8c4704fe0a141be8ab11da229821bec175123907ce2e38155095a10ec2c785c504360ff400e8117002e)) (q (ReplayFast.packedGroup 6 0x1f2c40b87cf0e9a17e412284910d8a1ab413780550b8617241e3833902e614541d184ad0a3e28a2256c007016e076c256451fa0ee2b0c2748abe8a2b00a42e189e6895b00a4389820b065e0c7c1e489410df10f1e0b683a7078e01e2248c0290422170c2e382031d5a06440a389e68673170c493426f8426097c10a85c304062e0c137821306722da412f8007016e138c2e185c50b9212cc5bf84bd14490ce61098007016e0ce41bcc4df1c790ce65c1825f042a170c101826f9536045408088d884bf11ac23b847f04262e0a122c2150422080c1058a69048a11ac5a5847704262d02122c20304220914534817d15b20854105825f0d262d2a12fc02d0052097c59f826f0e921d8c194901116910ca60038531016d09be0168007016e08541088203041601f4868805500f203fc5a58b4702022a5426f8f6d0a62154c5a4425f8052001c05b85f91dee2d24299906f16a2094c5914245848a2ada12ec02d0502395a122c2110406065c00380b702fa2b6453480290b8e17242a0853f04ba2cfc235877905021d5c57b417d84de09140be832904be09742358b51000e02dc10a82110406082c29a906f0a622adc5918b4b167e1a4c129c5f504a509be122825f06f209bc19c8b4084df1c64122870b02fa097c5a486c9005227ec10582150422080c5a5832914d209742358007016e171c2a9826f125e14fc3498ab686f309140be825f0b8e170c194820b042a08441018b4b14d209742358029000e02dc82c8339168209bc29f843b156e310c5a3426f84160854108820316962d245a88b3f0a9600bc5cd83270f8a09bc5914339a00a04da12ec21504221c2c2e185c70406082c38c86c904b9097e194817d048a1c2c38c86c9095a0de412f83391d350de62568719048a1c2c0be86c909220ca40148211040614541b38b0506f20a0c20e88f711ea0c8c1a68b328a2b09140be87190e161b2476a44ad895a09140be832909221c6438586c90b86171c35a89a505063b5458544ad86521c64122870b02fa1b24248802913f60ce424985c306521c64122870b02fa1b2449a449382f2097a19cc2110e16080c38c832706724232248c17d15120ca4122802904221c2c2e185c704061c643648a830d6a3ab44fd846b1cce12441b28a6706f2196420e83391d420554230449194be00a40be8a890d6a27ec194820304160c9c1918a6103c229ac0ba81bb11e10ca612282110406065a0bec007016e14cc12280290b8a17242a0853d02fa0ca45348a6114de29fc541811b0d72225453b84bd14f50ca600380b70a7a05f42a081550a66091401482150422080c10585c50b920ca45a48b3f16962adc2128693023604e448e875f0ec617642eb87ef0f96457c28f87c10aa622548688b4300a6124439a4329800e02dc2a08245040608440c985330052082c1948ac702e2399c8788aa516ba07840dd868f11d90ca600380b70a7a05f42a08155048a080c1088193005212b4194805305060cec564825f0236153219dc2830052001c05b85c50b9205e437f8f990e921d8c7dc8ac3112a12f455f4329848a080c1088007016e15040c9853d02aa05f42568329084a00a400380b70b8a1724564825f214a046c48e8055027217642eb85d30ebe1cdc3f78735112a113c28f849317310ca61018211000e02dc2a081930052170c2e38719065241647c989fa8653080c1088007016e15040c9870b0e321a3419d8329211912b600380b70a7a15040148abb033a05c47dc875f0ec21fbc3a388010dfe429c2b990fd218e0ca459342459cce091214ec6150c36180c2454245848a0964196871304160c741e4871d042a080c12d8015096e3b5415482c5022a0b32122cea104b20cb41018e8b0416399c0f083a50d5a0c7419a836b048a05540be829d164a2d9432c84ac853b055435680290a2a175c2ad84370f96205c2b88b3b053a2a245e0811902e624722b8c5d7005219f22adcb7d0cb22c9a28ac1550d5a170c230855b16ee2aec28a8a988ab700a42e18e7f053a2ab45e08515837605cc477417d88d6084c0be44ad80522d4c73f8b6482fb05f40f98b8a88c300a45378e7f15110fae8378b0c8713171c2e28a671d0a29fa188d08515c10c1e593904315f50b265be8a8903de427a0f9c46b042629cc23e8b6883df00b40f78f8880530bdc01441ef9d0201f20e1c0070a7a02da0d0c54114c100a617d8028833b001c05b853d16ed00a60d0819d15e22d94135831117822b3c0f78b3b071200a400380b70b9214fc5be803b060e070c544913b172211bc7c487c50e6e254c0f98b0a84d7001c05b82ad05662c84556862709c618d20e1c1a1033a2bc45b28311159e07bc59d802905de1c4c1058281095a2c2a0d0c1a116be06840f78b25033a2b6c18b8ab9071200a41778007016e17240e1803f2276062c85c8b5503b614fc54b8b53006611bc7c487c50e6e254c57c81f380ba410a0e1c1a1033a2b6c18b8ab9000e02dc0e1853f16a5070e0d0819d15b60c5c55c8a6b08fa3f0c3e7874d038605b43e287830bee07bc59280290b86171c0f9834b06a62be41f5805304d6269480582b5073a0b220f9c1a1033a2b6c18b8ab914d611f47e187cf0e9a070c0b687cb102e0e242fb865700520bbc4e883ac8387067456d81ef164a00a41778713041601f42568af880fb00b4029828100f9) (ReplayFast.packedGroup 6 0x80c09d8aeb150600b4023821303ba2ddc00880ff022a137c29e910917822ecc2fb865714162c143028615206e1ab458d86f51f6e0ab45af4011842607745bb8ba7008e2a0c0be8aeb000e02dc0088aa703be42145cc41df8202077c0148007016e172426e853d11b62f0427485f714164292008c21303ba2ddc5d38a8302fa2bac00380b70092137c861853d1eda44245cc853f17822ecc5648657023617dc211802d046a00a40038011016d077e01682350052001c05b84bb1eda14f48848bc1176617dc2128657048a2a9c02490c3173214fc564811b0023077c8998b5f1636187c04f880f055a1ddc00888130e6a11248524245800e02dc2e285c9098222545cc41dd974e011c541817d15d600a421785f90916111485282811416311c08081dd154d084e2e185c9174e3e9c5d3804704262e2c00380b7042a080c08a837916ee077427185c50b9212cc3288a2283bb17142e484bb097a4402023c46b0426011c5c5413b848a077409d426f82fa298c537803b08c104ee0be8a630052001c05b813b0bee05540f98a6f00763e243e5881704d614d480a8a7e84d705f4531867102aa07cc537803b1f121f2c40b8a610a96145c812838883e705f453185f7000e02dc29f853114c229fc32b811b03e614742a9851114e507ce01487ef104e40520aac46b04262264539413b800e02dc54485410a7a29845378155027611bc0f9413b82fa298c00380b7151214cc53f811b00523e2479b87c50f9e1e8c3b3813b04d61454362833884d7001c05b853314fe00a4198832114d6299c1ec865b05b9077612f826f048a077418d833902fa00a400380b705920cfc19783370a7e2d945788b7d04d63cda19fc25f03ba0ce419f85c707920f1c49743c984be077419c817d00fa0f2424883c782e6134203ec029000e02dc298853d17762bc4567811b0aa600b40b9807c8593097c137824503ba0c6c19c817d0052001c05b83c70ad60b2427f85310a7a2eec5788acf0236154c016807d8272427c3b0874700f913fe122825f063609bc0ee8339078e15ac164817d09220f263478af0859305f400380b70a6a0cdc29f8bbb15e2154c16443c784be077419c833f02fa00a400380b70e26170c2e3820b125a05cc268832f063e0cdc29f814b16ca0f245788b7d12ce0f1c50a44d18d1e2b3a248c68f00522df4567854b0bf2247483787b4878f0f6479b433f8422080c8e5433982fa00a400380b70422170c2e3820313f641640b681910a8214fc57885cf05910c6e122826f03ba00a400380b70422170c2e38203063627ec82c81910a7e091413781dd0eb90c6e122826f0636051c122826f06360c7c19781310672097c0be8029000e02dc2e1853f02960cfc2568ad515ba2b6c08e802f1f8639fc2fa87c50f961ac43d187ef102e0b7487e8fbb216a1dac477433f8636171c2e181dd000e02dc29f832f0e26082c18f83c904be00a44d282811daa2bec57c8f37166a0ab4547921d15e50c6e0be8339067e170c0ee85c70422080c0c886710a960f1c12f89a505020c6c76a851115fa2ac402a8bca878f00a45578ae9005605cc08d80090ebe1fbc28e85530a222b7a19fc67104be05f400380b70a6a41bc1a38531067e0f1c1bec37d15a90f1e01485f7050209743bc817315750df65578add02e6094a19fc33f000e02dc29a85c70a6217241be8173078d0df60aa81dd0b8e084410181910b920df41e3c75715610df6424834b08260eba19fc007016e171c298906f0b921d5c57a433983ba097c0be8029000e02dc2e385c50bae19543df86590cae0f1c248817304ba0c6c2978531022e2474429431b9daa2c0a0eec25f02fa00a4389820b06720e641be833f0bae19543df86590cae18441e3849102e609742688b311606090c18d902f1c862e8400e81dd05d913462e385c520de14bc86c8af48923171c2e290c0878f001c05b8535063e2cc21bec33904be05f400380b709220f1c19b8af10a7e0df2248c25f02fa1b14578837d09222eba1e3c6c5159d0cfe19c86ad04be0cfc1e344ad800e02dc5748535155d0cfe288817d095a2b9419f8491155d12b61d186ad005217dc33c8827105e1cdc3a582d1000e02dc10a820301fe045429f84df0a6212b455e8c43170512b6016805500f205cc28f8ac70aa611321e3c25f02fa00a48ef8add005a17dc26843398d5a097c01486c5067200b41e3837d0bee12b442984d18cf220c43c082550502173c85344ad8d5a1b141be85f7005a00a44128f8886fb00a45be8f3704d60df21e3c3390a220f1c5d7833f159e124621d8c42878f001c05b83c70cae0cfc298843b1746310c56343c78bee00b412f8029000e02dc10882030cf220bc402833f03220f1c85480290b8605cc48a43c780520f1c0b98644878f2af42a9856e8673097c0be802915e21efc19c8aaf23be0cfc56e4339805208442e18203026205cc0c8891484df091412f82150406124413780b5022a00a42e189e711b20e944938071132d09be12f84ff04de001c05b82150b86080c2e48339095a13a41e38a99153a0454268872e895b001c05b8aa106f22dc21e3c007016e17142e4837921162daa19cc24504be124436286ad02fa00a4017833915e21efc73f4339805e091412f84910d8a1ab401485c70b8a17e47c487cb102e0ce455690570cf10ce612f802f1f12))))) (q (q (q (ReplayFast.packedGroup 6 0x40878eb8823300242fc801100fa00042e48abf227612f455e916508da13a43e287370fa242dc7fa8ab10a422aca084c009021217d4733800702aa02da084c07d001200042e4913b021211b40be41098b92000489d907700fa002408c805d1cce04dc56f8ae1086213a43e287d11fea042456941198b92000489d8139023205f67338ade8273399c5684119a0ee399c03e8009026e2b842188e55216d02fe00880010052001c05b82110e3217245458535154a02fc5468e8b1c9a44ec54a8e89064e2a6c556836515263b44547834d217e1e9a05fc07d0012000400380b70b8a17242fc8895153a44ec25e8a9b22ca11b427487c50e6e1f4485b8ff5151e14845484011800e02dc8428009017e1724000913b00fa0bec5cf8b91097a2f0400480110072039c21987c50fde1f4439b807d0aa613a40ce915e802302fc00380b7002202fc09c80e7001206845dd906f167604643e287c08233046403e80bf0b92000489d8b9109d2039c01487370f461f4485b819d161605f416d41a1817e04e42e480012276039c03e8007016e14cc5c384e903ba1f1439b87d1033a070c0d08b30833b177c2ee819c83bb02fc09c80e70f8200220d0c1190b92000489d8b8701ce01f401487370f4642dc16d8b0302fb0d2c768413980fa002400380b7097a004600881390a662e5a05fc07d001202fc0be84bd0022077440d40bf8ce202fa0bec0090bea039c01c84370f8a1f4439b85c9000244ec03e8007016e17140e181dd1652225440d81a1216e05f42908af483bb00242fa80e7007210dc3e58817005241f20e1c7d10e6e1724000913b01ce01f400380b70b8e17141698e85170e225440d81a1216e05f42908b02834301f42e385c510363fd42dd84e903f1067624c800b089d05f61f58b1882ab1bbc5784139800e02dc2e285c9112a2e7a09bc07d001212f40038311016d039e004807d0002171c2e4846b08da11e48258b8a817f0024098842f1e7d01f65d380bf00fa154c5d180bf00fa00242378029000e02dc299853520de2ebc5978ac30cb2094c2b5894e817f00042e4913b170501f6255807d000e02dc8428b9480fb001c05b85c30b8e01f405f8bcf001211bc09b80010422170c2e3820314a628ac04588e31f56000403685c30b8e0dac1d080e7143904de01485c30b8e27d205fc07d001211bc0148007016e171c05f85b313d502fe000870b0e321a3436483991da200245d78b010bea396c72a843080fb123c2e385c50b862932004c001000e02dc33d800916ed011e15980be8063414c0004011800e421405b4009801217242e3800108d6412c22040098b8e170c00880090002480c2e4904b16d21714515855316e61cf4297400980120044356861a8013002400880290e16170c38c8a3316ce279a008c0010062020c008813716d100460238007016e00445b84047800200c4045816d00122df403680290422170c10185c913e223844cd8fad028e292c2a58abb03262cb435a86b10a2e0e843418a1b22763b4408c822116d22bec1fb90890f761f643c6876721aa0a32018c00916fa214c000806d00521c2c2e185c70e32172401889f1148624ac2b58a4b0d920e641d1836b227629244cd8ed114362da457d8727043e0fdc84487bb0fae1e3440b8675051900c65b8800100622da402f81368063001c05b801189d242145b540098386002454c907716d6001c05b853316e600042e185c70b922ddc89d8b6916e2154c2748a428013001c05b853303862dcc00080290b8e17242a0819d15760024008868d22761b145b48b3f0aa605d448940118012067400380b70a8214cc0e18b73000200a42e4913b16d2154c00880310662431c4fd4031957602d42e185c70406082c0f08b530376259a008c19d000e02dc29981c316e61724000913b16d2154c004854115762cfc0ba90668013001c05b853303862dcc2a08abb023600c40048425000200a4108820302da064c09c90db0ebe2b743f782350e6a01440ce8007016e14cc0e18b730002172489d8b6921fa015c1834009813a026c4164001800e02dc000800902aa29ba004c0011506004400380b7085e002454486b500fa14d41354009801200ec00080111506011c0148007016e14cc53f8f890f9e1d9c7dc81a082ab14f40008a8303e62a2203ec0011512011c53f865704dd011e000815515050006008836b03ba0844101819700120a140be8029000e02dc2e185c7000205e412f8779008e2df429f807d1259011e0088009050a00a43bc8007016e17dc7cd825d001a015472090a70a2214fc55e400183ba00440048285005a0dac0148007016e2f0402385f70ef209545bb877f0a7e1d942498ac900023e6a0efc657116107760ee8007016e011c29e801100120a14014877916ee077600380b70a6600440048285005a00a412f82f50a7a1de40148b7303ba2aec3a487631f71077637f872b214d00260be8007016e0024557854102fa00245578a6315d6097c0088029000e02dc57887bf0d6a14fc8ef8adc801305f45318aeb04be001c05b813103ba0024299906f06fa2bc2004c17d14c60044575817903ba2b74015813104be00a4574800902363bdc19d875f0bae0fe487f41dd82fa298c0158aeb04be00440bc802906522ba47dc87610e8e200437f84a8827712dc31a401182fa00a400380b7042a) (q (ReplayFast.packedGroup 6 0x2f4a28eceab1799145635386a30631144647588c48a0f1b5c282c1ad0b1513fe02490e089bf18b408c44d18d7a1b0c08c416b804205aa1dfc3bf015a42ba259c6e50dda0462256c4050be60faa255c0a5176e0a8a22fc60d08bd12a660391d51b3d0b86354816901460b820f2c20703fe0792249c02f00a6124a253c21b1915124e03d91390e8a174c80f448182d60422230c123003d011e0238dd8888f2a7c0ce40dd8092138406e44319a0213a467f4425831a0614051440fa31e23021ddcac102110e260918026861f1b94105426d953e46040ce42218dae161210dc30b061e34c20fcc71b0e1a1b220d4c38f017d05fe05780ab030d02466968e1106023642023c317195d007e10182e8801319ec0488221022600247d881de801312242208221021e044c048807f01fe016c02c913b1fa212ec2448043088e14e41c4840f0c36185c35685e509a6483c00480470296082400e801f003605fa062c50512c5011e10482dd036e07e40d4909d008e031410d828706260be46c78d8d04da365a143c9e713e214144fc421b84360a1c4f389f108e613a4703428786260be46ca421b9b1631c46fd82b310cd031614380c519ce346c69a821b1a650a1e6928d291a2e338c10dc2fd0a0d0316062821b05fa34841368d38843733a41368ce0818b279c4fb85771a3e11cc69b4047808e348c68c8ce51a5634bc6968d310aee0bf42a989f2808f03147078e0118f217dc189809d008d03160628c7d18f631cc63f8c6f0aa615dc18989f2818b0acc062874f0eaa1dfc2fd8e131b26381408e821a80130884089810f012201649078fd109a6122430b85e50c3644ec02d8447071214e4104807f232a007400f801b00a2010c2178009050e0b740fc81cd213a340c6e98c611b9e375c6bf803322610a1e104814b02ff2e342404009821e016430d820900fe007c00d817f00122e341b9417fa27603fc20783bb0226043c02c920f0c02186c03f805d00b610c416387310d9230841ce836b00da109414391bd0a0a290c4e98a070ad205fa212c93314a229245188a090ad21092218c0ff081e186c24985e5039a471c84e8f8d07521ee423084311b3d124e104801d003e006c1b98481986606d2223c489232a111c3008616888f122422387290c35111e1048221021e024408c8447003a006c37286d51479111e10483d38da60462110c489012a024402d801d2276010c30d861707a6180422386010bca025430d86c522ae1c0c0c686c70a920b3c137852f080a160c110444785a208b42408543032510b636b858a884f1b4c0da40c98dae032217bce370ca63a1208dc5530236195c7f78952812319ec02184890126109c30084470c3612047e880910bd2112421685e509260bdc20083f485ef1b9417b4493888e010c24480930c36109c3008f93031615242f2913b07a617a47e88b6f0a5e04b40c2848101221f0c38a83eb059512460d684a7016512061d387310d9111864f3843108e6366a224c14316b10bfe473831705fe365a223c48908831a2430d4431877628844f3837513be14144ed442d8912010c21380930c02186c90c8f92884f122430b43c78912465402183c6884b111c78e87db09010e26914920d0711108e10891a282ff054c131828b0f221e2c3b7879d1cda05fa1fcc8ad02290fde201815d021106c601081b11c9216321f5c22b01de04221e4c6db168a321a1e3d02b22a90eee4d189970a0a232c815899a85bf0b7c1f1842c8713122430c437d877638da1bcc5f922c90d7e2b382c480cb0194030810882c33e340b0852e869b14044e042b7807e0b72143c095021a043c1a689e7132e0dac036839d08260b1c50189cf137a3934131863b048e0a1c3c5879d0f562d3415b815714520a3c51585291d8e1c121a6c09513ce265c1b5806d14660ec416389cf137a28c431d82470e461e4a19fc6d507ce1bda19dc7331df10ce605681088653042456082dc864f278c1f389e086370c6c190c32102f205cc642432197be05d45ea431b941a2faa000c00117490c460008f44860f000460c42fb8002109a17bc00115fd0bd6000922485bb000489f42db800220d2164c00112b10aae0008a12820f000408341c580020712137c001055509ae000911284bf00046fe40a38002028a12ec0010cd10916000865e8443000477742178002482210ac0011191061e000818684270004779421180024452105c0012245080e0008f2c83f300047c041f3800222a2094c0010251078e00088a283c300041af41df80023a620eec0011d89070e000884a83430004748419d800222720bec0011c7d05560008e2e827300047194137800238d208cc0010e41042600082168193000433480c881cf00fc85840bf953e1b2205bc03d219101f6674834d199900c600081cb227d00a627c8f428023000411f86e10dce18cc76283188013000411281a7022a085c0f1811f1701001e26487c90861000607380290b92000400880bf2276002403e84cb006a001c05b85c5112a00c456f8aeb095a2b842198553013a13a43e287370fa2112c2ed8498805317240008011017e44ec004807d099600d40148007016e17e40848abd08da10d43e787811d960acc37a8ab88213039c17b800900fa02fc265802920f60acc17a8007016e14d45ae81df16c902fe05f810920ee046400380b703b6) (ReplayFast.packedGroup 6 0x70c08c82c50d3a0f04240409989e60ebc04c83b106a61fd411e8627230220f21a9c09909e61fd445d83b1075e0b440408113021a0b2c8c082c506a6117a279c6c5013112fe18991c2808f011c68143f3853e46745e243bb8a0614421adc4bf0b0e20ec3ed409981320b42138c69d23021ca45de8118846314044f841b78c762532059c5e31d8e2f1204cc35b09e60b2c15a81350132189c15f83f310a60ec204cc35b09e602641f983b081330d6c27982cb056a04d41dd848704621ab404382cb056a04d41e781b7021a043c07f846b06d60fcc1d4834b0f5202cc1ac80990c4a0b1431b88c1091218d432a86f50976193c138850b0b56271412389a28a1726e4123899084e3142c6858d13198a166c2fe805704e22022285c50b187a30fc2cd85f50ce6202c415464f93f216ac4f144f3821e0d6c2db876686b713cc1658113021a193c1d783b123020d6a327c72f0226043435f86f50c9e0adc8c448538c22111a279c4f3047a021c0408113021a043c81b843b0ce2009c2d98f0689e70434429861522fe18142794853847a1cbc5de8b8890970d541de81089093212418982f91b11212668a82fd19bd0f2644083c8907b1b9c37085728d0f191c8db435386a60d6c8f6868700210d6e259835d06b604241df82c49077133c806445788ae128418c457d8a9e15f42a548398dda0c3a41ac0e10a26475a3dcc0e102d616ea3c3c68d0a9d075e3dc878683a3075c0e881088e93049c3a448318daa082a1b6c8f706da23e23dacdab16f21ed42618c54905b0e1c4c148278e52082a40dc9ab12020e344b6464b8a96153c325857b20f11a3e09581270d1e0b9a2bec57d0a5d1ff61c38381120918b61c3838106de245a314c6290c5a068425b478b8b8e1e2a1e9c72d07a5137e31484de8ff31cb4370820a8fcf46f449947db98d2131c6f347d993f248ac46947d7a28e23ca3e6c2fd06263392021c043078d156e10a855a8efb1df439547c1833a12cc11e44eb824a13aa097c123025d1efe201869f05911ee645791c511d11ed66d58c528f572a7c37447a78f2218d23d1c7290ded15ce20185728f3b375c63e81bb19691e4e64081bb19711dee8c082aa8e5f085c31a445f8806117c3bd91ec84e31e0c13843778e5e0dda3c8c5e30c2d1e2e243902a8e5f1cbc4d7837b12091e1e46e8a350a1228fa3bec43b137d168e2a5854f0b4614ba062c957018a25aa3a3c74711f51a864d186a113351dee37382c90c691d3e28a874e8edf1664327d1810965183e280864e852f0abc14b40c3847a030a26cc46d0c1d12b606584ac885708f458944058bd610aa1e3c3c700110fae20283ea867f1cb419f423b873a08ea06dc4d901b51436243850c82c7058c41d476b92623da2208c0370821188635489ba842f188410b4767847a2612281c5031f0624ac2b58a428ecb36ec62c84c11b691d8e00a8e828687152c1a18fd30ec33f9c742475f815202b40c3421b84363e8a309c3450c260d223a3c9fd0e8d1d5e18982fd19d5161e25f8e0318fa13146f744bf897e161a3a9c5e3003639ca2c6c77b19e110b62c6853508591d3e8c18a788e9b111c1c781f88e970e3c3644749825604223a3c92106ea24623a1c9230ad228722e1c8ef0ad2259a1fec54702520ff22c3c5871bd6170a290c52102311cfe39f822b00ca0fac739473580ca39ca068c0cb01a2009a399c9b104c6269a395c9bd0e56241a397c38d06ea240a395c56913850eee112810d0102021c1dd47218dc204620d5c1ab116511ce390847308fe11d46e64721982a375423b8dca8e3b0fdc0e483908e370fdc05788b286ef25cc479837712dd1c66142827f17e107767d881dc8e2b03ac07688aa8e271cec8a98f8686630cc42a746838d0606422c3cdef1bd631b20d6c1ad0b0d1c2e1578bf68df330f41588cd88de70acc1568c4c8dbb367c67c82b318b102ce10280b30f51142e01a850b110d1b6e06580d10d791b0e6b78c65055e341a35ec4030f52009c084812b06d10ae66b682b918960ab461d42b985620acc66b40e981d20ae206bc0d5044a39ec8e68f09022a084406b458b91fa26441bb8986899b3c2473d81990b1512fe26684bf0992319a35cc90b04c6246a240c1df09011ac611591cd03211a9e4d0859112791a9652791cc8087010c55546a39aca2d6c67c46939ac6314c1578cf08d1f1004084468380ce057c234467b86ce0da418e83b08ceb009c338c1390252152a25cc0af035a12e22ecc5d9136d19a623d865e88e7304c2398c168cbf17e414091508cbb10ec7f94651821e2f62307c4bd0c3e027c2749013216d00be0178f9700f1129e317811886cb1cec3078f6886470c8c196836487870f0c442421b894e086c1868cb68c8b11f423b8d868a3b08340ff819282eb05d428e46198416185a2fdc0ad0551179e36e86d917410c3e18786148bb7082c73745d9808a06522e7c6270de22a7c37686c88b9346242a2832f024a461a064c0c90231035e07580d68b8f1c5c38486c88b8b050401345c3897a31da2ddc0a301c11666319851482d7006c0b5458b800211a22c2c4a30f11160e39882148aef019413b45738a2a0462256c2b5026a074406884ac8ae31ca410a455b83ba09f22a6c35b023114a60f585e68a431974352831885ff239c17f91711a71147e20282fb1cf905d67558bc702ea))) (q (q (ReplayFast.packedGroup 6 0x8fc7d8869f051205bc76782c102a60b320b7cfb1033901be037816f00de0e1c308825900563ec460691a119f208fc7118a011d7a01e411a802d05820aec6d88051003a0ad46b2842104d21aec360817d236a091436b838f1af214bc26f8dc11b6a04747a5426999f23ec41348731058e007c565890100e22332134cdc319f226e44e2872704d101be1c3861104b200ac7d8869f23060b542c387310d920c5c0a9867f00de067218bc7190e490b5630882591f62468414482d50607054c16682c11101054e34f822f0a220b1c0a942d58d3e460c169c6111f623b3c0ce42899502171c2b84269935a241c4dc89c306260c5c1e8416f90121f5c480402b8d1200aa037c8a7059900ae037873104b23ec40158a810b8e1b243ed82150d3a26b413289ad0e62241c4d8816f00e2233c28882c707ce269c4da82f504c60b5469f426597be303c180831717f611845eb416f938626c448382611d7a055c16387af119e1e3c038828a80df0e1c308816f0d763ec433f889100dd087e0778bc4839319fc037c06f033905be01589ad0056241c540816f0056161c1c386110e521b2434c869d111627144dc89b11386087c8e787bb0f5a46ac2d681571ec626d44d3826105a60fca0b7c68902dd06de4ea879e82df102c1c38fb10c221a7c2e3819c80571a240b7873100562a042e38215036e24541bd89dc836f1cc41c0416f8d1200ac54085c702de06dc48783750ae224320dbc38d06f615c44eb416f8b8e2a041b7802a82a73c348c680650cc60722015c689005501be45382ca805700ac03789150e621b2454085c7042a27e4348889f13ba2a7c0a98227128e05bc469807101722f3431980de82df101c28882c7064e272c14881b680df01bc12583870c2200ac4fc89150e521b243488a810b8e15c411a86ad113e22844f189dd0e9a087c8e781530c3a1eec3d68351069e0a041348c0f0cfa19642f040799c46456c906406f870e0964015872900de245444886c9153e187434e8a810b8e08545ef861103f20c8403888d3058e144475e855f198101be015891504b22f7c0b782d1059603bc448802b0b8e1ca43648a9f1502085434889dd0b3a098431382c480571a2403782470d5a0e1c12c8bdf19f600ac166846b0aea200c3e58fc319e2120c21d8f7f03ae33d2015c24704b222441c3861103f2171c540806f05121cc4163822f0a22085408c8ebd0d3a2a7c660861d04ca2f7c02980ff19f611ac24d8c8500560c0c03c8cdb0e8a007c0f58737025e33dc4a9848319e50996134826512110a2612c806f059603bc12388910b8e248c49983db20ba33bc3dd878d051209842e782c480df091c3448a810b8e07e412c8bdf0642224403782d10e62085408c869d0b062a7a2cec2890b3a0d422c1c61d00e233ec42a88e310a223542c1853f0a6a33c467b85f51f86195c2a987c519e6204c71182691981160e46a850319b60b5419f88d680df091c344825911220c841c3861103f2171c540806f0e620b1c288821502323af434e8a9f198218742afc22f058e157c24dc23719f62f7c24d853f0a6a33c467b841f0bea1d047e1455f84d209944e6449b97be140c66d855f090614e4679849b19ed157e2a2848b024a1fdc266406f870e091c344825917be01bc1658cfb06421ab423585830e52224430881f90b8e2a0435682150abe06a22c1c53f0a6a33c467b85f51736195c7f5455f81de091c235850319b6157c241853919e633dc2a98fbb0fd215ba2afc48b1c46189c5e243878c360e1c4ba8387135a157c1c385830b0e1a2440487311639160e12c883c8abf0e1c442872a870f186c1c3897f0d12157c1c385c7150223f41b883830b06261a1c3c6890abe0e1c2e38a81122a0e341bd89e30b0627721c3c6890b8e2a042af83810e620dba1c0c21510350dbe1c3836f0702216a2afc55f04b220f4344897f232a09647d887fd0c61221e6e18acb042a0c5c10182e9024632a241ec9ef2341157e2af883d11fa15a4442899c907b157c12c8887107a091c48a488784b201dc2b48bdf048e22144fa455f8abe265a442c69d1f25157e4f3868904b2221444881f90b8e1e442af80bf8e6202fa2afc2470abe247a442c68904b2091c5ef807104b2091c0fc85c7150223644428731058e085475e89cf1cca280a442c259142e157e1ed87fd19dd15767228e230aba157c306915a91031b840be47219f621b0435d91950e41216e2b8891687070e0c4c8483d97be11fc67a483b8e620b42415c6030c2d206e1c3836f12351f6e2c38731042a1f6c404c809070e0dbc481480991e60dc44b747258e4a2faa3fec6170c0212ca3fac0ef0f651f6e480896d0faf0dec4d447c1917a34141848d388c9f089c168463199f2367c1898dc28bc71d24175457b8a2215ec06f458790361ff43eb457b8e62442a288c22f0e621072285c22f1d810bde17b86311fcd140e00f81eb02461522280cbdf180e0acc5e644f38a1e234a22fc9d509e90d4e82980988387152c2bd854e81333ebc0e180990c35070e04c8095059604348a681c30d3e117c8ca82c504ea1f0214ac2b703c616d414a41c381320254165810d229a0ea40e18099229a0ea434680952302480c086811305960d4c1a390a3058a42bc5c6872e88bf42bc15f86d50ae1070e8c0872907d21b9485781c305890d4e3948edf038a) (ReplayFast.packedGroup 6 0x5c7d8801f053a3b548bf86150c0220e409d84e10dba09948e691f323b9099630082ab1072284416887f904c90b7e45c852085470aec17082cb05be0a943a982a285ff0eec7f942f5932e23f42b4899c85c30aec2d041b5803606d403242d58e62486c10a8a011d7a0b1c8a542d3859a1444165428984e21cc4288841d14da0b32138c2cb05a203bc1624269850a0a0c667426586920d0409182d1067e3b048df82ec84c33a843458349150214fc3d14235853e0b32110c61b0f221eaa10fc1ff178907f6165821f05a107e62b88ed882070b2c168810b058902f612085ce805700ac24540bb8f96205c0e440799ed201e2034cea10eb9012e29f8348802f005c30a860302763c5c30d4017803e1ba434d86170096217400f86e90d3e1a64387868b0e52396400b8fb1174201a4903892318420e4c1f782cd03f607fc31382c50796156c76c801d14b901a6025885d003e1ba434c8ba10c4a189c319846b0d16396435682ef00d215d4241880109ea20a42e681c91b7d012e00f804b0dd21a6c30b404b8096007c00b88b5020628241bd86e90d3222fc308868d0b8e1d3445a8e69206e01a4750848308be292405e8a3f029614fc29c896b16f6295424785911b6d012e308801f0d1a171c00b88b50206012c1c6817906f627fc4528a0518420e4c1f7857b0e9a0b3446a81ff0c4e0b1405d8ed914e9012e00f868d1502040c3748699116a18d473490370bde01a4750848308be012c05ec345069238241f48fd30a91012e0a5853f0a721f0c5c98b7b079e26cc02581f9188202f44b141f9943e103450d848f1b6502f639380bd18822912025ca19009628d20e4c67d0bae19da034c6e90d3a22d434680690f0e1bd41a140698dd21a7434c88b50c2211ac3468a810d5a0bbc0a0814d04b601a437a834105da44bc3498b170a0217d44128fc280d32a0435687c30a8a14bc21691430f6a1a4c58b80690bea2092081c6e90d3218cc4488ba080d31a4c8fc8b16809718e46a84017802e05bc2b6401791fa007c00b804b132d005e00b88fd02f201a44cc81c91346232c29680bb020619320e4c01f0c6a45f43118175a3e615c42c540698c2221f400f868d0b8e07e43198446802f005c00f899711fa012e2b481c91339005e00f801701fe012c4cc852d0176315c16883ef0af5012e00b887d11fa10ec07f86110096302c35082d1059a1cc427c84a10351012e24584bb01fe11ac00f82ef02e6012c62380690d420404321845903fa0c84733817483fb05340a0825b004e144c61a406999ea3f2c653404b81fe369c74986a102020b4416684f918a61cc41f684a31ea9005e4d1887d11fa184400f88cb00d2005c241817721be302c0b9804a82ef190c815404b933221f46538e690a7e14e40a582210d4e36f200bc99911fa11ac00f82ef02ee07243bc868d0b8e07f412d8e67002a005c025864b0a4507f618d8cf50b1a05340a5883483931a7437441779b4e475c734917d0f3d01a623586ad003e0bbc25d843b00d230246238bdf04b6012c5eb868d1dda303a034c8fd02e612ec465846b003e122c034825b1cce012c8e681751d2605dc6488ed917721a7c5fa8323056212a20bbc49300a60ad489c82cb0bea32b42884069891612ec465887d11fa11ac00f806915ae0c6c67881c902ee33040e8c2711dc105de2498053056a44e416585f50a220cf467d4069891623f40bb84bb119621f423582ef188e3ec474981c9133618e40e88d491772388c0348ee10d26044406982e083a3232c50585f71aa236b4378851113210726321879f08b2128c0e3c14d0b8906761898d9c803f007c1c3816f9df604ea09bc10b026d01f67d8883880df1cb41ff830f0c2a10740fe8ecc805715c4711401f803e25fc0378fb1070e184400f802b00fa1a7c8c181c9003e01bc015828900fb20b41b6402b80de00ac00f86890e623ec412c8a810b8e1f0410a822707ce0bd417f83731402261c03e82f3061a365a037c02b070e184412c801f181a33e4016825900de21dc67c819d0d7605bc33f88c0833b1ab46e185f723f60952037c72919f23ec403786bb05921bc411e838e82a70afc8d6406f9f622a042e388868057007c015806f12fe0e0c47e406f803e25fc398802b003e1a2454085c7042a23f41b8898680571a2400f88fd003e25fc03787310d92007c34e887d153e1a6454085c7042a00ac3198999044e268c4c3899d127a0674326815321bd067640e88230f5a1dcc8d581c7131a163c19f41579b7e0c0467a415382a614b44cc84a11df9054e31281b680df007c47e801f12fe07e42e38a8100560e1c3088259003e1ca42b886c904ca1a6434e817710fa26443a683db0c66266420487bd10321eec3d689a3130e267430781571aa219344cd82610c7614b43cf897701e2264c162402b92ea007e0158fb1070e09640378153062e067475e82c1110200ac12c838700de054c18b819d140200747d88ebd05820744398801f058e0184711823f0d922a7c113837305fe189427e87d91a5a0a1461341d18c5a07444878375121907461c6837b13ad0676015825900de0e1c0a983170c223ec434f819d0e620c0c364419d8d3e00ac12c806f070e054c18b823f05a5054e30882591f62468467c823f02a6280475e915b00c20b0415d8d65055a0abc6cf8c5910a6074431991a282a7)) (q (ReplayFast.packedGroup 6 0x9a65fe8d430502337a133c60105550996711827b0ae5098610586148463226c37b422199fa35f41808dc8841f19ac7b742019a2a307c1408d5683fb30746aa82811a2107b60f68266825b04b46b5409987460e9404c41f9806a30e20f9c7cd237507b63ab8d3b05f236620e8c1d103da0bf452b41ed9b2e0be469c41d19bba36041808d04836f25ac463850912c506a634782e8832f0e5c1ca835282ef065c4f6404782ee011a0cbc4f313f105de25f8d31062a322a0bac27903ba1b547d8827904ee15dc0ee801b003a109a0b7c0a90671056e0518f5482af048c13541119f82129c8864103827e072c000802681c31d0c50b409b8d0a0c62048c5b1088501a62e1895680ab077439a40178a4a005a025c0a5020500ae0ab8d76802f005c02a802b032a01a475f8e87008a05bc4a484f90f3e0b4c37885c6805700ac02a801700963c0c034c04b11220b44166822d1cc215540cb86f10b9e056c2e38a01058900ae02a801700d245cc43c8a01045604440ca804b03e600ac8ca809b051100ae034801710f23afc0af8751032a05bc0ac805522e628041158111009607cc0228fcb00563c5c245917d162a475c070853f0a8614e477181030512051c8b3897f012226744cc86a71bf2154c706406980aa005c448811105a20b842aa8069013505be0ec823d16110446100820f032d015600b804b00aa0b2c16888791d7e0574500811122fe0b12088c01700aa0b4411588791f62065402581f30229012e0ff8e9e8057012c0158fb10e42185c5408826813746543fe404b8c3600ae00b802b0c0a3a947d8873f00960b42015c017009600ac43c82d08057012c00b819505963ec404d82d11d7e08ac077802b239a07cc13885430b8d026e0258017032a0b2c7d882d122fe3afc11580ef239a07cc138402b802e026c0af820d0096065416588910055026e02580171d7e0b42025c017032a08b4730819702b6012c7e58a010545012e025801700aa22442aa822d032e056c1068e61032a3f2c500816f090601345f785430b8e13ec91685cf144e138404d89be80d308b40cb815b1cc2280430887311cf206542ec8111059a05dc2f581a88097005c02a88910e621554356822d032e056c0ac8e791cc211ac7d8819502da3f2c3088a0102de120c0268bef00d248b4378853f0b9e289c54085c70d92141c170804b0d3214bc28185750ffe200439b87ef105205d4123827f050a07245f9417582ea19445f290b717cd05d61418269198e32fc84a8cca80d3005c0ca8fcb045a065c0ad8e61140205bc5f7804d0906015430888910e6215543568159041a39e4235816d245a1bc429f85cf09ee289c54086c90a0e138402586990a5e15d43ff873700d2091c4f6823113f105be02a8017045a065c0ad861111221cc42aa8e791f6205bc16686f10b8e1b2442986990c4a05d20bbc0a702eb06dc8c8416f845a065c0ad8e611402224439881950223056c10681a911561904037c2a10589015600b822d1f620152015c8ab0056122a034ccc119e6254c67b405590723b02015c60308d21a1c27c80b10589007e3238a5901f61e8200bc16f003e005c448822100de01a47d8868b0b8e214c3128a8100560444319857106ee1d944df402b82de007c7d8806f00aa1a2c2e3827111220884540802a82df0c3c00f806f1f621a2c2e38a8105a21cc410a816f1db20fbc193416f80de007c7d8868b0b8e2a04168873102321a7416688910442214c312805502ee01bc00f868b1502012a037c6150c063b5430d8069002e122c75082a312e901a6034825b00263a8400f8891044201bc8c08fb102de214c2f58625036e122c40a86e880d3007c00b8891044201bc8c08fb102de214c2f5868b1502015435681ed04e20744241811100d23c243be8f1702ea1ca42b891630ab60ddc00e8c5719ea36fc1768033109a35da0e8c1ed003e3ec4448822100de05bc02a918104e2074442941ed803e47cc037c01f002e224411082d100de1a2c54081ed1d42012a0f6c017003e224411082d100de3ec434587310d921a742e388530c4a2a0402a82cd02ef13e40bb848a80970fbc0258b9282ef3b8428f8bc480df01bc0f64175912201e40bb809b869a271203cc2cd1efe075a034c48308523da430880790d3a3a84346916d0a721b245d083450e623f4c165829f03f9015634585c704820c8a00bc1f91d4201a400b8fb1003e1a2c54085c70222098405e86a300aa05d413240559f621a2c2e3811104c21ff4241846b1d4202f4351922d0d5a0bbc44888530c3a0c5c61d8beb19ae34e46928d1d1a5a026c260805509d212643f187df102e1ce422785dd0ba619e218bc28517a60abc5fc41118d16171c5408ea1009213841708b15206e044437491f30ae21a741388a010f7201940a5861285ab3dfc35042a3862e46820fcc069003e1a2c54085c7067a07e400f833d047e088403480171f621a2c2e3885305460b5454086a3057218941f786330dea15c45628746867b007c0348fb10d16171c19380bd07de09c216acfb10d16171c540833d047e0b54110885305a207462f58625036e0744245433d9f621a2c2e38327017a0fbc08143278d16171c11e82890647088431388528643076406f431b8a2a0d9a189cf7b05710c3e8f9801e860740dc8be82c485c32d8c168426587de0b42034c61b00d2) (ReplayFast.packedGroup 6 0x8dc2fa8e7f0392187c3cc85e083573cdc12485ec831f2fac1fd8c2a830307f410081c9105e20142ba409f813e00bc1ba85750bda200c12687cb23f22fb204fc1fd04d2080418085751a1a027c669416182c226042d5897a82c326444d183dd127905660458289028e1a040c583ab05960ad409a882b035d04b691187fb05fa0d94180846f1be9022e109812d047a022c10680eb01da22ac086818e81170f54096823d042608ac0ac815f0326051c045840302c1022e109822b025a3b04109822b02b2057c0c983d510f204b411e818102b20f54109822b02be064c0968843047a21e40458fb105960db416285c70c3505661ea8213025a08ac0ac815d0326051c115823d07ee06ac04583d70c350566109812d04563b040ac41818a8222ac0c0804b04563ec4165836d05b602cc53e4159825a08f410988790456012c1ea808b02b23ec4165836d01660d6c30d415983260564220873d0b4505860b08e4487af100c76d873d0bc50d6e54f8f92830f1bd41ad412d87aa04b4025810d1f62061c72943d58426005a096c3d51e12022c02587a707ce1bd437884e5025a15121eac21307aa08141158faa87ab3c241fa82cb035609f615a81348427084c13e808b05f10e7e1158f2a84fb3ec410983ed047a06140c5804b0116186c362854b07aa1afc1cf873d0456043413e86710bfe47a48a2852e84fb012c2a583d50456043413e8671021223fc1eb88b287db084c0c582898096394a109c213082608f414443e98c0613320d7c18307d6051c1fa86d5035e068445582c123610ef6209823c877302bc2c08470844716dc11142218be622ac0c9404b8442012c00b43a192ae28c45168a17141e1b341dc404b8742043c1d08085009601fc04583bd1f9d0f6e7d88108877b08ac0a180c30892224c09a43a180960e840a1822b03220e9621584ad11190e86441804a86cb0d945f2404b8096062c1d0823d028a0e9421d8289030608ac7d885ba8743104c02583a50876051c0c5813d028a060c11583f5080205542dd83a0874b012c1d2818b047a3f3414443a58826012c0c5813d028a051c1fa83a502ab100412183bd115a05521d2cfcd07430a24784824107990d965ff8301184908c68008230842708ac08a80ef0595012e025823d045608842e583db00922ea4066872e8097084c02583a1045608840c883a507b601248c08e3d019a0d942f943db84421ac21d2c22b04821ac402480a51751012e10983a1074a088421f822b03220dfc76a917f239a012c5d44213882608841ed843b04563c5475383f70b960eac16583f50e521b54109830287b708ac1108f151d4e0fdc2e5841307560fd439486d50c310d9611f827084fb021403f822b021a0b2c0948109116614bc05685e504fa0d7a0b0c08b010a08ac29388ad11661f4c0b081af1c6e188427c836487af02b413843d5845614ac41f88b28443022c41583c6835706bc0d541ed83e607b4264822087a71a0c24542f79d0a0bdc71b43d18e6625d21ddcf690a510ce619c91748443212411043978a8e0cdc2a2438d91220e343628bbd05a23ec42098217240a1e8a1c6c38d0dce1b848018260871b1d741c6818b070e153a1cac5b30a9d0e361a98413012d03f605080fc87130f841ea893a86eb30ac601830117d509be1c78a9f04dd0db63af88aa8647185476a85ff058908262118b6080630824018400788f2001a079c3ff07a501be079806e858718ac16142d784860e22169c43b0b9106e611286da836b17040dc416184561c6a018c1fb0061053632e8eac812f04ec21d82d1070e04ec8c4816105ae05340da809709ca0cfc75941b5859a0e1c169813b231205840a6856705ae0c8c168839508323ec410e8283067e0f4c16281b5140105861c3854505a20c8c1668fb1075a0db431382bb057e1854300876b07a605821b6c323075a0e1c16982d108360b34448836d0dee3a7444d4323827610ec00b905306460d2401f8ed31d921d8c16882cd070e0dd419f90ae8647005c09d82d1070e089c19143878b6604ea191c32323110e0e19f8f26862b191c18b8314855f35a41578c5e870335c41578d08862f116418b4377938a13bc467434d869a1be436141bf86a207040df8c2c86eb0a0c1af4371a3e22f821b7c3d712e10db61ff8283067e1cb41354367802a42ea0a4c149027e009a1abd0e9230d0bb6176879c86a3327c6d081bd18a1083e091820e869f33d48f78da6841f450410782e48687189c7618f26861324e44b683d912f104ae17482e702563ada149c30906860a4a161c2c30f650d3637986c286870acc1568c48861330e466a82b11a0506760ce8a2f06120c34681419d945e067467a42cf8ace0b3a19ec74905c90ce6201835705910c9e4ea87888543445c15042ed85da2eaa0efc1d5039a077a191c4eb0a890c5e07a84fa862b009c07a8584861f1514169852e85fb307c1808bfc8207074c08142f9874e186a176c1bf038230ba14dc6e10dce176a04fc09f0c3e0a6c402879a85c31b84373825e85a747042a742a1854228c428788d882c31794742816084ef0f2414340f984ee046207ac0f501f10a8e7da81c88543445c512429f808e42740f94289a39a08ac08a871503210a0e3848b8e84f71d8471b421d8e0e2dd2072c9c9122227a446889d912fa087407241f383e646e213bc1dd0c91)))) (q (q (ReplayFast.packedGroup 6 0x4c11783ff005e04fc0e788ad0902021a033c02f002614d41178e45075a21043ac8429029e22b403380d1000e0452040c02f0ba2269404085b706cd020616385d100873a2c04f400188d600bc74580010a7e14e411980810086453408782c70826027e1898974808700042358013008604fc7e68087845e0ef41fc4081805e15b417a882b0851010e000846b002608bc0178043029e0cbc11e8fcd07f1010e11783ff003a04e408f81210246050407882c708d608bc1ff841301920f14051903d08e500062358013005e001c30d83a300020dcc0a78163013d00060038413047a08bc1ff813f004a03440e580011769009609f8007082608f4009822f07f1008e3ae840f0033085c2234013804a00fc022822f07d2006400a8013005e010c34e86a90045010e01f8045004a104c021845b1cde47342b080810a6a0212040c45b0c29010e01f8045004a004c117819920790096022803f239a01341ff80250c36465436286bf241a068439e86e301e60c3a012c03f009a122a011c1c70759001e905800702761ca40898007206e00bc021810d112240047d887a70c6a45f444d872f0592021c04087bf02fa1a742ad82710ce214441c991990652394a003cfb1000e008c30a917f04cd008e003888f000e3ec40118791232a2a7c15540239f620094308802f0c66111c0d4840f058e0d4a003c02f008600940038fb1021e139401180af06a6189436982cb056a04d405888b7056a04d4130826f0d9102c638381aa815f189416386d30e5a082c130864902fa070a011c10f005e010c27286251f62001c0128257004602c405782c7081e1cb416f40af804a043c017804309ca095c011914d20e604341a980ae816300bc0218113021a0ff2057c2cb064618440d440278b8e45fa003cfb1015e04a41f7823d007e044c0868139015e096c094810f005e010c01282c723e6026430d8081004e12dc0cb831f08360dac2e88f11026212ec03691810686185413084910c020aac76186cb09ca1d9c24684b902120e5c0a8851701620ae41498705069a001c07486b902f608644a240e992ee24f44c688fd133608644c583d90369001e3b487b1000e25dc49e898d13160f6479240078eda1e3c3b48807051a092c0038c37055d001e1bc80070f9615e4406819f0b3502c64e289c7138226c41e889a70e461a5407440af805e0d4c089810d027204a401f8043021e096c16582b5026a06bc8c081b30102009c05781c91da21204162806f15ce02c40f041c9856a04d40e48627016214540f0c2ab09c9072616281e1049e3b52057c2cb056a04d401f8027005e010c08780af0b6613920d9d181056a04d401f825b0226043409c802f0c364534850868b03c60b141a083c1215d06be16582b5026a04a48c084b30dda1b940d5cc2304c104a60178113021a04a47d882b703561bb437283f1056a082c1308353026a06a20d5c2cb111a089a094c025005e010c089810d021e08f40948fb102720a52094c10f005e45341b385b50ecd00960868f7f09f6449478885ff0c7e06ac0438081025206bc8bf8025177e009a012c025071d06be08684fb010e044c040871f005e010c3c5837f0ce904a608681130102021c4a8871f0e221c5c0178353082615fc11e825b0d7a009c09c8129068e19bc5d083ac835704348ca84fa83531ca461186330e95068e022802f01aa053a0cdc3e50365064618c88312219063e12d801504b20cd40c7825904b60054857831d1f16081c10281fb0daa40dc19a9053005e0b1c8ec82bb043a1e8c33d83ae831f42bc81b82d1030b16cc19f418194ea0dc4159870a826f00bc09b4161847a05220acc62f054d041e70f8eb5020d05560aa8c310f2505566588c63037a376a056c33d0352069c36c80ad079504f609e8cfc828b02947a1413d9a9e282c608404b86aa012c084412d887e129207cc5570c16199435540cd8bf60b12064c7b3103e041a061c1d10ff6191409640ada19612ac2f581a881470c241c4836f126d022e7d882c90dda1b9425982c101f1021611e889b0f4501fe14982ed008e24fa035c2c10a99012e05683c12076178a017c04b021e00bc111804b030a021403f802f028608ac087810d1f62030c084888d04fa068a025c02f02860f543ba83a5032900be045810f005e45cc1bf8e61011600bc0ae822b0806028c08582cb0096051409e88ab00d609cc35b861480a30e6c1c88f130e0e199c38e841c809705740c8402f8116043c00b804b019a056402580cd09160144017823d1f6208ac0458183014622ac22e81450b76042c0a386031cde0eac35f86c70b6608f42a2828301910146045810b0456012c0668fb10916180c7378671005e08f47cf819107a601440aa8159874e1d720aac2cb23d213e4289864a819b0334017823d030608ac0458fb10146042c0a2813d0e7a1e440358318819b08ac0c8808b005e08f402887a6813f3ef45da4051819a034c2f9402f8116043c00b841301160a240a386810456060c051813d028a0fd40aa802f07d63dec1e6402f851205140a3813d00960fd40aa83b30456022c0c186810b7618cc37286f10976028c1cf87e120a2062c098836b079e02d40b680ff03360efc0ac846b1e2e1d7416581a11c461ab415a8637026a22ac5d080510caa058404f8181083e00bc0c781ab0ca22fb45ee8bdb17ce) (q (ReplayFast.packedGroup 6 0x2a416181590341035e209801680ef035c003807708761ca43ae40d780ee1c3406b40779f6201dc06bc0070e5e005a03bc0071e2e01dc069800701c6035c319843b01b600bc301854501de0c648c080e79f62097203bc00701c6035c07380ff0c6610ec06d8f0909ca39ec78b85450c0645d444d83190dee097403b9181058e0afc1b140e381ce03fc21d80db000e17a409a823d056a04042728e7b00ef10ec06d80071e2e151407184b300ee03e2080c23d01b6001c01780d505a6005a07fc43b01b6001c07f82430be21cec0808205239a136c43d830e820317a43c2861481ff18cc21d80db000e1a9428a831b06d203fc30883390a8903fe0038efa81cf208407385eb162a08fc00382651e2d03be8d2839481cf08fc4108fb11182046400380771da9036e0588fb10b661cba058c007002d02461ce8f6902990206017900109ba12ec0a6806680f71cc41ce8b1c80a70b4416685d105a901362fb802d061a0a1412a4037809a03fc0738d89006e042c6c64037810233b406d8c05005a03bc6a28281009a03fc0298d93006e039c6c48d9708fe01ea026c04d016202446c640e7810233b40778d451b26036c602847b0bf244f2026c0db180a00dc6c980ef1a8a02046768045009a313c6c484cb020219a2058c0ef1a8a036c6028053010233b4140802d006e364c23a80b11b12365c073807b821201ea073c037016236246cb80db180a364c23a808119da00b40778d4501ce35ec37f81098e8a1cdc4a985391b29039e06d8c051b2604046278b3701b3138439740b181b630146c9847501de35140408ced006e02c432f912902021f146278737211242dc27384b51b1d02460778d4501b63014029808119da0a0401b8d93166e02446c485f908f602c489c8c47150a0404177816d189e0364178838d105502460778d45010233b406d8c050502364c6cb847f090604cc048899681b700dc003803f01b636242448009232a455206dc037007e001c6c980ef1a8a02046768b370162036c89487c50e6e043413f81071af6365c6c6818b01ce42dc8448e5b12a60d4c764805900b6363c27385511b2a10641dc8108821b00dc00380b1010233b406d91290f8a1e0c01f80ef1a8a041c6c687ed2089041e00384871e31036e6c984791b2d02c66c984c9097a132c6cc8d8f01b6313a01bc037020e30140588d890217120c4154107a41600da058c0ef1a8a02046768c9d1b2611ec0f781731b2d00de6c680371b1202c46c68c9d010233b41e38c05020e35ec1a281710616065447a41079b2611d40778d4500ae327459b8d970c0e1d1439b90b72112363c273862909a612c40fa91d6816303bc6a2808119da0a041e38c04806f02046768c9d006e364c0778d450bf211b421b87cf0f02041c6bd810b050202c4602410b806e17e421b87c50f0641143bc82b5111a0f22083c27f21d903be30280ef058208fc59b81070033006430a41078046301476880070c0a1854168882110fd03c609b835681b3076409b80d881df181413c8615104221fc1654081810203b68298016810309641968d851cce313c04082b104b6357c074c01501d1020612c832d1b0a0ccc64e8e67189e06ec59b8081230a1cba074c18f1ef50336212876281932a1c1e340b18162001c6ff40c5800e0252058c00709120e32057c065140102b60f381a502c1028e2d486d30e5a0fc437b40678572019a04fc04b0685024e1ff802f00260b72043c207034e0332033c1e902aa0202020c00700823c62021c04300cd0206292894280ef1afc00b406d9f620462033c455095e2eb427d404388aa1c2438b8be2804701b400b40018102004c11783ff005e00043b3802305b900060128001005e004c0a7812107fe08bc16e80f1024a0d9c71d908e800300044088013045e0ffc017802506e6053c16e83672172024c090812501de03c403384631d1620cc043818100860a1c06287e7048e0f8403b84311451021e0178013004a053c09283ff045e0b7407790b900ce02044088e8b0e5626b4272854303a102061ff872e80cf058c38983ac80870a4c08383671ef5008e21d8013047a22b409280f101d6081c2c486e10a89000602180230002004c1638413047a3a2c119899712fe25dc4ba8067040e03ac07680f1115a042c16b81251c3a20cc1e28389052626348eb8291087616246228cd11aba1b84180838080cf010c00980010046104c745823312fe265c11e82c7045e0ffc017813905ba019c3b380d10196040c0d18031028a0c5c4cc838b0e2215fc5e18f730b4a07b2033c0130086000401184131d1608cc4bf8997005e08bc1ff813905ba08f4163876701a2032c08181a30062043c24591d70422150c0f981650159010e009832f0282008c19b83a3000e106c30d823d0eba021c27082308047008c0a5833b00460cbc0038013047a05040218087040a22b411783ff23b216ea021c02300860c7c49e80671f162632033c3d912e9010e0118333066e0e8c19782ef000204c41b580ff008614fc29a855d000e0bbc0338be11a12330c3d280531545019e3bc8dc90bee04f2021c02f134a341429f87791b8d008e209823d002608bc1ff802f00ce008c1ce808103b6042c16e402387fe008c0ed8136804714fc117802f075a0b1c11e80670ba2004c1ff809f05ba0d9c078810d00860bd43088022813f) (ReplayFast.packedGroup 6 0x169c0028873001a00e43f88739013a1114004887510d6041411f887100ba010426a8fd0808300a4004853d0092145c0d68525032100e6002817e801b00144ad817f10e900162e085bd0b7e169c23780390a361464002800c807317042df87f10f2e1ce43e5844b089a174c873400d801a175c804844c806b1b9c319813906310026014803510ea150401480090de22192004c86f001210bc01c803510ea217c01485bd0382165440687cb06f23a2443040358052010c42b853310be002401a842f0b7a00e443781bd0b2a20343e5843306f2218402085a6808700a4377800912b61fcc405842f10be16f401c8b1f10dd0026004846b088200a2004c17f10be00a42de887310ea0024027886f037a010c4ab816712a9010e42f886f037a00a42e085bd025a010c0b389608087217c43781bd005216f42df804302ce2592096c1bd0b8216f42df896310da25a44b384550259002600485a6832317042de85bf148a48e452640098012013c437418f831e21c2027c53d0051002643a885f0b1e013c1148859032221c42de8fd10912002424f8a2c832321d4014818f8fd6060629b885682ff00a42a18872823b196c08e9016820b16fc0b984770dfa17042df8a36808311f42378871008220da04ec5c10b7e114a027c09d0b8216f426387b7020900a64278029009e060443985f508d6217c3ee8859031e135c0bf886e831f17d423587dd1cd221620c0c04f0876169c014885f009e213c9168859013a0604356813a830311ac2e085bd0b7e15bc3ff88010fa220a424e85d50bbe19ca051c5c10b7e1f7c3e887390f8a439c226404f809e060401480a3109d04162de84c7163d028e42f885910e617d4051404f830200a442785bd031e217c42c810510de1374298804f10ae218420886f510c9063e42f818f09ba2164082886e831f397c43a41058b7a131c0828988830300a4427885f030248b443941818c4a05fc43784d70c6905fe2de906d099e1f22082c7e30f2e20343e3859510ae06f429c88748147131456689888073217c43784cf10e500a604980a3007221640148872807301dc7e640298052218c57787e3101a1e5c3f28781109e1f1c42b810510de1bd429a886510ea00e440780ea820b16f42618592814700a405a85bd0146018c06f8eb90976218c437885915de165c2c9406380c61c042de81f103ee1bec2d7916914aa041447240a39fc2136c06f80a305a103ae7338860805302d403480eb02fe029431382bd0052136c31a417f80c61c042e081f103ee1bec4708105149103ae7be8069016a018c38085c10b7a07c40fb86fb01d6136c27c817f11be041452340eb8b5e03aa0bfd21d0dbe01a4329859f1d71027e7d8809e82fb3ec417040cd9f6203320bdcfb102fd05c67d881de81b33ec406c416f9f6205ba057cfb1015d058e7d8884a80d73ec403541619f6209820afcfb10535040e7d8810280ab3ec402a415b9f62178a0accfb10e91055e7d8877a82ab3ec42ad41519f62214a0a7cfb1096505367d884d0828b3ec422340659f6201920a0cfb1041100467d88010827f3ec4188413d9f620c1a09ccfb105f504de7d882c882673ec415541319f620712095cfb1048904a67d88216824b3ec4105411f9f62080a08acfb1034103ce7d8817c81d30b0430440a9800e3b4a025d11101d1009602580a9009618ac15f90cb004902a67d886c7063e068436a815680970c7c05480f31f62012c25b82bc815310640c483b0804b3ec418f82cb0152009416640f394220e12077c457064d03ae03480de81233ec404840d5877609ea069c0f509ed026e03382588123394408780cc811b15ac1294081800e023203fc41903320062033c06720a63a8414e4067865a0e8c1cc809b1db24604138401987fe1cbc25d80d3082608f4163822f07fe001c2078019022a3c8c14d860101d60aac0798257023e104c11e83ff058e103c00c860301a6001c8e686010ac63a841178115055638742f2829b00d200bc0008067010201fc0488611025609da069c02f07fe1cbc06c829b09c6035406980ef023f0e8c08f409389b639a2012c22f004a024a090c37b04c60a2a028c22d00a100c610380308213001c3814041890e0102037c64100dd03c67d880f08207011408140e9847e0992070c2ef053d035e7d8815a813f097c10581a880d33cec0038068813703a412d40699f92026c00b809f2302035c313903709760a3c1208121184230cc0848447153e0684394873d105627bc3bd86d5032240ac15285fb1d66063c7ce8069239a48a2034c02f061e04943be80e100d20f7c23983a0824b252c4c7846708e62652090c09b023d035e06b82cb206e189c06b809f1f9200bc12082bf002e12cc3b78a9f075d027e7e4802f013e035c09082bf002e0ea41d8869f0965048604f80d70595027e09082c7013e005c01783a88243189c3fa903701360b2c11791d90705027e7e48627057a0484285822f058e027a090d0370482166435282cb1f9200bc3138241057e0aec18d836907621ca42b886d5215e0084135411f80ee186a08cd21d1c35044e0df835118b606ec655409b8c4e09047e486e10dce082c04d410d9f621cba084c61104d9040601e810f0fa9032600380c8806f0bcc01b40ff98ae06f465340f99d1a005a071c16506c1036e3ad815f0ac2119438b85128153))) (q (q (ReplayFast.packedGroup 6 0x11404a402b803a393400781071fa2001c0c5818d0a9627b464c8047025e0df420280d503d6104c16780b4803b3934007810711223f444f6802b043606741dd812f00720074073803d1d0a433a01ec2d71c92141429a81b0803b020c02e805b003a393439e861b170a0ba401589ec801f003c01f8fd11ca6036a007c03d007e0dac3d38fd1000e011402982d1044e003c027406f8542121c03c406580d63562030c0991eed011601b838c8043005c04180891672224476880450b8e0082022c611002e2ce47688891008a01bc1c740458c22005c59c8ed101060224448838f008a2f12010c35f058a0084022c1ff044100e601f808102e20dca01bc00900ed00c629289c4805700ac01b9148805b00bc0c4818301ad009601282d1004a07640ed814b047a072c0a180451f3a018406581410f520ea2012c1d9047a00b40508103008a074c0ed8f31115a03d40e5814301a2052c423802500620a1c27f848a8063076411e802d0142040c02281d303b63cc44568ae30296399c004803101ba07441dd82f70a8900c601281d9047a00b40508103008a074c0ed8f31115a03d4571814b1cce00240e5814301a2211c018856500720364061848b132e249c4e788d9145201945014031875a46bc7b4848b08760bfa012c1d9047a076c01680a10206052c7338009006207cc01280d501b2151201cc56500e100c60ec823d008a074c0ed8f31005a22b457180f500620284081814b1cce072c0a180d1108e00e406c8bb10916279a01cccc912fd00b600481d30396050c068814b108e076411e81db008a0f6c01c83ad02d21ea41ac835d02ca0d540dc80cf1cce02740f98897005a14e414e409d9cce029c0bb81d105fe3fcc27b810b03d900e606c803880e30094107403983b23a2c2b281d303960f6c004814301a2076c798814b108e08f4022854503d600e406580cf014e05ac2ac80af09162ed406982a1232a07cc05288d1122227644f2897f13920196038809c807307643988e8b0aca074c0e583db0012050c06881db1e62052c423823d008a052408183b700ca122c5da86bf01ca054c088819b0071039600c91950a8a07ac27d835f1f4e07cc072402d999234b46138e111c1600b4278406d80da0b12052c0150149033604d80ec8133043c066406780ce0262075c2d90629036e003805f05a101b615f82a90da201b2039c073118625f2056c5251251029601080a506bd0216168872d07e2002410e828314e2079406d82c48077001c1684037806e00aa019c085007600cc634408b8c2222441c681a8810b07e4687407f8e52308c0364019805e031403f91950032024c3cf405f9d8207fc276872d11220154045800d059a0c0c31985b300be18445de826f0109022e02a8ec103fe224416686470f1239a43128f7f02a2284407740559d8207fc02a9195105613ea02acec103fe13b411380551122003439682cd002e03e41818763019218cc2d982570da61bdc092838f02c101560038019002d0036396823f015a0b1c00c822f01d6089c372808b02ea077400680550b323c3c8b040ad80d618140798633015903ce16682c1047e051430a40eb8032142a073c17b1155036e09b82bd02de42bc15f83c307b5014e1c386eb0dc6049437a823d0dde171c3a682150c4e005c763800705a20b3410f8ec08047008c6068053019236a2029cdbb004630349058db108da414c67c85f90076001c168805300d60b342e88d4d1efe0ddc0eb824709761f6421a87c50e6e42dc6da84db07de1b7203ac1cd03aa0f6a039c07500e50346087813c816b058c0ad40358dc21b9c0958034806f0c3401b40ad821a005a051c0c9002d027631e8ee70241023e00b808f00d632447e8920b194240dc7348ca31926329426c8ca6811f01ac6489053190a12ec00380c92416328416682d1194617e401d82b5194e3dfc23684350f8a1cdc3c190b7208a329408084d70466089c1bb81b7048e044c1f787d880d7001c7688f111daa2084160883b0429018e32c803b155101861128f31047a034405681e880bf002404b404f8a4a257a024c22d02ba43e2021c02f07620ea434f814e808317f48f240398a8a039c187403180c203f200fc01f059900a600b80070599003e07f8dbc801b0774739400180021072002c271000a0b2a004c6890011002e1d4827504e1002637086e702c1000e0018844800b01ac1d740038b4e002c0018871000a003c23e81730019000e0018009007a041a001c003106d003e001883710e60014014800f08d612140c7400f9f9a0022002c87502fe00a40028875008211f40058fbf0f8a1fbc3e88029007205e40b68009008a000c2e085bd0b7e224442b883710d2146c28c811d0c060cdc00781170bbe19543b880310fee127418c832b24422162020c871008600e40b68003106e121c0204043800e21c2020c87100063dc402f8836807300240228003007211ac23e883710e2180c02f850d000e023c06d8891115500e6005800d8b7e41947df400b81d60022002c53b10e9000e00284bb001a00242e085bd0b7e136c43985a710b211bc00185d50ba61254644844a800717042de85bf0006028c226800b092d00160068445001202d401480050cc2010424580071cd200e2020c6f1008208f4460404182fa1b84079403980c6037a002c00510ad00360148181000b) (ReplayFast.packedGroup 5 0x354c13f82a304a1002e00483cf000a369c0668d0f060a000c00f8283051e002c01e87a2803f37c40028da7019a343c2d9800f18360a8c02640038d5a000c1c38dee8007033468782ad001237c42fb80051b4e1ab476a8d5304fe09443bf87550eee1e545b680310006379c0498e6918d200cc25d80c680070a6411c83b50c76000a00cc0cd1a1e0a1413f8c1b1da2354a001c6af0d66000a009c349068a0f8c7e9400b8aaa001400f8001800a1444166800104761cc4002841d03fe002411e8017017e189c05940018012002c000807b1fa5000600480010036152a005c00500121844398841d03f61444000801b047a179c1e5854b046a45d2000c0010746144402f40018002001402f40018a22006c398823d000e006411780130c22122c005800107f2133429a8840803700140514015803600540404025800a00a200fc0c5002d007600280168017009401680f0800b1494094800b000a224404d815f005e00d4015811502a21b3c36a882b004e00740308fcd05a203845da83a313cd007609480051122002c017802b02a220ac08a86d50da6208435f8133021a0074166801f09ca095c08c80ab0589007601781150daa1b3c094800511220544356803502be026c1b580c905a2038417c839d074601cc1738bd117d230a4600801d10cd00ae086802b0c3500d637686e5022a0582017c15f021a00148ca804509ba0b4420982828017002c022843b021900ae21d8044801700147d38efd000a002c269802a80170a84002c035000a01a401b8019007609c4165802f001618340ab4035806e185a002c0370c3600ec00280350f4600ec0348037003200f64108270806b1b840a64005807600dc00c802f00d200f437686e5000a3fdc01a403d8dea00dc00c803b00860cbc198403b806e4652002c2cb056a04d403f8004806b09c40aa8004805701144488fa7059a0b4427c80fb1efe191c20d841309ae189425180350096087419f806c804f193c34482d108320b3430b810d025218142dc80c105060214043802503cd00766058413013630541598be8801f149400780070076037c0488226801f003c7e880070f4e01141688e69030e017a007c00700de04ec344801d004e051c0158027003a003c7e88007010202a402d8059007a414c192832100ea038c027809508d60bbc056899911ba28141bd8c5701720d3a01ec0db0057009c00e8007065e019c0c580970211009e00e8fd1004e019c022861a804f001c1688007001e00ac00e81071fa203341a48345082e10540ac802700923da4171857d027d009e1a483e3068a009c098402b840e07fc28e813e803b00747e880070056)) (q (ReplayFast.packedGroup 4 0x460028193032a08b4824400d8046002c006800f000a005c00a8011005217ac331866d003216cc21e8544805300340028017003a0bac1f38012802300340028017003a003c074802905d616cc008833e80531cb408f400d801e0014730815d045a064c0448123004a03ac2b3800d00a1008e00280230dda003c37280288047002c0028054801f0014007801680270014015800a8007002400280130192000c017800f0976008c34b827f005a01ac6ad402d805e0324001800f0976008c34b801304fe00b403240238192000c0099053005e34c40168d2c8027414c00784bb0192000c67a8025056a0de43e287830e6e002c0478dbf004601ac9058d4b1b5e015c02085fd08de0d2c228811b1b72004c0f58d77011a018a017c2ef1c9a086a016c00f097617d435a905323ea02ec21c4007800e022a015c00700bd00a6448809e804f001c3ec401d800e3b2200cc8910e9d002e1688007800a02c2001c009000635cc03486270c6a16cc08c833f05a1000e0018dc5003e18540018dc5003e00146d3800b0032002414780cd1a1e007403580072416354c30b82cd1bc2171c15a82c501ee008402b8297016e31a200fc6010bfe053a005c0090006371400286ed163a000c03e8dc48007033468780091be217dc0028da7060a0ab4001800b1daa) (ReplayFast.packedGroup 2 0x4c00083ef001500060028017000e008c2928005090e00940058f7f004e000c0048001017a008401c40098016001430a801f0055001e006800904b2008c00282f1003e006c00780070c290036006801105ca46d40078185001500460918127000a008c008801d002d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26425 : (runProg 6 (evenMask 217) (s26425,get4 s26425 0) p26425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h48 h84 h86 h88 h104 h106 h108 h116 h118 h126
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u116 (R u113 Z2568 113) 116) 118)
  have u52 := (R u116 Z2647 116)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u116 (R u88 Z2898 88) 116) 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3726,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z745 79),Z5606,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6811 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7797 u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z174,(R Z4258 u86 86),Z174,Z174⟩,⟨Z973,(R Z6011 u108 108),Z973,Z973⟩,⟨(R Z1842 u52 52),(R Z7027 u108 108),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u106 Z2994 106)⟩,⟨⟨Z366,(R Z4938 u86 86),Z366,Z366⟩,⟨Z1297,(R Z6268 u104 104),Z1297,Z1297⟩,⟨Z2033,Z7240,Z2033,Z2033⟩,(R u63 Z3244 63)⟩,⟨⟨Z593,(R (R Z5232 u84 84) u120 120),Z593,Z593⟩,⟨Z1405,(R Z6575 u104 104),Z1405,Z1405⟩,⟨Z2339,(R Z7583 u108 108),Z2339,Z2339⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z766 15),(R (R Z5747 u48 48) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6849 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u118 (R u113 Z2727 113) 118)⟩,⟨⟨(R u65 Z221 65),(R Z4407 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1065,(R Z6076 u104 104),Z1065,Z1065⟩,⟨Z1900,Z7108,Z1900,Z1900⟩,(R u127 Z3056 127)⟩,⟨⟨(R u65 Z437 65),Z5003,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1318,Z6348,Z1318,Z1318⟩,⟨Z2109,Z7264,Z2109,Z2109⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z5303 u48 48) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1432,(R Z6631 u104 104),Z1432,Z1432⟩,⟨(R u106 Z2379 106),Z7639,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5812 u48 48),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z1756 106),Z6917,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u127 Z2847 127)⟩,⟨⟨Z269,(R Z4714 u48 48),Z269,Z269⟩,⟨(R u88 Z1162 88),(R Z6143 u104 104),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1928,Z7176,Z1928,Z1928⟩,(R u116 Z3108 116)⟩,⟨⟨(R u106 Z495 106),(R Z5078 u86 86),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1336,Z6460,Z1336,Z1336⟩,⟨(R u106 Z2181 106),Z7321,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3325⟩,⟨⟨Z691,(R (R Z5393 u48 48) u86 86),Z691,Z691⟩,⟨Z1490,(R Z6688 u108 108),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7673 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4126 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z917,Z5960,Z917,Z917⟩,⟨Z1812,(R Z6985 u104 104),Z1812,Z1812⟩,(R u113 Z2946 113)⟩,⟨⟨(R Z298 u86 86),(R Z4879 u48 48),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1264,Z6204,Z1264,Z1264⟩,⟨(R u118 Z1969 118),Z7218,(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R u126 (R u118 Z3208 118) 126)⟩,⟨⟨(R u79 Z550 79),Z5167,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1388,Z6520,Z1388,Z1388⟩,⟨(R Z2238 u108 108),Z7423,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3413⟩,⟨⟨Z718,(R Z5528 u48 48),Z718,Z718⟩,⟨Z1517,Z6753,Z1517,Z1517⟩,⟨(R u49 Z2524 49),(R Z7734 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3742,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z749 79),(R (R Z5647 u48 48) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1627 u24 24),Z6819,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2633 113),(R Z7808 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z182,(R (R Z4298 u48 48) u86 86),Z182,Z182⟩,⟨(R (R Z992 u24 24) u52 52),Z6028,(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R u116 Z1860 116),Z7043,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u126 (R u106 Z3003 106) 126)⟩,⟨⟨(R Z379 u24 24),Z4953,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1301,Z6291,Z1301,Z1301⟩,⟨Z2040,Z7247,Z2040,Z2040⟩,(R u127 Z3250 127)⟩,⟨⟨Z603,(R Z5245 u84 84),Z603,Z603⟩,⟨Z1409,(R Z6583 u108 108),Z1409,Z1409⟩,⟨Z2344,Z7596,Z2344,Z2344⟩,Z3506⟩⟩,⟨⟨⟨Z35,Z3843,Z35,Z35⟩,⟨(R u79 Z788 79),(R Z5764 u48 48),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6868 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2738 113)⟩,⟨⟨(R u65 Z232 65),(R Z4498 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1074 u86 86),Z6088,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1907,(R Z7113 u108 108),Z1907,Z1907⟩,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z447 65),(R Z5025 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1323,Z6416,Z1323,Z1323⟩,⟨(R u106 Z2115 106),Z7271,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u79 Z648 79),(R Z5327 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1441 u84 84),(R Z6639 u104 104),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u126 Z2384 126),(R Z7647 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z876,(R (R Z5832 u48 48) u120 120),Z876,Z876⟩,⟨Z1785,(R Z6939 u104 104),Z1785,Z1785⟩,(R Z2855 u120 120)⟩,⟨⟨Z273,(R Z4770 u84 84),Z273,Z273⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z6152 u108 108),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1935,(R Z7181 u104 104),Z1935,Z1935⟩,(R Z3120 u108 108)⟩,⟨⟨(R u106 Z503 106),(R Z5123 u48 48),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1340,Z6472,Z1340,Z1340⟩,⟨(R (R u106 Z2185 106) u108 108),Z7333,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3355⟩,⟨⟨Z697,Z5421,Z697,Z697⟩,⟨Z1496,Z6714,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7696,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z926,Z5984,Z926,Z926⟩,⟨Z1817,(R Z6994 u104 104),Z1817,Z1817⟩,(R u113 Z2955 113)⟩,⟨⟨(R u15 Z320 15),(R (R Z4898 u48 48) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1285,Z6212,Z1285,Z1285⟩,⟨Z1978,(R Z7222 u108 108),Z1978,Z1978⟩,(R u126 Z3215 126)⟩,⟨⟨(R u79 Z557 79),(R Z5183 u48 48),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1393,Z6536,Z1393,Z1393⟩,⟨Z2251,Z7434,Z2251,Z2251⟩,Z3432⟩,⟨⟨Z722,(R Z5548 u120 120),Z722,Z722⟩,⟨(R u126 Z1533 126),(R Z6757 u104 104),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u113 Z2533 113),(R Z7743 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z753 79),(R Z5676 u48 48),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1631 u24 24),Z6829,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 Z2681 116),(R (R Z7826 u104 104) u108 108),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R Z190 u84 84),Z4314,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1025,Z6044,Z1025,Z1025⟩,⟨Z1880,Z7056,Z1880,Z1880⟩,Z3018⟩,⟨⟨(R u88 Z393 88),Z4969,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1305,Z6316,Z1305,Z1305⟩,⟨Z2049,(R Z7252 u108 108),Z2049,Z2049⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z613 u108 108),(R (R Z5264 u48 48) u84 84),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1413,Z6600,Z1413,Z1413⟩,⟨Z2357,(R (R Z7613 u104 104) u108 108),Z2357,Z2357⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3849,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z793 79),(R (R Z5783 u48 48) u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1733 u42 42),(R Z6896 u108 108),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u113 Z2745 113)⟩,⟨⟨(R u65 Z239 65),(R Z4608 u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1084,Z6108,Z1084,Z1084⟩,⟨Z1918,(R Z7123 u108 108),Z1918,Z1918⟩,Z3083⟩,⟨⟨Z459,(R Z5047 u48 48),Z459,Z459⟩,⟨Z1327,Z6428,Z1327,Z1327⟩,⟨(R u106 Z2167 106),(R Z7277 u104 104),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z659 79),(R (R Z5348 u48 48) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1446 u84 84),(R Z6655 u108 108),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u126 Z2388 126),(R Z7655 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3589⟩⟩,⟨⟨⟨Z88,(R Z4033 u48 48),Z88,Z88⟩,⟨Z886,(R (R Z5857 u48 48) u120 120),Z886,Z886⟩,⟨Z1789,Z6971,Z1789,Z1789⟩,(R (R Z2884 u24 24) u52 52)⟩,⟨⟨Z284,Z4816,Z284,Z284⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),Z6172,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120)⟩,⟨Z1955,Z7191,Z1955,Z1955⟩,(R u127 (R u126 Z3152 126) 127)⟩,⟨⟨Z512,(R Z5144 u48 48),Z512,Z512⟩,⟨Z1366,Z6492,Z1366,Z1366⟩,⟨Z2189,(R Z7348 u108 108),Z2189,Z2189⟩,Z3375⟩,⟨⟨Z705,(R Z5477 u48 48),Z705,Z705⟩,⟨Z1502,(R Z6724 u104 104),Z1502,Z1502⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7707 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3642⟩⟩,⟨⟨⟨Z158,Z4182,Z158,Z158⟩,⟨Z943,Z5995,Z943,Z943⟩,⟨Z1822,Z7003,Z1822,Z1822⟩,Z2965⟩,⟨⟨(R u79 Z335 79),Z4919,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1289,Z6232,Z1289,Z1289⟩,⟨Z2016,Z7228,Z2016,Z2016⟩,(R u126 (R u118 Z3221 118) 126)⟩,⟨⟨Z579,(R (R Z5196 u84 84) u86 86),Z579,Z579⟩,⟨Z1397,(R Z6544 u104 104),Z1397,Z1397⟩,⟨(R (R Z2264 u42 42) u48 48),Z7443,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3452⟩,⟨⟨(R u15 Z730 15),(R Z5562 u48 48),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u126 Z1542 126),(R Z6774 u108 108),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2538 113),(R Z7753 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z759 15),(R Z5721 u48 48),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u88 Z1649 88),Z6839,(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u116 (R (R Z2697 u84 84) u114 114) 116)⟩,⟨⟨Z194,Z4362,Z194,Z194⟩,⟨Z1048,Z6064,Z1048,Z1048⟩,⟨Z1894,(R Z7100 u104 104),Z1894,Z1894⟩,(R u127 Z3045 127)⟩,⟨⟨(R u1 Z414 1),Z4982,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1309,Z6328,Z1309,Z1309⟩,⟨(R Z2104 u42 42),(R Z7258 u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z617 u108 108),(R (R Z5281 u48 48) u84 84),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1424,(R Z6612 u108 108),Z1424,Z1424⟩,⟨(R (R Z2373 u42 42) u62 62),Z7629,(R (R Z2373 u42 42) u62 62),(R (R Z2373 u42 42) u62 62)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5803 u48 48),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1737 u42 42),(R Z6910 u104 104),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u63 Z2814 63)⟩,⟨⟨Z261,(R Z4680 u48 48),Z261,Z261⟩,⟨(R Z1154 u24 24),Z6128,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1923,(R Z7163 u108 108),Z1923,Z1923⟩,(R Z3096 u52 52)⟩,⟨⟨(R Z483 u42 42),(R Z5059 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1331,Z6447,Z1331,Z1331⟩,⟨(R u106 Z2171 106),(R Z7286 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3320⟩,⟨⟨Z684,(R (R Z5369 u48 48) u86 86),Z684,Z684⟩,⟨Z1471,Z6671,Z1471,Z1471⟩,⟨(R u126 Z2394 126),(R Z7667 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4058 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u114 114),(R Z5866 u120 120),(R (R (R Z912 u84 84) u86 86) u114 114),(R (R (R Z912 u84 84) u86 86) u114 114)⟩,⟨Z1798,(R Z6977 u108 108),Z1798,Z1798⟩,(R u49 Z2921 49)⟩,⟨⟨(R Z294 u86 86),(R Z4864 u48 48),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1248,Z6188,Z1248,Z1248⟩,⟨Z1959,Z7198,Z1959,Z1959⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z539 79),Z5157,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1375,(R Z6507 u104 104),Z1375,Z1375⟩,⟨Z2230,(R (R Z7378 u104 104) u108 108),Z2230,Z2230⟩,Z3392⟩,⟨⟨Z714,Z5511,Z714,Z714⟩,⟨Z1508,Z6748,Z1508,Z1508⟩,⟨(R u49 Z2513 49),(R Z7717 u104 104),(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3651⟩⟩,⟨⟨⟨Z163,(R Z4202 u84 84),Z163,Z163⟩,⟨(R Z965 u84 84),(R Z6003 u104 104),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1829,(R Z7016 u104 104),Z1829,Z1829⟩,(R Z2989 u42 42)⟩,⟨⟨(R u79 Z344 79),(R Z4926 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1293,Z6252,Z1293,Z1293⟩,⟨(R Z2027 u104 104),(R Z7233 u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3234 63)⟩,⟨⟨Z585,(R Z5223 u84 84),Z585,Z585⟩,⟨Z1401,Z6556,Z1401,Z1401⟩,⟨Z2321,(R Z7573 u108 108),Z2321,Z2321⟩,Z3489⟩,⟨⟨(R u15 Z741 15),(R (R Z5581 u48 48) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6788 u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),(R Z7778 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z746 79),(R Z5613 u48 48),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6813 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7799 u104 104),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨Z176,(R Z4262 u86 86),Z176,Z176⟩,⟨Z978,(R Z6012 u108 108),Z978,Z978⟩,⟨(R u116 Z1847 116),Z7040,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2995⟩,⟨⟨(R Z376 u24 24),(R Z4939 u86 86),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1298,Z6272,Z1298,Z1298⟩,⟨Z2034,(R Z7241 u104 104),Z2034,Z2034⟩,(R u63 Z3247 63)⟩,⟨⟨Z594,(R Z5236 u84 84),Z594,Z594⟩,⟨Z1406,(R Z6576 u104 104),Z1406,Z1406⟩,⟨Z2340,Z7584,Z2340,Z2340⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z785 79),Z5753,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6851 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u118 (R u113 Z2731 113) 118)⟩,⟨⟨(R u65 Z225 65),Z4422,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1070 u86 86),Z6079,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1901,Z7109,Z1901,Z1901⟩,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z440 65),(R Z5008 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1319,Z6404,Z1319,Z1319⟩,⟨(R u106 Z2110 106),(R Z7265 u104 104),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5307 u48 48) u84 84) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1433,(R Z6632 u104 104),Z1433,Z1433⟩,⟨(R u126 (R u106 Z2380 106) 126),Z7642,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5824 u48 48),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1761 u114 114),Z6921,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u127 Z2849 127)⟩,⟨⟨Z270,Z4737,Z270,Z270⟩,⟨Z1171,(R Z6144 u104 104),Z1171,Z1171⟩,⟨Z1929,Z7177,Z1929,Z1929⟩,Z3110⟩,⟨⟨(R u106 Z498 106),(R (R Z5084 u48 48) u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1337,Z6464,Z1337,Z1337⟩,⟨(R u106 Z2182 106),Z7322,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3328⟩,⟨⟨Z692,(R (R Z5404 u48 48) u86 86),Z692,Z692⟩,⟨Z1493,Z6699,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7681 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4130,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z922,Z5964,Z922,Z922⟩,⟨Z1813,(R Z6987 u108 108),Z1813,Z1813⟩,(R u113 Z2947 113)⟩,⟨⟨(R Z299 u86 86),(R Z4890 u48 48),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1265,(R Z6207 u104 104),Z1265,Z1265⟩,⟨(R u118 Z1970 118),Z7219,(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R u126 (R u118 Z3211 118) 126)⟩,⟨⟨(R u79 Z551 79),(R Z5168 u48 48),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1389,Z6531,Z1389,Z1389⟩,⟨(R Z2240 u108 108),Z7424,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3417⟩,⟨⟨Z719,(R Z5538 u48 48),Z719,Z719⟩,⟨Z1527,Z6754,Z1527,Z1527⟩,⟨(R u113 Z2530 113),(R Z7736 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3745,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z750 79),Z5653,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1628 u24 24),(R Z6822 u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),(R (R Z7818 u104 104) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z185,(R (R Z4300 u48 48) u86 86),Z185,Z185⟩,⟨(R (R Z995 u24 24) u52 52),Z6032,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7046 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u126 Z3004 126)⟩,⟨⟨(R u88 Z382 88),(R Z4962 u48 48),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1302,Z6292,Z1302,Z1302⟩,⟨Z2042,Z7248,Z2042,Z2042⟩,(R u127 Z3251 127)⟩,⟨⟨Z605,(R Z5253 u84 84),Z605,Z605⟩,⟨Z1410,(R Z6584 u108 108),Z1410,Z1410⟩,⟨Z2345,Z7599,Z2345,Z2345⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3845,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z789 79),(R Z5775 u48 48),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6877 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2739 113)⟩,⟨⟨(R u65 Z233 65),(R Z4538 u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1075,Z6099,Z1075,Z1075⟩,⟨Z1911,Z7114,Z1911,Z1911⟩,Z3068⟩,⟨⟨(R u65 Z449 65),(R Z5032 u48 48),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1324,Z6420,Z1324,Z1324⟩,⟨(R u106 Z2116 106),(R Z7272 u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u79 Z656 79),(R Z5329 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1442 u84 84),(R Z6640 u104 104),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u106 Z2385 106),Z7648,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z877,(R Z5833 u48 48),Z877,Z877⟩,⟨Z1786,(R Z6941 u108 108),Z1786,Z1786⟩,(R (R (R Z2881 u24 24) u52 52) u54 54)⟩,⟨⟨Z275,(R (R Z4780 u48 48) u84 84),Z275,Z275⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),Z6156,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120)⟩,⟨Z1937,Z7182,Z1937,Z1937⟩,Z3124⟩,⟨⟨(R u106 Z504 106),Z5128,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1341,(R Z6474 u108 108),Z1341,Z1341⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z7336 u104 104),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,Z3357⟩,⟨⟨Z702,(R Z5427 u48 48),Z702,Z702⟩,⟨Z1497,Z6716,Z1497,Z1497⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7698 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3637⟩⟩,⟨⟨⟨Z139,Z4146,Z139,Z139⟩,⟨Z938,Z5988,Z938,Z938⟩,⟨Z1818,(R Z6996 u108 108),Z1818,Z1818⟩,(R u113 Z2956 113)⟩,⟨⟨(R u79 Z328 79),(R Z4899 u48 48),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1286,(R Z6216 u108 108),Z1286,Z1286⟩,⟨Z1983,Z7223,Z1983,Z1983⟩,(R u126 (R u118 Z3217 118) 126)⟩,⟨⟨Z562,(R (R Z5187 u48 48) u120 120),Z562,Z562⟩,⟨Z1394,Z6540,Z1394,Z1394⟩,⟨Z2252,(R Z7437 u104 104),Z2252,Z2252⟩,Z3433⟩,⟨⟨Z723,Z5553,Z723,Z723⟩,⟨(R u126 Z1536 126),(R Z6759 u108 108),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 Z2534 113),Z7744,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z754 79),(R Z5683 u48 48),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u88 Z1643 88),Z6830,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R u116 (R Z2694 u114 114) 116) u120 120),(R Z7829 u104 104),(R (R u116 (R Z2694 u114 114) 116) u120 120),(R (R u116 (R Z2694 u114 114) 116) u120 120)⟩⟩,⟨⟨(R Z191 u84 84),Z4318,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1031,Z6052,Z1031,Z1031⟩,⟨Z1886,Z7070,Z1886,Z1886⟩,(R u63 Z3024 63)⟩,⟨⟨(R u88 Z396 88),Z4973,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1306,(R Z6323 u104 104),Z1306,Z1306⟩,⟨(R Z2051 u48 48),Z7253,(R Z2051 u48 48),(R Z2051 u48 48)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z614 u108 108),(R Z5266 u84 84),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1414,(R Z6603 u104 104),Z1414,Z1414⟩,⟨(R (R (R Z2369 u42 42) u48 48) u62 62),(R Z7617 u104 104),(R (R (R Z2369 u42 42) u48 48) u62 62),(R (R (R Z2369 u42 42) u48 48) u62 62)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z794 79),(R Z5784 u48 48),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1734 u42 42),Z6901,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u126 (R u118 Z2787 118) 126)⟩,⟨⟨Z244,(R Z4634 u48 48),Z244,Z244⟩,⟨Z1093,Z6112,Z1093,Z1093⟩,⟨Z1919,Z7127,Z1919,Z1919⟩,Z3084⟩,⟨⟨Z462,(R (R Z5051 u48 48) u120 120),Z462,Z462⟩,⟨Z1328,(R Z6432 u108 108),Z1328,Z1328⟩,⟨(R u106 Z2168 106),(R Z7278 u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z660 79),(R Z5353 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1447,(R Z6656 u108 108),Z1447,Z1447⟩,⟨(R u126 (R u106 Z2391 106) 126),(R Z7660 u104 104),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4034 u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z887,(R Z5858 u48 48),Z887,Z887⟩,⟨Z1791,Z6972,Z1791,Z1791⟩,(R (R (R Z2885 u24 24) u52 52) u54 54)⟩,⟨⟨Z286,(R Z4822 u48 48),Z286,Z286⟩,⟨Z1235,Z6176,Z1235,Z1235⟩,⟨(R u118 Z1956 118),Z7192,(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u127 (R u126 Z3153 126) 127)⟩,⟨⟨(R u15 Z518 15),Z5149,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1369,Z6496,Z1369,Z1369⟩,⟨Z2191,(R Z7355 u104 104),Z2191,Z2191⟩,Z3376⟩,⟨⟨Z708,(R Z5484 u48 48),Z708,Z708⟩,⟨Z1503,(R Z6726 u108 108),Z1503,Z1503⟩,⟨(R u49 Z2509 49),(R Z7712 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3644⟩⟩,⟨⟨⟨Z159,(R (R Z4190 u84 84) u86 86),Z159,Z159⟩,⟨Z960,Z5996,Z960,Z960⟩,⟨Z1823,(R Z7009 u104 104),Z1823,Z1823⟩,(R (R Z2986 u42 42) u62 62)⟩,⟨⟨(R u79 Z340 79),(R (R Z4921 u84 84) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1290,Z6236,Z1290,Z1290⟩,⟨Z2019,Z7229,Z2019,Z2019⟩,(R u126 Z3222 126)⟩,⟨⟨Z580,(R (R Z5197 u84 84) u86 86),Z580,Z580⟩,⟨Z1398,Z6548,Z1398,Z1398⟩,⟨(R Z2266 u42 42),(R Z7446 u104 104),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3456⟩,⟨⟨(R u15 Z735 15),Z5572,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u126 Z1545 126),Z6778,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z7759 u108 108),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R Z5728 u48 48),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u88 Z1650 88),(R Z6841 u104 104),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u120 120)⟩,⟨⟨(R u1 Z200 1),Z4370,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1049,Z6068,Z1049,Z1049⟩,⟨Z1896,(R Z7102 u108 108),Z1896,Z1896⟩,(R u127 Z3049 127)⟩,⟨⟨(R u1 Z415 1),(R Z4987 u48 48),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1315,(R Z6332 u108 108),Z1315,Z1315⟩,⟨(R Z2105 u42 42),Z7259,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3259 127)⟩,⟨⟨Z618,(R (R Z5288 u48 48) u84 84),Z618,Z618⟩,⟨Z1426,Z6616,Z1426,Z1426⟩,⟨(R (R (R Z2374 u42 42) u48 48) u62 62),Z7634,(R (R (R Z2374 u42 42) u48 48) u62 62),(R (R (R Z2374 u42 42) u48 48) u62 62)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5807 u48 48),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z1749 106),(R Z6912 u108 108),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u63 Z2815 63)⟩,⟨⟨Z263,(R Z4694 u48 48),Z263,Z263⟩,⟨(R u88 Z1156 88),Z6132,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1924,(R Z7166 u108 108),Z1924,Z1924⟩,(R u116 Z3099 116)⟩,⟨⟨(R Z484 u42 42),(R Z5061 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1332,Z6448,Z1332,Z1332⟩,⟨(R u106 Z2172 106),Z7289,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3321⟩,⟨⟨Z688,(R Z5374 u86 86),Z688,Z688⟩,⟨Z1478,Z6672,Z1478,Z1478⟩,⟨Z2401,(R (R Z7668 u104 104) u108 108),Z2401,Z2401⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4062,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),Z5878,(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1799,Z6978,Z1799,Z1799⟩,(R u49 Z2932 49)⟩,⟨⟨Z295,Z4868,Z295,Z295⟩,⟨Z1259,Z6192,Z1259,Z1259⟩,⟨(R u118 Z1960 118),Z7215,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z543 79),Z5159,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1376,Z6511,Z1376,Z1376⟩,⟨Z2235,(R Z7382 u104 104),Z2235,Z2235⟩,Z3397⟩,⟨⟨Z715,Z5513,Z715,Z715⟩,⟨Z1511,Z6749,Z1511,Z1511⟩,⟨(R u49 Z2514 49),(R Z7723 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3652⟩⟩,⟨⟨⟨Z164,(R Z4206 u84 84),Z164,Z164⟩,⟨(R Z966 u84 84),(R Z6004 u104 104),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1831,(R (R Z7017 u104 104) u108 108),Z1831,Z1831⟩,(R (R Z2990 u42 42) u62 62)⟩,⟨⟨(R u79 Z346 79),(R Z4928 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1294,Z6256,Z1294,Z1294⟩,⟨(R Z2028 u104 104),Z7237,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3235 63)⟩,⟨⟨Z586,(R Z5224 u84 84),Z586,Z586⟩,⟨Z1402,Z6567,Z1402,Z1402⟩,⟨Z2326,Z7577,Z2326,Z2326⟩,Z3491⟩,⟨⟨(R u79 Z742 79),(R Z5582 u48 48),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6806,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z7786,Z2594,Z2594⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3730,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z747 79),(R Z5621 u48 48),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6817,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7802 u104 104),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z178,(R Z4266 u86 86),Z178,Z178⟩,⟨Z984,Z6016,Z984,Z984⟩,⟨Z1848,Z7041,Z1848,Z1848⟩,(R u126 (R u106 Z2997 106) 126)⟩,⟨⟨(R Z377 u24 24),(R Z4941 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1299,(R Z6276 u108 108),Z1299,Z1299⟩,⟨Z2036,(R Z7243 u108 108),Z2036,Z2036⟩,(R u127 Z3248 127)⟩,⟨⟨Z599,(R Z5238 u84 84),Z599,Z599⟩,⟨Z1407,Z6579,Z1407,Z1407⟩,⟨Z2342,Z7587,Z2342,Z2342⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z786 79),(R Z5757 u48 48),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6855,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u118 (R u113 Z2732 113) 118)⟩,⟨⟨(R u65 Z226 65),(R Z4454 u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1071 u86 86),Z6080,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1905,Z7110,Z1905,Z1905⟩,(R u127 Z3061 127)⟩,⟨⟨(R u65 Z441 65),Z5010,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1320,Z6408,Z1320,Z1320⟩,⟨(R u106 Z2112 106),(R Z7267 u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z646 79),(R (R Z5308 u48 48) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1436,(R (R Z6635 u104 104) u108 108),Z1436,Z1436⟩,⟨(R u106 Z2381 106),Z7644,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z864,(R Z5828 u48 48),Z864,Z864⟩,⟨Z1765,Z6935,Z1765,Z1765⟩,(R u127 Z2850 127)⟩,⟨⟨Z271,(R Z4747 u48 48),Z271,Z271⟩,⟨Z1181,Z6147,Z1181,Z1181⟩,⟨Z1931,Z7178,Z1931,Z1931⟩,(R u116 Z3112 116)⟩,⟨⟨(R u106 Z500 106),(R Z5098 u48 48),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1338,(R Z6467 u104 104),Z1338,Z1338⟩,⟨(R (R u106 Z2183 106) u108 108),Z7331,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z3351⟩,⟨⟨Z695,(R (R (R Z5412 u48 48) u86 86) u120 120),Z695,Z695⟩,⟨Z1494,Z6700,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7690 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z924,Z5968,Z924,Z924⟩,⟨Z1814,Z6988,Z1814,Z1814⟩,(R u113 Z2952 113)⟩,⟨⟨(R u15 Z308 15),(R Z4894 u48 48),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1282,(R Z6208 u104 104),Z1282,Z1282⟩,⟨(R Z1972 u104 104),(R Z7220 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 (R u118 Z3212 118) 126)⟩,⟨⟨(R u79 Z555 79),Z5178,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1390,Z6532,Z1390,Z1390⟩,⟨Z2241,(R Z7429 u108 108),Z2241,Z2241⟩,Z3418⟩,⟨⟨Z720,Z5543,Z720,Z720⟩,⟨Z1529,Z6755,Z1529,Z1529⟩,⟨(R u113 Z2531 113),Z7740,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z751 79),(R Z5659 u48 48),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1629,(R Z6824 u108 108),Z1629,Z1629⟩,⟨(R u113 Z2635 113),(R Z7819 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4302 u86 86) u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z996 u24 24) u52 52),Z6036,(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z1871,(R Z7048 u108 108),Z1871,Z1871⟩,(R u106 Z3007 106)⟩,⟨⟨(R u88 Z385 88),Z4966,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1303,Z6300,Z1303,Z1303⟩,⟨Z2043,Z7249,Z2043,Z2043⟩,(R u127 Z3252 127)⟩,⟨⟨Z608,(R (R Z5254 u48 48) u84 84),Z608,Z608⟩,⟨Z1411,Z6588,Z1411,Z1411⟩,⟨Z2347,Z7604,Z2347,Z2347⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z790 79),(R Z5779 u48 48),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6889,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2743 113)⟩,⟨⟨(R u65 Z237 65),(R Z4574 u48 48),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1081,Z6100,Z1081,Z1081⟩,⟨Z1912,Z7117,Z1912,Z1912⟩,Z3071⟩,⟨⟨(R u65 Z450 65),(R Z5043 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1325,(R Z6423 u104 104),Z1325,Z1325⟩,⟨Z2121,(R (R Z7273 u104 104) u108 108),Z2121,Z2121⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5336 u48 48) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1444 u84 84),(R Z6651 u104 104),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u126 (R u106 Z2386 106) 126),Z7651,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3915,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z878,(R Z5853 u48 48),Z878,Z878⟩,⟨Z1787,Z6942,Z1787,Z1787⟩,(R (R (R Z2882 u24 24) u52 52) u54 54)⟩,⟨⟨Z277,(R Z4785 u86 86),Z277,Z277⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),Z6167,(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨Z1939,(R Z7183 u108 108),Z1939,Z1939⟩,(R u63 Z3140 63)⟩,⟨⟨(R u106 Z505 106),(R Z5134 u48 48),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1343,(R Z6476 u108 108),Z1343,Z1343⟩,⟨(R u106 Z2187 106),(R Z7338 u108 108),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3359⟩,⟨⟨Z703,(R Z5439 u48 48),Z703,Z703⟩,⟨Z1499,Z6719,Z1499,Z1499⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z7700 u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3639⟩⟩,⟨⟨⟨Z141,(R Z4174 u48 48),Z141,Z141⟩,⟨Z940,Z5991,Z940,Z940⟩,⟨Z1819,Z6997,Z1819,Z1819⟩,(R u113 Z2958 113)⟩,⟨⟨(R u79 Z331 79),Z4907,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,Z6220,Z1287,Z1287⟩,⟨Z2002,Z7226,Z2002,Z2002⟩,(R u126 (R u118 Z3218 118) 126)⟩,⟨⟨Z565,(R (R Z5194 u84 84) u86 86),Z565,Z565⟩,⟨Z1395,(R Z6541 u104 104),Z1395,Z1395⟩,⟨Z2262,(R Z7439 u108 108),Z2262,Z2262⟩,Z3436⟩,⟨⟨(R u15 Z726 15),(R Z5555 u48 48),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1538,Z6763,Z1538,Z1538⟩,⟨(R u113 Z2535 113),(R (R Z7749 u104 104) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z755 79),(R Z5694 u48 48),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u88 Z1646 88),(R Z6832 u104 104),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u120 120),(R Z7845 u108 108),(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u120 120)⟩⟩,⟨⟨(R Z192 u84 84),Z4322,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1032,Z6056,Z1032,Z1032⟩,⟨Z1892,Z7071,Z1892,Z1892⟩,(R u63 Z3025 63)⟩,⟨⟨(R Z401 u104 104),(R Z4975 u48 48),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1307,(R Z6324 u104 104),Z1307,Z1307⟩,⟨(R Z2052 u48 48),Z7256,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z615 u108 108),(R Z5269 u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1421,(R Z6604 u104 104),Z1421,Z1421⟩,⟨(R (R Z2370 u42 42) u48 48),Z7622,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5792 u48 48),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1735,Z6905,Z1735,Z1735⟩,(R (R u118 (R (R Z2802 u86 86) u114 114) 118) u120 120)⟩,⟨⟨Z247,(R Z4636 u48 48),Z247,Z247⟩,⟨Z1129,Z6120,Z1129,Z1129⟩,⟨Z1920,(R Z7154 u104 104),Z1920,Z1920⟩,Z3087⟩,⟨⟨Z471,(R Z5052 u48 48),Z471,Z471⟩,⟨Z1329,Z6436,Z1329,Z1329⟩,⟨(R u106 Z2169 106),Z7282,(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3317⟩,⟨⟨Z669,(R (R Z5359 u48 48) u86 86),Z669,Z669⟩,⟨Z1456,Z6659,Z1456,Z1456⟩,⟨(R u106 Z2392 106),(R Z7662 u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4035 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z888,(R (R Z5863 u48 48) u120 120),Z888,Z888⟩,⟨Z1796,Z6974,Z1796,Z1796⟩,Z2912⟩,⟨⟨Z288,(R Z4834 u48 48),Z288,Z288⟩,⟨Z1236,Z6184,Z1236,Z1236⟩,⟨Z1957,(R Z7195 u104 104),Z1957,Z1957⟩,(R u127 (R u126 Z3154 126) 127)⟩,⟨⟨(R u15 Z519 15),Z5152,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1370,Z6500,Z1370,Z1370⟩,⟨Z2214,(R Z7357 u108 108),Z2214,Z2214⟩,Z3378⟩,⟨⟨Z709,(R Z5495 u48 48),Z709,Z709⟩,⟨Z1505,Z6731,Z1505,Z1505⟩,⟨(R u49 Z2510 49),(R (R Z7713 u104 104) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3645⟩⟩,⟨⟨⟨Z160,(R Z4194 u84 84),Z160,Z160⟩,⟨Z961,Z5999,Z961,Z961⟩,⟨Z1825,(R Z7011 u108 108),Z1825,Z1825⟩,(R Z2987 u62 62)⟩,⟨⟨(R u79 Z341 79),(R Z4923 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1291,Z6244,Z1291,Z1291⟩,⟨(R Z2024 u104 104),(R Z7231 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u126 (R u118 Z3223 118) 126)⟩,⟨⟨Z581,(R (R (R Z5204 u48 48) u84 84) u86 86),Z581,Z581⟩,⟨Z1399,(R Z6551 u108 108),Z1399,Z1399⟩,⟨(R (R Z2268 u42 42) u48 48),Z7567,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3462⟩,⟨⟨(R u15 Z737 15),(R Z5573 u48 48),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1547 u86 86),Z6781,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2549 49),(R Z7762 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),(R Z5739 u48 48),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1655,(R Z6843 u108 108),Z1655,Z1655⟩,Z2700⟩,⟨⟨(R u1 Z201 1),Z4374,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1063,Z6072,Z1063,Z1063⟩,⟨Z1897,Z7106,Z1897,Z1897⟩,(R u127 Z3050 127)⟩,⟨⟨(R u1 Z426 1),Z4989,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1316,Z6336,Z1316,Z1316⟩,⟨(R Z2107 u42 42),(R Z7260 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5299 u48 48) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1427,Z6627,Z1427,Z1427⟩,⟨(R u106 Z2375 106),(R Z7636 u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5809,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1751,Z6913,Z1751,Z1751⟩,(R u63 Z2826 63)⟩,⟨⟨Z267,(R Z4696 u48 48),Z267,Z267⟩,⟨(R u88 Z1158 88),Z6136,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1925,Z7173,Z1925,Z1925⟩,Z3101⟩,⟨⟨(R u106 Z489 106),(R (R Z5069 u48 48) u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1333,Z6452,Z1333,Z1333⟩,⟨(R u106 Z2179 106),Z7296,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3323⟩,⟨⟨Z689,(R (R Z5378 u48 48) u86 86),Z689,Z689⟩,⟨Z1479,(R Z6676 u108 108),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7669 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4106 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z914 u84 84) u114 114),Z5907,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1800,Z6981,Z1800,Z1800⟩,(R u113 Z2940 113)⟩,⟨⟨(R Z296 u86 86),(R Z4872 u48 48),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1260,Z6196,Z1260,Z1260⟩,⟨(R u118 Z1967 118),Z7216,(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z544 79),Z5160,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1377,Z6512,Z1377,Z1377⟩,⟨(R Z2236 u108 108),Z7412,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3399⟩,⟨⟨Z716,(R Z5517 u48 48),Z716,Z716⟩,⟨Z1512,Z6751,Z1512,Z1512⟩,⟨(R u49 Z2515 49),(R Z7726 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3661⟩⟩,⟨⟨⟨Z165,(R (R Z4238 u48 48) u84 84),Z165,Z165⟩,⟨(R Z967 u84 84),Z6007,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1833,(R Z7018 u104 104),Z1833,Z1833⟩,(R (R Z2991 u42 42) u62 62)⟩,⟨⟨Z349,(R (R Z4933 u48 48) u84 84),Z349,Z349⟩,⟨Z1295,Z6260,Z1295,Z1295⟩,⟨Z2029,Z7238,Z2029,Z2029⟩,(R u63 Z3237 63)⟩,⟨⟨Z588,(R Z5225 u84 84),Z588,Z588⟩,⟨Z1403,Z6568,Z1403,Z1403⟩,⟨Z2328,Z7578,Z2328,Z2328⟩,Z3493⟩,⟨⟨(R u79 Z743 79),Z5599,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6808,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R Z7790 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z748 79),(R Z5628 u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1606,Z6818,Z1606,Z1606⟩,⟨(R u113 Z2632 113),(R Z7803 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z180,(R Z4270 u86 86),Z180,Z180⟩,⟨(R Z991 u24 24),Z6027,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u116 Z1854 116),Z7042,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u126 Z2998 126)⟩,⟨⟨(R Z378 u24 24),(R (R Z4948 u48 48) u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1300,Z6280,Z1300,Z1300⟩,⟨Z2037,Z7244,Z2037,Z2037⟩,(R u127 Z3249 127)⟩,⟨⟨Z602,(R (R Z5243 u48 48) u84 84),Z602,Z602⟩,⟨Z1408,Z6580,Z1408,Z1408⟩,⟨Z2343,Z7588,Z2343,Z2343⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z787 79),Z5762,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6864 u104 104) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u118 (R u113 Z2733 113) 118)⟩,⟨⟨(R u65 Z227 65),Z4470,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1072 u86 86),(R Z6084 u108 108),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1906,(R Z7111 u104 104),Z1906,Z1906⟩,(R u127 Z3062 127)⟩,⟨⟨(R u65 Z446 65),(R Z5017 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,Z6412,Z1322,Z1322⟩,⟨(R u106 Z2113 106),Z7268,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z647 79),(R (R Z5323 u48 48) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1439,(R (R Z6636 u104 104) u108 108),Z1439,Z1439⟩,⟨(R u126 Z2382 126),(R Z7645 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z875,(R Z5829 u120 120),Z875,Z875⟩,⟨Z1770,Z6936,Z1770,Z1770⟩,(R u127 Z2852 127)⟩,⟨⟨Z272,(R Z4764 u48 48),Z272,Z272⟩,⟨(R u88 Z1216 88),Z6148,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1933,Z7180,Z1933,Z1933⟩,(R u116 Z3115 116)⟩,⟨⟨(R u106 Z501 106),(R Z5111 u48 48),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1339,(R Z6468 u104 104),Z1339,Z1339⟩,⟨(R (R u106 Z2184 106) u108 108),Z7332,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,Z3352⟩,⟨⟨Z696,(R (R Z5413 u48 48) u86 86),Z696,Z696⟩,⟨Z1495,Z6713,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7692 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4138,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z925,Z5980,Z925,Z925⟩,⟨Z1815,Z6993,Z1815,Z1815⟩,(R u113 Z2953 113)⟩,⟨⟨(R u15 Z309 15),Z4896,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1283,Z6211,Z1283,Z1283⟩,⟨Z1977,Z7221,Z1977,Z1977⟩,(R u126 (R u118 Z3214 118) 126)⟩,⟨⟨(R u79 Z556 79),(R Z5179 u48 48),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1392,Z6535,Z1392,Z1392⟩,⟨Z2250,Z7433,Z2250,Z2250⟩,Z3420⟩,⟨⟨Z721,(R Z5547 u48 48),Z721,Z721⟩,⟨(R u126 Z1530 126),Z6756,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 Z2532 113),(R Z7741 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z752 79),(R Z5668 u48 48),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1630 u24 24),Z6828,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),(R Z7822 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z189,(R Z4306 u86 86),Z189,Z189⟩,⟨Z1023,Z6040,Z1023,Z1023⟩,⟨Z1873,Z7052,Z1873,Z1873⟩,(R u126 (R u106 Z3010 106) 126)⟩,⟨⟨(R u88 Z391 88),Z4968,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1304,Z6312,Z1304,Z1304⟩,⟨Z2046,(R Z7250 u104 104),Z2046,Z2046⟩,(R u127 Z3253 127)⟩,⟨⟨Z612,(R Z5259 u84 84),Z612,Z612⟩,⟨Z1412,Z6599,Z1412,Z1412⟩,⟨Z2348,Z7611,Z2348,Z2348⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z792 79),Z5781,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1712,(R Z6894 u104 104),Z1712,Z1712⟩,(R u113 Z2744 113)⟩,⟨⟨(R u65 Z238 65),(R Z4606 u48 48),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1082,Z6104,Z1082,Z1082⟩,⟨Z1917,(R Z7121 u104 104),Z1917,Z1917⟩,Z3075⟩,⟨⟨(R u65 Z452 65),Z5045,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1326,(R Z6424 u104 104),Z1326,Z1326⟩,⟨Z2135,(R Z7274 u104 104),Z2135,Z2135⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z658 79),(R Z5341 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1445 u84 84),(R Z6652 u104 104),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u106 Z2387 106),(R Z7653 u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3986 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z885,Z5855,Z885,Z885⟩,⟨Z1788,Z6970,Z1788,Z1788⟩,(R (R Z2883 u24 24) u54 54)⟩,⟨⟨Z282,(R (R Z4795 u48 48) u86 86),Z282,Z282⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),Z6168,(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z1942,Z7184,Z1942,Z1942⟩,(R u127 (R u126 Z3151 126) 127)⟩,⟨⟨Z506,Z5138,Z506,Z506⟩,⟨Z1364,Z6480,Z1364,Z1364⟩,⟨(R (R u106 Z2188 106) u108 108),Z7343,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,Z3372⟩,⟨⟨Z704,(R Z5469 u48 48),Z704,Z704⟩,⟨Z1500,Z6720,Z1500,Z1500⟩,⟨(R Z2504 u104 104),(R Z7705 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3641⟩⟩,⟨⟨⟨Z155,(R Z4178 u120 120),Z155,Z155⟩,⟨Z941,Z5992,Z941,Z941⟩,⟨Z1820,(R Z7002 u104 104),Z1820,Z1820⟩,Z2961⟩,⟨⟨(R u79 Z334 79),(R Z4917 u48 48),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1288,Z6231,Z1288,Z1288⟩,⟨Z2015,Z7227,Z2015,Z2015⟩,(R u126 (R u118 Z3220 118) 126)⟩,⟨⟨Z574,(R (R Z5195 u84 84) u86 86),Z574,Z574⟩,⟨Z1396,(R Z6543 u104 104),Z1396,Z1396⟩,⟨(R (R Z2263 u42 42) u48 48),Z7440,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,Z3437⟩,⟨⟨(R u15 Z728 15),Z5561,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u126 Z1539 126),(R Z6772 u104 104),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u113 Z2536 113),(R Z7750 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z757 79),(R Z5713 u48 48),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u88 Z1647 88),(R Z6834 u108 108),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R (R u116 (R (R Z2696 u84 84) u114 114) 116) u120 120)⟩,⟨⟨(R Z193 u84 84),Z4346,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1046,Z6060,Z1046,Z1046⟩,⟨Z1893,Z7096,Z1893,Z1893⟩,(R u63 Z3037 63)⟩,⟨⟨Z406,Z4980,Z406,Z406⟩,⟨Z1308,Z6327,Z1308,Z1308⟩,⟨Z2083,Z7257,Z2083,Z2083⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z616 u108 108),(R (R Z5273 u48 48) u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1423,Z6608,Z1423,Z1423⟩,⟨(R (R Z2372 u48 48) u62 62),(R Z7626 u108 108),(R (R Z2372 u48 48) u62 62),(R (R Z2372 u48 48) u62 62)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5802,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1736 u42 42),Z6907,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2806⟩,⟨⟨Z255,(R Z4678 u48 48),Z255,Z255⟩,⟨(R Z1151 u24 24),Z6124,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1922,(R Z7157 u104 104),Z1922,Z1922⟩,(R Z3093 u52 52)⟩,⟨⟨(R Z481 u42 42),(R (R Z5057 u84 84) u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1330,Z6446,Z1330,Z1330⟩,⟨(R u106 Z2170 106),(R Z7283 u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3318⟩,⟨⟨Z671,(R Z5363 u86 86),Z671,Z671⟩,⟨Z1470,Z6660,Z1470,Z1470⟩,⟨(R u126 (R u106 Z2393 106) 126),Z7663,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4050,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z889,(R Z5864 u48 48),Z889,Z889⟩,⟨Z1797,(R Z6975 u104 104),Z1797,Z1797⟩,(R u49 Z2920 49)⟩,⟨⟨Z291,(R Z4845 u48 48),Z291,Z291⟩,⟨Z1247,Z6186,Z1247,Z1247⟩,⟨(R u118 Z1958 118),(R Z7197 u108 108),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z531 15),(R Z5153 u48 48),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1371,Z6504,Z1371,Z1371⟩,⟨Z2229,Z7361,Z2229,Z2229⟩,Z3380⟩,⟨⟨Z711,Z5510,Z711,Z711⟩,⟨Z1506,Z6736,Z1506,Z1506⟩,⟨(R u49 Z2511 49),(R Z7714 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3647⟩⟩,⟨⟨⟨Z161,(R Z4198 u84 84),Z161,Z161⟩,⟨(R Z964 u84 84),Z6000,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1827,Z7012,Z1827,Z1827⟩,(R (R Z2988 u42 42) u62 62)⟩,⟨⟨(R u79 Z343 79),(R Z4924 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1292,Z6248,Z1292,Z1292⟩,⟨(R Z2025 u104 104),Z7232,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u126 Z3226 126)⟩,⟨⟨Z583,(R (R Z5218 u48 48) u84 84),Z583,Z583⟩,⟨Z1400,(R Z6552 u108 108),Z1400,Z1400⟩,⟨Z2300,(R Z7571 u104 104),Z2300,Z2300⟩,Z3488⟩,⟨⟨(R u15 Z739 15),(R Z5577 u48 48),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6782,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z7777 u104 104) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z764 15),(R Z5743 u48 48),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6847,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2719 49)⟩,⟨⟨(R u1 Z213 1),(R Z4406 u48 48),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1064,(R Z6075 u104 104),Z1064,Z1064⟩,⟨Z1899,Z7107,Z1899,Z1899⟩,(R u127 Z3051 127)⟩,⟨⟨(R u65 Z434 65),Z5002,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,Z6347,Z1317,Z1317⟩,⟨(R Z2108 u42 42),Z7261,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z622 15),(R Z5301 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1430,Z6628,Z1430,Z1430⟩,⟨Z2378,(R Z7638 u108 108),Z2378,Z2378⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5811 u48 48) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z1753 106),Z6916,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u127 Z2846 127)⟩,⟨⟨Z268,(R (R Z4710 u48 48) u120 120),Z268,Z268⟩,⟨(R u88 Z1159 88),Z6140,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1926,Z7175,Z1926,Z1926⟩,(R u116 Z3106 116)⟩,⟨⟨(R u106 Z492 106),(R Z5074 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1334,Z6456,Z1334,Z1334⟩,⟨(R u106 Z2180 106),Z7320,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3324⟩,⟨⟨Z690,(R (R Z5386 u48 48) u86 86),Z690,Z690⟩,⟨Z1481,(R Z6687 u108 108),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7672 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4122 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z915 u86 86) u114 114),Z5956,(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1808,Z6982,Z1808,Z1808⟩,(R u113 Z2943 113)⟩,⟨⟨(R Z297 u86 86),Z4878,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1262,Z6200,Z1262,Z1262⟩,⟨Z1968,Z7217,Z1968,Z1968⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z545 79),(R Z5161 u48 48),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1381,(R Z6516 u108 108),Z1381,Z1381⟩,⟨(R Z2237 u108 108),Z7422,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3412⟩,⟨⟨Z717,(R Z5518 u120 120),Z717,Z717⟩,⟨Z1514,Z6752,Z1514,Z1514⟩,⟨(R u49 Z2518 49),Z7729,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3663⟩⟩,⟨⟨⟨Z172,(R Z4254 u86 86),Z172,Z172⟩,⟨Z972,Z6008,Z972,Z972⟩,⟨Z1836,(R Z7021 u104 104),Z1836,Z1836⟩,(R u126 Z2992 126)⟩,⟨⟨Z353,(R Z4935 u84 84),Z353,Z353⟩,⟨Z1296,(R Z6267 u104 104),Z1296,Z1296⟩,⟨Z2031,Z7239,Z2031,Z2031⟩,(R u63 Z3242 63)⟩,⟨⟨Z590,(R (R Z5231 u48 48) u84 84),Z590,Z590⟩,⟨Z1404,Z6572,Z1404,Z1404⟩,⟨Z2338,(R Z7581 u104 104),Z2338,Z2338⟩,Z3495⟩,⟨⟨(R u79 Z744 79),(R Z5604 u48 48),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6809,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7793,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3725⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26425 ok26425)
