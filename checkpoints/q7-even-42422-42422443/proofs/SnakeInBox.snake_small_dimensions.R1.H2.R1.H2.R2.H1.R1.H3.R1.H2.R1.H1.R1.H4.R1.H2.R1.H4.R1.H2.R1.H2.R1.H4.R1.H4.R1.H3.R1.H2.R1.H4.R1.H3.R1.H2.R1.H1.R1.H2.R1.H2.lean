import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s14383 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 97863514603532) (lf 155653) (lf 155653)) (lf 128657491845258) (lf 2023647) (lf 131956025983066)) (node (node (lf 1220629) (lf 81371108933652) (lf 1220629) (lf 1220629)) (lf 51133398229021) (lf 3506479) (lf 6375440392)) (node (node (lf 2214830097) (lf 101159767867448) (lf 2214830097) (lf 2214830097)) (lf 68727060930661) (lf 3482023) (lf 105015306551346)) (node (lf 134152768077972) (lf 16577650871) (lf 136349911810076) (lf 81367887151112))) (node (node (node (lf 4764803079) (lf 115455700910092) (lf 4764803079) (lf 4764803079)) (lf 1843345) (lf 17249050865) (lf 9297996768450533867548)) (node (node (lf 1269787) (lf 101160975794218) (lf 1269787) (lf 1269787)) (lf 16980353181) (lf 3547567) (lf 105014500835340)) (node (node (lf 88859811120682653817520134) (lf 101162049798200) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16040911055) (lf 3416479) (lf 12818513980)) (node (lf 16711622839) (lf 136905708437688) (lf 105564793733166) (lf 990889780730806280))) (node (node (node (lf 15944059559947) (lf 990873288056324116) (lf 15944059559947) (lf 15944059559947)) (lf 2007251) (lf 3211529) (lf 1135043453861691432)) (node (node (lf 51129237020685) (lf 9002839868166017318962) (lf 51129237020685) (lf 51129237020685)) (lf 843877) (lf 3178841) (lf 122605478952980)) (node (node (lf 10994736881380117200906) (lf 7248478268) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 16846332147) (lf 16107044931) (lf 115455096979538)) (node (lf 532543) (lf 16846250203) (lf 136351656640566) (lf 7248248840))) (node (node (node (lf 11745222791) (lf 8117396136133673811988) (lf 11745222791) (lf 11745222791)) (lf 189122443157590) (lf 3227925) (lf 8855365002464456196160)) (node (node (lf 1319067) (lf 9002920932959310135346) (lf 1319067) (lf 1319067)) (lf 6912794663) (lf 3195235) (lf 105014500868134)) (node (node (lf 63225878437907) (lf 120953527566424) (lf 63225878437907) (lf 63225878437907)) (lf 2040053) (lf 7600923328666862616592) (lf 122610311331932)) (node (lf 56630687948871) (lf 139105000128732) (lf 13825065036) (lf 81366679191564)))) (node (node (node (node (lf 286739) (lf 101160975794188) (lf 286739) (lf 286739)) (lf 59929625468941) (lf 2105473) (lf 136354475212896)) (node (node (lf 151734014066692) (lf 81371109064724) (lf 151734014066692) (lf 151734014066692)) (lf 68725987057693) (lf 3326259) (lf 105015708942344)) (node (node (lf 6509830161) (lf 101162049568824) (lf 6509830161) (lf 6509830161)) (lf 13429788191944845590604) (lf 3195253) (lf 122607895101496)) (node (lf 100617327796375) (lf 66528306077785) (lf 12482723880) (lf 91266444738568))) (node (node (node (lf 91269532598407) (lf 134148203937804) (lf 91269532598407) (lf 91269532598407)) (lf 50033618214931) (lf 17249018081) (lf 1116978477548535836)) (node (node (lf 6107389979) (lf 134148203708458) (lf 6107389979) (lf 6107389979)) (lf 778327) (lf 3293511) (lf 6375915532)) (node (node (lf 100067236438150) (lf 990893080339775544) (lf 100067236438150) (lf 100067236438150)) (lf 13577380161132323242088) (lf 3383707) (lf 122609640030278)) (node (lf 1531963) (lf 8389615731) (lf 119858445107246) (lf 101159767834632))) (node (node (node (lf 9887580933094851559428) (lf 801722101559345172) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 2007189) (lf 3326217) (lf 9298023804341949300790)) (node (node (lf 85837127663781805736280084) (lf 97863514685490) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 942115) (lf 3391835) (lf 81370236370964)) (node (node (lf 11142328850567594819598) (lf 134148204068924) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 2007157) (lf 100065222246416) (lf 122609640243282)) (node (lf 1581247) (lf 68727732019261) (lf 117660227125306) (lf 111056580591624))) (node (node (node (lf 1224988445433233416) (lf 81368558567444) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 121510733439179) (lf 3391773) (lf 8855446067257749012544)) (node (node (lf 1826977) (lf 945853785531105330) (lf 1826977) (lf 1826977)) (lf 66528037642343) (lf 3342691) (lf 105014501408806)) (node (node (lf 12282388627) (lf 120953527664732) (lf 12282388627) (lf 12282388627)) (lf 8121147479) (lf 9298275985030361579536) (lf 134155384815724)) (node (lf 12027736546106338197510) (lf 974959) (lf 16107044940) (lf 81369766199308)))) (node (node (node (node (lf 1204363) (lf 1098979471933243404) (lf 1204363) (lf 1204363)) (lf 12322920488879339913230) (lf 8658067521) (lf 138555109113976)) (node (node (lf 1286293) (lf 828753594928267302) (lf 1286293) (lf 1286293)) (lf 15101305051) (lf 3178813) (lf 6376062984)) (node (node (lf 15100813469) (lf 990893079265853496) (lf 15100813469) (lf 15100813469)) (lf 7584210991) (lf 3252619) (lf 101161445818424)) (node (lf 9076653869361651925142) (lf 66527500640313) (lf 14362001448) (lf 101158828195848))) (node (node (node (lf 9740061023700435124228) (lf 134148204101644) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12470512453668770955282) (lf 3162371) (lf 9150593952646429409308)) (node (node (lf 14698127515) (lf 7248478250) (lf 14698127515) (lf 14698127515)) (lf 1827031) (lf 3408207) (lf 12818513932)) (node (node (lf 31338833174537) (lf 1098979471933669432) (lf 31338833174537) (lf 31338833174537)) (lf 1657395039200723048) (lf 548904) (lf 122610311200838)) (node (lf 137451705688242) (lf 8255332411) (lf 138550143057966) (lf 101162049536008))) (node (node (node (lf 1140973575) (lf 8117369114535909539860) (lf 1140973575) (lf 1140973575)) (lf 103367511432038939215151174) (lf 3326221) (lf 9298023806540972556346)) (node (node (lf 990879889489084564) (lf 97862441025586) (lf 990879889489084564) (lf 990879889489084564)) (lf 1990891) (lf 3375457) (lf 105013293285396)) (node (node (lf 1581231) (lf 7248609350) (lf 1581231) (lf 1581231)) (lf 1675407239156768882) (lf 113259361976336) (lf 14966128728)) (node (lf 1581121) (lf 68726792364093) (lf 12885524544) (lf 1098993765584617480))) (node (node (node (lf 1187983) (lf 1098959680723976212) (lf 1187983) (lf 1187983)) (lf 9224371956933029675162) (lf 3473695) (lf 981902372551442508)) (node (node (lf 1826971) (lf 97863783350322) (lf 1826971) (lf 1826971)) (lf 13282196222757368004648) (lf 3178861) (lf 14965997610)) (node (lf 1089973376620322962) (lf 16712130803) (lf 102265050841116) (lf 101158827950088)) (node (lf 58829979639883) (lf 2105583) (lf 123159127523406) (lf 828753594659684364)))) (node (node (node (node (lf 1409392645) (lf 134148203708428) (lf 1409392645) (lf 1409392645)) (lf 1843407) (lf 8657969249) (lf 9297942725255005323292)) (node (node (lf 12282159239) (lf 1098969576328986662) (lf 12282159239) (lf 12282159239)) (lf 14832853149) (lf 3440961) (lf 7248535560)) (node (node (lf 352291) (lf 945857082723811384) (lf 352291) (lf 352291)) (lf 16175194347) (lf 3187075) (lf 101162318291000)) (node (lf 66524816023607) (lf 113643749955258445145505848) (lf 16643981352) (lf 97861232902152))) (node (node (node (lf 5033517067) (lf 81367887331348) (lf 5033517067) (lf 5033517067)) (lf 16309248211) (lf 3285391) (lf 1008908577555300392)) (node (node (lf 1286173) (lf 134148204068906) (lf 1286173) (lf 1286173)) (lf 12987084341976450695200) (lf 3277139) (lf 6980100108)) (node (node (lf 1333122668064743462) (lf 115454627168316) (lf 1333122668064743462) (lf 1333122668064743462)) (lf 7852679251) (lf 12885450816) (lf 14966161478)) (node (lf 68723839311931) (lf 16980599003) (lf 113261912113206) (lf 115454224334856))) (node (node (node (lf 9731956875) (lf 828743699323617300) (lf 9731956875) (lf 9731956875)) (lf 1108007568553951382) (lf 3490065) (lf 9298167921729048674362)) (node (node (lf 270351) (lf 7748542335944778924082) (lf 270351) (lf 270351)) (lf 7852630117) (lf 3490145) (lf 81370840555540)) (node (node (lf 1974465) (lf 990902975675990090) (lf 1974465) (lf 1974465)) (lf 16712114419) (lf 131951059927056) (lf 134148203995224)) (node (lf 11806492703664705568800) (lf 1153060609606975708) (lf 123158187999296) (lf 120953527566344))) (node (node (node (lf 5570453523) (lf 945837292856688660) (lf 5570453523) (lf 5570453523)) (lf 53332555817037) (lf 3162411) (lf 1135043453861691468)) (node (node (lf 1564815) (lf 9003001997752602951730) (lf 1564815) (lf 1564815)) (lf 16846250187) (lf 3285391) (lf 122607492448306)) (node (lf 2007219) (lf 16577880279) (lf 117658213859356) (lf 6979420168)) (node (lf 129207314768011) (lf 2056431) (lf 131955757547606) (lf 134148203560972))))) (node (node (node (node (node (lf 90119) (lf 1098976173398310924) (lf 90119) (lf 90119)) (lf 59929625469003) (lf 2023615) (lf 136354072559706)) (node (node (lf 1243008891726479364) (lf 1098959680724205588) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 68725718605853) (lf 3522863) (lf 14965374984)) (node (node (lf 4362346525) (lf 945857082320977976) (lf 4362346525) (lf 4362346525)) (lf 62129722662989) (lf 3506545) (lf 1004423675128807474)) (node (lf 31339772796967) (lf 2039929) (lf 138548935098396) (lf 990873288056143880))) (node (node (node (lf 4765048839) (lf 120952453791756) (lf 4765048839) (lf 4765048839)) (lf 131956429406352) (lf 17249050849) (lf 8855301932278463594524)) (node (node (lf 3959660571) (lf 1098979471933243434) (lf 3959660571) (lf 3959660571)) (lf 1135030266232520860) (lf 3162439) (lf 14965620748)) (node (node (lf 100617059360903) (lf 101162318233656) (lf 100617059360903) (lf 100617059360903)) (lf 16040911023) (lf 3441021) (lf 14966128700)) (node (lf 136902151184567) (lf 140754200477880) (lf 11677564974) (lf 97863514603528))) (node (node (node (lf 42332338626571) (lf 81370840121364) (lf 42332338626571) (lf 42332338626571)) (lf 1728661) (lf 3227913) (lf 9150449847353957941294)) (node (node (lf 51131384569877) (lf 945853783786094642) (lf 51131384569877) (lf 51131384569877)) (lf 942181) (lf 3227993) (lf 801722103908155412)) (node (node (lf 1433647) (lf 134148203937852) (lf 1433647) (lf 1433647)) (lf 16577880243) (lf 85771570872336) (lf 1004423677276291154)) (node (lf 516155) (lf 16846250171) (lf 138550679928886) (lf 134148203708424))) (node (node (node (lf 13892706439) (lf 828743702276407316) (lf 13892706439) (lf 13892706439)) (lf 1794139) (lf 3277077) (lf 9150512907644345892928)) (node (node (lf 1319063) (lf 945853784188928050) (lf 1319063) (lf 1319063)) (lf 16040911015) (lf 3228003) (lf 860285396503117862)) (node (node (lf 11289668611578869858322) (lf 1098999263142838360) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 2072821) (lf 8043645186436697161744) (lf 1099000919389798492)) (node (lf 47834057990151) (lf 140754468896988) (lf 14362001484) (lf 801722100888010764)))) (node (node (node (node (lf 77978150488493595035746308) (lf 990893079265738764) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1495245658989871116) (lf 8658067577) (lf 138553498501216)) (node (node (lf 1243008891726479364) (lf 1098959680724336660) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 68725718491165) (lf 3359031) (lf 14965768200)) (node (node (lf 6510092321) (lf 101162318004280) (lf 6510092321) (lf 6510092321)) (lf 7584211051) (lf 3228021) (lf 945860937456959544)) (node (lf 135801968418983) (lf 66528306077753) (lf 12885426216) (lf 91266713174024))) (node (node (node (lf 22541129293831) (lf 120953259130892) (lf 22541129293831) (lf 22541129293831)) (lf 12470512453668972421186) (lf 17249018049) (lf 1134992876326453276)) (node (node (lf 10537361555) (lf 134148203790378) (lf 10537361555) (lf 10537361555)) (lf 778319) (lf 3342663) (lf 14965850124)) (node (node (lf 126456052433063) (lf 9003002001051137835064) (lf 126456052433063) (lf 126456052433063)) (lf 13577380161132323242088) (lf 3473791) (lf 6376063046)) (node (lf 33539064487979) (lf 8389615723) (lf 123156980039726) (lf 945857082320945160))) (node (node (node (lf 9887797112474035109892) (lf 801722102230433812) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 134155184259220) (lf 3178765) (lf 9298276005921082507318)) (node (node (lf 85837127663781805736280076) (lf 97863783120946) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106994141370981130044981282) (lf 3490139) (lf 122605479182356)) (node (node (lf 11745419407) (lf 134148204101692) (lf 11745419407) (lf 11745419407)) (lf 68727597867123) (lf 102264245534736) (lf 120959097602136)) (node (lf 1564859) (lf 68727329366109) (lf 123157785346106) (lf 111057654333448))) (node (node (node (lf 1224996691971784716) (lf 81369766526996) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 138003542139083) (lf 3490077) (lf 9298167925027583557696)) (node (node (lf 1269911) (lf 9002956961756329164850) (lf 1269911) (lf 1269911)) (lf 66528037642341) (lf 3178857) (lf 1098983323579875366)) (node (node (lf 16308953267) (lf 1098999263142936668) (lf 16308953267) (lf 16308953267)) (lf 8121147447) (lf 10469310492) (lf 81365202731016)) (node (lf 12027736550504384708614) (lf 115457138689183988937637950) (lf 16643981388) (lf 81370839941132)))) (node (node (node (node (lf 9799024774) (lf 4698112012) (lf 9799024774) (lf 9799024774)) (lf 16040714443) (lf 8658034801) (lf 837755296490520604)) (node (node (lf 3691175955) (lf 7748461264554416341030) (lf 3691175955) (lf 3691175955)) (lf 139103322218715) (lf 3350935) (lf 14965997576)) (node (node (lf 15101075617) (lf 1098979471933358136) (lf 15101075617) (lf 15101075617)) (lf 7449960495) (lf 3424633) (lf 122607895248952)) (node (lf 9076653869361651826838) (lf 113643749955258445950943320) (lf 14630469672) (lf 7248101384))) (node (node (node (lf 1188972292462395396) (lf 6789149498030877360148) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 14698602707) (lf 3187075) (lf 9298275991627431346204)) (node (node (lf 12550627475) (lf 134148203937834) (lf 12550627475) (lf 12550627475)) (lf 1827023) (lf 3490127) (lf 6376062988)) (node (node (lf 57728185999399) (lf 5906153532) (lf 57728185999399) (lf 57728185999399)) (lf 1657395039200706664) (lf 11677319203) (lf 6980100166)) (node (lf 1126004372998078618) (lf 8255135803) (lf 102266795671606) (lf 101162317971464))) (node (node (node (lf 3154255887) (lf 801722104512135188) (lf 3154255887) (lf 3154255887)) (lf 103367511432038939215151126) (lf 3375377) (lf 1116994970222952506)) (node (node (lf 120957017759898) (lf 990889780730970162) (lf 120957017759898) (lf 120957017759898)) (lf 16242262246) (lf 3408225) (lf 81370236518420)) (node (node (lf 1433745) (lf 134148204101702) (lf 1433745) (lf 1433745)) (lf 1675405039932162148) (lf 117657408552976) (lf 12818677848)) (node (lf 11806492703664705601592) (lf 114852675792889672658419804) (lf 113262583201856) (lf 6980042760))) (node (node (node (lf 1812111379) (lf 1098959680724058132) (lf 1812111379) (lf 1812111379)) (lf 9224371956933029609626) (lf 3522847) (lf 1008923970718318668)) (node (node (lf 1237135) (lf 1098976173398622258) (lf 1237135) (lf 1237135)) (lf 1925227) (lf 3244397) (lf 122610311200810)) (node (lf 1515699) (lf 16712130791) (lf 105563585773596) (lf 4026630152)) (node (lf 50033081278475) (lf 2105567) (lf 136353267253326) (lf 91266444738572)))) (node (node (node (node (lf 1105927) (lf 6979895308) (lf 1105927) (lf 1105927)) (lf 1974479) (lf 8657969217) (lf 6863008536317934354460)) (node (node (lf 14429642887) (lf 97862440861738) (lf 14429642887) (lf 14429642887)) (lf 16980386013) (lf 3473729) (lf 134148203995144)) (node (node (lf 417827) (lf 8117513249515194957880) (lf 417827) (lf 417827)) (lf 16175194343) (lf 3219847) (lf 1098983324787834936)) (node (lf 66524279136297) (lf 140754200477940) (lf 16912449576) (lf 909824986230177800))) (node (node (node (lf 13624270987) (lf 81368558419988) (lf 13624270987) (lf 13624270987)) (lf 14698569875) (lf 3293443) (lf 1135009369000722472)) (node (node (lf 33537051025429) (lf 134148204101674) (lf 33537051025429) (lf 33537051025429)) (lf 12987084341976450662432) (lf 3293523) (lf 14966161420)) (node (node (lf 32438747488267) (lf 115455700910140) (lf 32438747488267) (lf 32438747488267)) (lf 7852679219) (lf 622627) (lf 134148203995206)) (node (lf 68723570860061) (lf 16980598971) (lf 117659958689846) (lf 5906071560))) (node (node (node (lf 9731956871) (lf 828743699994705940) (lf 9731956871) (lf 9731956871)) (lf 135254830145686) (lf 3522833) (lf 981890277923455040)) (node (node (lf 221199) (lf 909824987169898546) (lf 221199) (lf 221199)) (lf 1892455) (lf 3514795) (lf 122605479460884)) (node (node (lf 1974417) (lf 111057923014730) (lf 1974417) (lf 1974417)) (lf 16980549875) (lf 136349106503696) (lf 134155384815704)) (node (lf 1153027620231119008) (lf 140754468946164) (lf 131954281152576) (lf 7248609288))) (node (node (node (lf 12013723795) (lf 9002956945263654748180) (lf 12013723795) (lf 12013723795)) (lf 68725987057755) (lf 3244331) (lf 9150666047623862812768)) (node (node (lf 1826959) (lf 97863783481394) (lf 1826959) (lf 1826959)) (lf 137454927306954) (lf 3375473) (lf 945853783786119218)) (node (lf 1515669) (lf 16577880247) (lf 119857237147676) (lf 7247855624)) (node (lf 128657491869899) (lf 2056415) (lf 136353804124246) (lf 97860561813516))))) (node (node (node (node (node (lf 155655) (lf 101159096745996) (lf 155655) (lf 155655)) (lf 51132458688525) (lf 1958111) (lf 138553095848026)) (node (node (lf 1243008891726479364) (lf 990873289130475540) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 68725987057741) (lf 3162419) (lf 81370235961352)) (node (node (lf 6509830173) (lf 101160975827000) (lf 6509830173) (lf 6509830173)) (lf 68727060930637) (lf 3539313) (lf 122607492759602)) (node (lf 93696104730989123407855654) (lf 66528440393785) (lf 11677319208) (lf 1098959680723648520))) (node (node (node (lf 11208351879) (lf 6980042764) (lf 11208351879) (lf 11208351879)) (lf 1728595) (lf 17249050817) (lf 9298023790048298139676)) (node (node (lf 6107144219) (lf 5906071594) (lf 6107144219) (lf 6107144219)) (lf 794719) (lf 3211591) (lf 122607492284428)) (node (node (lf 127005875364007) (lf 1098979471933505592) (lf 127005875364007) (lf 127005875364007)) (lf 16040714415) (lf 3539325) (lf 14966161468)) (node (lf 16711688377) (lf 140754200461496) (lf 113261375242286) (lf 97863783038984))) (node (node (node (lf 15944059559941) (lf 81371108556820) (lf 15944059559941) (lf 15944059559941)) (lf 2007261) (lf 3260681) (lf 9150512897748741242926)) (node (node (lf 51131384569869) (lf 97862440943666) (lf 51131384569869) (lf 51131384569869)) (lf 942183) (lf 3277145) (lf 860288693830090772)) (node (node (lf 11142112669538808283150) (lf 120953259130940) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 16846315699) (lf 9664004112) (lf 115455701016658)) (node (lf 516151) (lf 16846119099) (lf 105565599039546) (lf 6979895304))) (node (node (node (lf 13892968591) (lf 828743702544842772) (lf 13892968591) (lf 13892968591)) (lf 104576584825608357357961242) (lf 3293461) (lf 9150566950839874437184)) (node (node (lf 1319055) (lf 8117513246216660074546) (lf 1319055) (lf 1319055)) (lf 16577781927) (lf 3260771) (lf 860288695038050342)) (node (node (lf 11289920815357025861650) (lf 7248609368) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 2023543) (lf 8855301925681393827856) (lf 7248609375)) (node (lf 12027736550504854511682) (lf 1056879) (lf 14630469708) (lf 828743699054886924)))) (node (node (node (node (lf 1138823) (lf 101162049536012) (lf 1138823) (lf 1138823)) (lf 1695823) (lf 8658067569) (lf 136355548954736)) (node (node (lf 151734483853316) (lf 1098959680724369428) (lf 151734483853316) (lf 151734483853316)) (lf 12839492374438441861196) (lf 3424567) (lf 6375915528)) (node (node (lf 10805813393) (lf 1098979471933276216) (lf 10805813393) (lf 10805813393)) (lf 7584211047) (lf 3277173) (lf 1004418177973239864)) (node (lf 7010591510958326464662) (lf 66528305946681) (lf 622632) (lf 1098969576328445960))) (node (node (node (lf 22541129293829) (lf 7248609292) (lf 22541129293829) (lf 22541129293829)) (lf 12470404365078690807826) (lf 17248821441) (lf 8043744272225569259548)) (node (node (lf 10537361547) (lf 1098993765584617514) (lf 10537361547) (lf 10537361547)) (lf 1843423) (lf 3490125) (lf 122609103093772)) (node (node (lf 126455515504774) (lf 101162318364728) (lf 126455515504774) (lf 126455515504774)) (lf 1657386792662171752) (lf 3539327) (lf 14965997638)) (node (lf 94905178124558541550665754) (lf 8389615707) (lf 131953073193006) (lf 101160975794184))) (node (node (node (lf 1171471) (lf 7748434233061047418900) (lf 1171471) (lf 1171471)) (lf 48934106587207) (lf 3244301) (lf 8855301948771138011194)) (node (node (lf 87971467575444) (lf 1098976173398392882) (lf 87971467575444) (lf 87971467575444)) (lf 1925351) (lf 3244381) (lf 945837291984273428)) (node (node (lf 16040452263) (lf 111057654333510) (lf 16040452263) (lf 16040452263)) (lf 68727597867109) (lf 105562780467216) (lf 122610311200856)) (node (lf 1564855) (lf 68727329366077) (lf 136351925076026) (lf 115455700910088))) (node (node (node (lf 1224996691971784712) (lf 81370840268820) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 121510733373595) (lf 3522845) (lf 9298239982621621616704)) (node (node (lf 1269903) (lf 990889780731117618) (lf 1269903) (lf 1269903)) (lf 66528037642281) (lf 3211625) (lf 105015708942378)) (node (node (lf 12550824083) (lf 134148204101736) (lf 12550824083) (lf 12550824083)) (lf 7986896951) (lf 95667980976156) (lf 91262015340552)) (node (lf 1663051) (lf 2105595) (lf 16912449612) (lf 81371108376588)))) (node (node (node (node (lf 872488965) (lf 5906071564) (lf 872488965) (lf 872488965)) (lf 13893197967) (lf 8658034785) (lf 1134992876326158364)) (node (node (lf 12282159251) (lf 8117396146029278461990) (lf 12282159251) (lf 12282159251)) (lf 123709890977949) (lf 3375425) (lf 122610311200776)) (node (node (lf 1008911880453062800) (lf 8117477220718175928376) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 7449927727) (lf 3449251) (lf 105015709335608)) (node (lf 1515577) (lf 113643749955258445950943288) (lf 15033172008) (lf 134148203560968))) (node (node (node (lf 1138699) (lf 801722100888190996) (lf 1138699) (lf 1138699)) (lf 16309215443) (lf 3195139) (lf 1008901980485435432)) (node (node (lf 12550627467) (lf 1098999263142838314) (lf 12550627467) (lf 12550627467)) (lf 1843297) (lf 3162451) (lf 14965997580)) (node (node (lf 57727112241161) (lf 6979895356) (lf 57727112241161) (lf 57727112241161)) (lf 1974511) (lf 11677491246) (lf 14966128710)) (node (lf 137451705688218) (lf 16980599027) (lf 105565330604086) (lf 1098979471933243400))) (node (node (node (lf 5301739535) (lf 801722104780570644) (lf 5301739535) (lf 5301739535)) (lf 135254830145746) (lf 3408145) (lf 9298140900131284402234)) (node (node (lf 120956816408724) (lf 97863514767410) (lf 120956816408724) (lf 120956816408724)) (lf 7315726437) (lf 3440993) (lf 122605479329812)) (node (node (lf 1974447) (lf 945866979402203210) (lf 1974447) (lf 1974447)) (lf 1675407238955417700) (lf 119856431841296) (lf 14966161496)) (node (lf 96718788228421268288241696) (lf 114852675792889672658288700) (lf 117660629778496) (lf 7248478216))) (node (node (node (lf 3422724115) (lf 909808495569223700) (lf 3422724115) (lf 3422724115)) (lf 9224371956382669815962) (lf 3227943) (lf 1117010363385823308)) (node (node (lf 1564823) (lf 990889781536456754) (lf 1564823) (lf 1564823)) (lf 7315742763) (lf 3260781) (lf 14966161450)) (node (lf 16443187379) (lf 16712130775) (lf 10469605404) (lf 5905678344)) (node (lf 129207314800843) (lf 2105535) (lf 119861129461846) (lf 4026875916)))) (node (node (node (node (lf 1543577607) (lf 134148203790348) (lf 1543577607) (lf 1543577607)) (lf 1695889) (lf 8657838145) (lf 9297978754052024352796)) (node (node (lf 14429905047) (lf 1098976173398310954) (lf 14429905047) (lf 14429905047)) (lf 15101304989) (lf 3506497) (lf 134155384815624)) (node (node (lf 1368103) (lf 9002956965054864048184) (lf 1368103) (lf 1368103)) (lf 16040943823) (lf 3375485) (lf 1099000916973879352)) (node (lf 66524816023593) (lf 1153058410315284664) (lf 100067235512366) (lf 945853783786012680))) (node (node (node (lf 13624369291) (lf 945837291111530516) (lf 13624369291) (lf 13624369291)) (lf 1089990970954113170) (lf 3326211) (lf 1008919572671741992)) (node (node (lf 33537319477269) (lf 828760191998033970) (lf 33537319477269) (lf 33537319477269)) (lf 15101304993) (lf 3342675) (lf 134155384815628)) (node (node (lf 10994736881380318601250) (lf 120952453791804) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 7718199347) (lf 622659) (lf 134155384815686)) (node (lf 68723839311901) (lf 16846315739) (lf 123157516910646) (lf 120952453562376))) (node (node (node (lf 11745222795) (lf 7748461254658811691028) (lf 11745222795) (lf 11745222795)) (lf 66526963769431) (lf 3178773) (lf 1116998268757835840)) (node (node (lf 188431) (lf 8117477217419641045042) (lf 188431) (lf 188431)) (lf 7047274567) (lf 3539297) (lf 122605479493652)) (node (node (lf 131954281660560) (lf 990907373722501202) (lf 131954281660560) (lf 131954281660560)) (lf 16980582645) (lf 138548129792016) (lf 122610311299164)) (node (lf 581699) (lf 1153060609606975708) (lf 136352327729216) (lf 134148204068872))) (node (node (node (lf 12013756563) (lf 990873288056700948) (lf 12013756563) (lf 12013756563)) (lf 53332555816989) (lf 3309867) (lf 9298276029010826690656)) (node (node (lf 8191210140627507527822) (lf 1098976173398753330) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 68727060930667) (lf 3408241) (lf 945853784658690098)) (node (lf 2007225) (lf 16577781975) (lf 123155772080156) (lf 134148203315208)) (node (lf 119860593516682) (lf 2056383) (lf 138552827412566) (lf 97862440861708))))) (node (node (node (node (node (lf 155659) (lf 909828284765110284) (lf 155659) (lf 155659)) (lf 59928551710733) (lf 9445859000902036996286) (lf 131956428636256)) (node (node (lf 151734483853330) (lf 9003001981259928535060) (lf 151734483853330) (lf 151734483853330)) (lf 53332555702301) (lf 3309875) (lf 122605478772744)) (node (node (lf 4362346513) (lf 990893079265771576) (lf 4362346513) (lf 4362346513)) (lf 13429788193594314408036) (lf 3178869) (lf 105015709057080)) (node (lf 93696104730989123407757334) (lf 70926621122617) (lf 12214255656) (lf 828753594659684360))) (node (node (node (lf 11208417415) (lf 7248478220) (lf 11208417415) (lf 11208417415)) (lf 63228026216531) (lf 17249018097) (lf 963856087936237596)) (node (node (lf 3959644179) (lf 6979813418) (lf 3959644179) (lf 3959644179)) (lf 778331) (lf 3260743) (lf 14965768204)) (node (node (lf 127005875298439) (lf 990893080071340088) (lf 127005875298439) (lf 127005875298439)) (lf 1974385) (lf 3359103) (lf 115455096930374)) (node (lf 136352328261814) (lf 2056315) (lf 117659421818926) (lf 1098976173398310920))) (node (node (node (lf 42333143965709) (lf 1098959680723828756) (lf 42333143965709) (lf 42333143965709)) (lf 1810581) (lf 3293449) (lf 9297996782744185028662)) (node (node (lf 85837127537679366701088780) (lf 990889780730888242) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 942187) (lf 3359067) (lf 828743701672427540)) (node (node (lf 11142328850567594852366) (lf 7248609340) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 16309182643) (lf 95667175669776) (lf 122609640210514)) (node (lf 516143) (lf 2072701) (lf 12482871354) (lf 7248330760))) (node (node (node (lf 1187857) (lf 9002839851673342902292) (lf 1187857) (lf 1187857)) (lf 104576584825608357357895706) (lf 3326229) (lf 9298140903429819285568)) (node (node (lf 1564833) (lf 945853785262669874) (lf 1564833) (lf 1564833)) (lf 135255904018598) (lf 3309923) (lf 105014501015590)) (node (node (lf 12550856883) (lf 134148204101720) (lf 12550856883) (lf 12550856883)) (lf 8121147507) (lf 9150593946049359642640) (lf 134155384815720)) (node (lf 12027664488512300269574) (lf 1007727) (lf 15033172044) (lf 81367887151116)))) (node (node (node (node (lf 1204359) (lf 101162317971468) (lf 1204359) (lf 1204359)) (lf 12322920488879339945998) (lf 8658067553) (lf 138554572243056)) (node (node (lf 10537312403) (lf 828753594659717158) (lf 10537312403) (lf 10537312403)) (lf 12839492374438441861148) (lf 3359035) (lf 115455096930312)) (node (node (lf 12953329821) (lf 101160975908920) (lf 12953329821) (lf 12953329821)) (lf 7584211023) (lf 3309941) (lf 105015709204536)) (node (lf 9076653869361651925158) (lf 70926621024313) (lf 13825065000) (lf 97859890659336))) (node (node (node (lf 1188959098322862084) (lf 134148204068876) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12470512451469747699730) (lf 9482761497348356702400) (lf 8265105201110486532124)) (node (node (lf 12550643867) (lf 120952453791786) (lf 12550643867) (lf 12550643867)) (lf 1827035) (lf 3359055) (lf 122609640030220)) (node (node (lf 126456052375686) (lf 1098979471933636664) (lf 126456052375686) (lf 126456052375686)) (lf 1657395039200723052) (lf 327715) (lf 120952655151174)) (node (lf 104466155454618) (lf 8389615675) (lf 136351119769646) (lf 990893079265738760))) (node (node (node (lf 1140973579) (lf 801722103438393364) (lf 1140973579) (lf 1140973579)) (lf 48934106488855) (lf 3293453) (lf 9150449853951027707962)) (node (node (lf 990879889489084564) (lf 945853783786176562) (lf 990879889489084564) (lf 990879889489084564)) (lf 1990887) (lf 3318163) (lf 1004418175557320724)) (node (node (lf 1071961176664227982) (lf 7248478278) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 13724936103172250681444) (lf 9664299024) (lf 6980100184)) (node (lf 1564847) (lf 68727329235005) (lf 138550948364346) (lf 115455969345544))) (node (node (node (lf 1224996691971768328) (lf 81371108704276) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 120410684874907) (lf 3359007) (lf 9298276011418640646208)) (node (node (lf 1564827) (lf 97863514914866) (lf 1564827) (lf 1564827)) (lf 13282196226605860044900) (lf 3309929) (lf 12818513962)) (node (lf 16308986035) (lf 7986667575) (lf 100066027552796) (lf 2818670600)) (node (lf 50033081294923) (lf 2105591) (lf 117661569302606) (lf 1098959680723648524)))) (node (node (node (node (lf 1409359877) (lf 6979813388) (lf 1409359877) (lf 1409359877)) (lf 1071978770998050958) (lf 8658034753) (lf 6862972507520915324956)) (node (node (lf 14429642899) (lf 91266713714726) (lf 14429642899) (lf 14429642899)) (lf 16980353243) (lf 3408193) (lf 6980100104)) (node (node (lf 319523) (lf 909828287046959160) (lf 319523) (lf 319523)) (lf 7449731119) (lf 3539321) (lf 122607895380024)) (node (lf 35737953558569) (lf 113643749955258445950812216) (lf 16107044904) (lf 97860561813512))) (node (node (node (lf 2885787659) (lf 828743699055067156) (lf 2885787659) (lf 2885787659)) (lf 14430134419) (lf 3219847) (lf 1135007169977434152)) (node (node (lf 14698373275) (lf 7248609322) (lf 14698373275) (lf 14698373275)) (lf 12987084341976450695256) (lf 3195219) (lf 122610311200780)) (node (node (lf 57728185999369) (lf 134148203790396) (lf 57728185999369) (lf 57728185999369)) (lf 2105585) (lf 12885426211) (lf 7248535622)) (node (lf 35738222026781) (lf 16980599019) (lf 12214435894) (lf 4698112008))) (node (node (node (lf 5301985295) (lf 9002812830075578630164) (lf 5301985295) (lf 5301985295)) (lf 122060220809366) (lf 3457297) (lf 8855446063959214129210)) (node (node (lf 120957017759892) (lf 1098976173398474802) (lf 120957017759892) (lf 120957017759892)) (lf 7852597349) (lf 3473761) (lf 1004423673115541524)) (node (node (lf 1581201) (lf 111057654448202) (lf 1581201) (lf 1581201)) (lf 1675407239156768868) (lf 123154966773776) (lf 134153237332056)) (node (lf 11806492703664705601568) (lf 114852675792889672121417788) (lf 119859653066816) (lf 120953259130888))) (node (node (node (lf 5570207763) (lf 909808495837659156) (lf 5570207763) (lf 5570207763)) (lf 1810525) (lf 3424553) (lf 1117015860944044108)) (node (node (lf 1826967) (lf 990889781804892210) (lf 1826967) (lf 1826967)) (lf 16040943819) (lf 3342701) (lf 860288695843356722)) (node (lf 1466517) (lf 16712130743) (lf 113260167282716) (lf 120952453169160)) (node (lf 120410416439435) (lf 2056439) (lf 123159664394326) (lf 6979665932)))) (node (node (node (node (lf 2617319431) (lf 111057654333452) (lf 2617319431) (lf 2617319431)) (lf 1974497) (lf 17249050873) (lf 7084387479601361141788)) (node (node (lf 963870385950048390) (lf 101159096746026) (lf 963870385950048390) (lf 963870385950048390)) (lf 139103322218653) (lf 3522881) (lf 122605478772748)) (node (node (lf 30239724216359) (lf 990893079266000952) (lf 30239724216359) (lf 30239724216359)) (lf 16040943791) (lf 3391869) (lf 122609640030268)) (node (lf 12953526455) (lf 1153058410315284664) (lf 102266258800686) (lf 97862440861704))) (node (node (node (lf 111061010333835) (lf 81369766379540) (lf 111061010333835) (lf 111061010333835)) (lf 1810643) (lf 3178761) (lf 1008926169741606952)) (node (node (lf 33537050976269) (lf 828760193877082162) (lf 33537050976269) (lf 33537050976269)) (lf 1153045214564941984) (lf 3424599) (lf 860278798225293332)) (node (node (lf 10994736874783047434250) (lf 6980042812) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 16577896691) (lf 16107044899) (lf 122609103372362)) (node (lf 1423205656064114716) (lf 16846315707) (lf 131953610063926) (lf 6979813384))) (node (node (node (lf 13892706443) (lf 828743701202665492) (lf 13892706443) (lf 13892706443)) (lf 1549304248956297302) (lf 3195157) (lf 1135012667535753280)) (node (node (lf 86441664369572614215221262) (lf 909824988243640370) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 7047274535) (lf 3162467) (lf 1099000914557960212)) (node (node (lf 1466419) (lf 115455969525842) (lf 1466419) (lf 1466419)) (lf 16980582645) (lf 9150422809263519252496) (lf 120953527566399)) (node (lf 680003) (lf 140754468946140) (lf 138551351017536) (lf 134148204101640))) (node (node (node (lf 14161436819) (lf 81370840498196) (lf 14161436819) (lf 14161436819)) (lf 68725718605901) (lf 3359023) (lf 9298276037806919712880)) (node (node (lf 1318945) (lf 1098976173398786098) (lf 1318945) (lf 1318945)) (lf 62129722712141) (lf 3457393) (lf 1004418177570586674)) (node (lf 2007189) (lf 16577781943) (lf 131951865233436) (lf 828743699054886920)) (node (lf 128656686538890) (lf 2023663) (lf 123159932829786) (lf 990889780730806284))))))
set_option maxRecDepth 524288 in
private def p14383 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x281c318828b0ced281e14482850c51281604e825a9397103c4e54a03815e034228fc4d707ce147a500c36d08f9029e05381ac93ff10d423e49fd81620a5406949fb8992134a4fcc1d7019627de235849c93eb015403549e7860a279a4cbc311132e11fc19740ad815602b400949f38162034a06fc97701bd12c626484b089ef10b415f445188a213da4f8c9e1137127be0f789ed862e083a1a1c343080d11ee087847a93d7127426c82ba93d30ee414983de93cf014c1888520939306f44e449e580a601aa4f1c289081e0ae24f0c4d709f225dc26889a300a60c444cc84e3026a01b24e6c1bd1399277e20889dd83ae0f5c4edc4e9092d2766085852a92e710644b989b8939f036c4e749d792f20aea4eac9a308a5274e1d981ef04cd273608189cc937b0c3c4de49d180a6273e0eb89bf00d5270e18889c313620cba4e6c2890a55272e4b982b8939310440eb49c7861e083a4e2c0a505060cce1d68266865b0ccc1f2832c9387040c4e0c41b03ad26fe22c849c8a57107429549bd80aa083a4ddc4f9066126c624f85049357044415f499b861e0cc24cac2b913231364281498f862e05224c5c06d08b60cc24bdc3ad04c925ce1eb84e909a514b64dc897900d914ae0eb849d09b20ae2294c4350879149e4bd89b88a4301ac197845b88b6141228fc4f9065d14661ea82d907ad024e0e58092818f0414063451583362642288c0170111143616c898a8a030b644c744ff83822652271c1c709c5136e2c389b0899f07044d544cb854e266a0b1c11b02c507660e081d8827b046409e41418232050209fc119027d1286083897285730a9415c41e583ba07920f5c1dd03d5061e0e281868293071c0a44145838e05120c2c1c50309059608d816483ab07040ea41d38382074a117c1df045d079e0ee81e683d307740f4422b83be08aa116c1df0459099e1538266841f0aac107443b894210ea24fc4a1093d120e250848288b7128422d446b89b611aa256c4db095912ce26d84b28927136c265445989b61162005c4930015114624984508893124c22444898926122221ac4cf0869113e267844e8977133c25d44f98a0213fa25fc515097d13a6290851e8993148426444e18a521382263c529098d12be29484ae891f14a4247448b8a52122a273c4f90a19131627c84c4899b1444266444d8a221132239c51908e5070e28c81c2896b146425a43eb8a560faa272c52d07d5138629383ea8597139416544df89c20b2a239c4df059511c627482ca887b139c16540df88e2037a21dc47301bd002e21e800a886b10ec0054431886a002a0e1c431001506b60e181ac84cb0a9c132425185520942129c2a904a5084615582108463077c11842b7854a0ada3c1c1cb0f05076e0e481da937304244d44993883a264a4d2c3471349035e08880d68a37070c28d444183ba11021e1c1cb0785053e0e7814e842f0acc10b418f839a063a0c9c1cd032506c60e581b0835f072c0d7425b8562096a12cc2b104b106360e6818c832307340c842558562095212bc2b104ad0afe15682be84eb0abc13a4271855e09c2139c2af04e5260e158898288ef145423b448d8a2a1232030c36d0a1d0176030805d002526de08181b7136b028c064446d820a137406484a108d91e0e1dd81b085770a9415d477786360c6416945b589aa144e28a85128b0f16d42c581990b0d16d60cd819d0b691dae4da8777018603143b547778f0602fc3bb49b58f021dcc06087bc936710841ed41b3839606ca4d8c5c10b32065c2ee49af816a06d2171c2e505c6101a278c2f5023213c20edc42503b513be16e802105e200cc251c4ef088f133c223447f894611fa271c053029106d60e581b488f702bc069447586460c7c169446f823200dc0a0446788f2112a232c3f707da0e8a22bc40d07a90db626784648353124c2334121839210b408981da814310941ef4093821210641528311038e014c0d484d109ae14a4280846f08fe149c22b84ff028e0524035806d065e0cc416f801f006e005417a82d5028211f423d84cf0a2210ec271847500160b2c090809306da037c1f580a1074e06d20a3c311038e014c0a349ad8a3e148427e49ab882207524d4c2a508320ae24c6c2d91319269e22e84858a3212124d2c07f0479264e0e08992934714a423f40c7854a0ae406384d308d31484234499186d626424d0c4a3095d0ede1db83b505a5267e17c81fb077a0b4a4cec1c903b5266e052826693330c4419849978622047c0a44995854a042c4c982b9093a136626d84d89327042c0ec4991838a047c188814901ba061a28dc3b3015206b206bc2ad053a0afa06ac0d501c2035a278c2cb09e20c22220c2e1004607aa1d2c51b08810e861d283ef0741263e1e58209061126361e6830889e313c428c84de93170f2c1aa44f38a2213ca4c4c3cd06a9261e1e68904930b01dc04549838702027412c446389f2118a438c87102fa21621e1c3c30361260624285190a0d0f8e1598325042d0f861f083ed07c512a626784a889db0fac1988527094714a427d44338866128a25cc4a30a3213aa23cc51908f110e621c84b8886f10dc27644a5886e12924bfc51108f525f616f82f092f701bc4bcc4d712ef140422b4975812e026c009409581320254009497380a601b20ebc1c103ad25c607180eb01a525be07280ed01a5) (q (ReplayFast.packedGroup 6 0x1822339c31d05a513fe0298979137113de20e84fe8227044c27b4671883e0e6a31dc10f133918be1b083a08c5b0c3c4fc4397882a0e5a1a9c2b1055e0d4a313c2ad05620abc313862d04f218ba30fc27b0bd9180e25a822e8beb09345144353850e09f43384347944608ba160c2dd0e5a0b741a3873d071210041f9839b058219cc123835285830b741a3873d071210041f9839b058208fc1a9c2ad0c1217d439142c185ba0d1c39e838905820b141a9850f06da1ca403b808900321aaa1a3c17d0caa0b7415882af068e01dc03a8729134a1be21a3c2dd0e5a1c2420083f307460e441568609056217ec157860305820b1430f82790e460914355873d003218ec1a346558caa1404123869e8a4f042429346a382320b54362465587f60fcc1ef85010caa1adc35d83d10d4d1956339850107f60ab407480f1055e1adc0da86a301a61a9c32a81ab02ee1a92339c5010d3d11c603c833d08e1140628086d50a021bd428283fb07e6100433986df07360e2436086d707b208241e586788d831b7c1c486c105ea046439a82d5047e1b3c0ef833908e6141c1a94673848a140433982410d9d19ce37a85010dae082407480f1019e0ab415882af0d960934338867304fa189a280c5010de91bc617e82ee8a170f2c1a745018a0a0fcc2008249048e0e6c2808763041217ac0bd871c8a03100412483f307360fec12383d90a0a140437986f104120f2c1c486788a030fec1f98249048e0f64121850505ea046416a83fb01d203c40bb817b141a06d438e86ff03be0ce41a985070a1611cc27985010e451bfe15682af0e3e1d0c37f83cd0356195237ac6dd048e1d8437a83fb07e60ab407480f1055e05fc3b483d902ee06d439280d30e0a06ac1e786548e8f01e40b2473585ba1b2a38ec71d07160e24389471d8eb60e4438e472385ba1cc238bc0c5009515ee21984b5045e08b416281ef03c90b464ce89aa847b0ac415782b303fa07ec00882d1047914163a8857b0a0a08fc3a3824d0e6915ee3ae82ad055e15ec2ff80e901e2034a36dc2b1055e26922bdc57b07f60fcc12483dc8af71c8c3ae82ad01d203c415786db01a2030c2be87170af52856044876780c20d522fac0e901e20abc301827d0bea160238bc2790ae917fe50a87170bfe0a24302471784fa0a0c30545f581220342282c2ad05620abc2fa85f70a0a1d7413d85fd06c60fec1f983dc8a0b141438b83f3056210041228767073a1d441c685fa947f041451ec9db057128ee03b83390a5128e620d830f020e26ee4dd81d893f310644dc89db93220cc2282c2b1055a17dc15785f5032a14142fc81590baa107427f82790bc5141615882ad0bee106415985ef061e0abc2fa819501d203c419885030a0a136424f89930baa055c2a989b904ee09f40698578937726ec24d49cf93b60f524d5c19109b50a7e211829f13550f161458047020210340de89cf13f102de1e280b7036928de0de81bb0b89277620883ad13b928562bd8a150af928d621383a2934f01d419d8089134e0592519c2d7068d289e25a845c93131b841154985869e0c14177471b85ba00840f4470b8dda02fc287836d13091c1e1dd83da85e30b7417846f7816a06ba32cc10313f1001e00381648a2f127c28b46558caa196413e86208913139c27a447182ca12242384491890a1242376c3391311148618285208dd70bd428044a9895210f2374c349030111fe1a2847f09c51b9e01080328d8b0bd423946bf8bc6187e2f5825d0bcd04ee30f80f503960fd40e68403039e072412d812902561a8400d800f059e0b6c1d1817109b61bb437b87070e2a1a2438786c50e161afc19e813a8d8b090c12086c50e36194603a86510b930184288413b83ba07ac25584a7087204ec3628243144e1c2a09dc1190396073c00b80750016172409d85a68ca30b5c32846e583d60b1411746e3845e1b8621c84a68d7f1c1c126870a8d430fd40e6840303921a820ccc54903321532350c1a706c20e6a328c33b068d191e16e81e4868f0e241a9407f8396073403f834702e118ee03080888c4b022403083528c3f18ec35f86a107fa072c1fa80e701de1ba437380cd0dc202fc30f86470dca05f40b986eb07b61b8c1e681ab0c41187e37386e907fa072c1fa81c90c3e06ac37181790dd60f6c1e686248c8f1b9c1fe81cb07ea19440cb8613035606e437186470c29194637383fd03960fd40e6861b035606e4371861d0c8f05e41ed463b87fa072c1fa81cd039205fc0bd81770dd61b9437186e70dd20f6c37083cd0356191c31d81970ca128c601b804a945f06ac237c2f508dd28b616e802103d528ae1fa8403074528a619e8a2780f208ba512c33b06a50d16188832e86870d141a143d7875e0f5a4f6c05713d9288e21c82ca80b710a41cf405980b2016c0094a21853a10a44d549bf937e07620d6c0a3075e06b250fc1090575287626a84d70a2613e41cc83e90651025604a801302d2064250dc30f065d28661b58186942f285c496838d12d9285e1c4839112611fa606180c50fd1266e176899a942b09ec2c1439786d20e5a055c0ab0199284e12e8578942308cc12a4a0f941e0a141448574941f17b41438582941b02440664a0b839602bc07e4a09815e06d24f3c101081a011c4f349e3808e04044f1897992f201aa06fc0df00d5281e08289e28cef) (ReplayFast.packedGroup 6 0x1dc00c8021049a08bc07c84bc8307082407387a1047e0914179879d0f4e1e7c0ef807705b20ce43c7879902321e8c12682dd068d039e10480e703061e8411f879c8307081c0738019046208fc46c81ff041a233c01088e703061c6a118c209040e039c46e88e5040207fc11c820d11a6008400c82d305b607a40c1c4ab0352112401780470001039e103820900ee039c46e820103fe098c10687a111a623b4077c021049a060a073c077040e091407787a70f3e1e6c3d18799067207fc16e824d041a039c11741cb83520222077c24500ee081c10482310042072c19c80ef11b623bc10081ff05ba098c10681e90dc22842077c077049a03bc11786e1145908c6122801911aa235c46882d503cb0e2403741cb80422384479820103fe0934131820d030729a411640e781ce12da07cc1a908920214023802e81df23d446f88d504d207fc100802111ce08341318077049a29a411840e7894a0792065c0a30376032a068c10504fa26a44fd826480ff0344380807f02ee1b4203fc0e701a21c0403f808102f2092a073c24501a21c0407a80f907ea039c07781cd080607240b9852081a30344123813b01ce03bc07a80f901a205ec387818308060fd40bf839f0eae1c841fe81cd03921d2c1ee83cf0c9619240ce863681a31c8407380ef0da218543a580d101861bbc0e581cf0356184a30ac6d10e42039c07786b1019a02fc12287570e4204ec1fe83f5039a073c3a983db079a185430e811f0c31184e30986168a431c3c1cf84da86870d0c0b840d9881a1482037c33900ee1892034c06901b201ba180c34d06020f4a32cc411014a0a0c32c4267857227ec13346db8776028235bc991137102760cf809c8d4b0c4434ac41913b6287a32ac19d0bb5186e05680cc8c2704ec0e581cd0c26047c30d4463820e155a222c2f506110c9e08c803703850b063b080f10d9e03a406786b70d2a195436d87430e9a141439882d50caa005c28282ad05660b041118067005e111423180888583005c193808905820ab4158845d08be10cc21b83a5145a0bbc017825d0d4a011c2be474380421cc2381c24d14591b6e03b80750e061b6c3a14a11867208c24fbc0b102220a54068435986b20b4a292c3bd05a607d41394517833e04820ebc525093e075a13ac517072907e611983811422095c1fb837d01d625d416981f904e907564fb81d494d703b413a43bd877a0f041694a698dc2079a532ca6504570ce415382a904550a3615382a507960a3252ec43914b9299e15482a504c22974532c4b50981298e3708a5c94c31314253464785560aa43234a5f898a098252ec2a7055201dc11640878042079a02bc057010d296e0e68377080d263e1be825a868304042a7433f86820cfc203408f811e0172389c057131d1c3e389870f01f9296618b811f09c527ae20e810b13d50dc61b9837105a5295e21581a50c7526fe08389bf00d9287e20c8a1e83ef07dc10b4a558826287c26a84d70a2613e41c983e906610afe21482be94a7041c0eb4087862e27b40438148947f26fc03549e585da28e202cc0e501da279402c476385f207ea338c2a107c112061b183e0811b0d74338408789661202000c08d0002021a382c419147d083e06d820e8ddb0b64376466b80321c121bcc4150cd508d61bc82348cd3104c33443b386f60eca1c0c3790ec509661de8258813b0e0404e4997838e265a524ca490ea129462c685eb033a1742527c2f703f5269e0d589a69363067430449958206225a197c419132a0cba2c8c59904ba164244bc9b1148d1e0e0b387828edb1de4099876c8f17225c3ed81330f15225e09b8131112d29364488135121127064d889c0948b13dc2c549b193622912525c33906761e72521c33906a928f620c8a3c9387290c4e14a498832276a4e1c9c30bb1291e20d81d8830b0dac0c24a4588360cba4c8c991065927ae4f5899284a30da41284a439386040c2be4a41895e27b2109c2f7042607ea1ecc29707b1288e04880d48cd7105c3354a0d89d20f4a4d5c3f913561dda149c29307b112460b38491036506660cc855a940b00dc4fec2f50a5127be07181928e8f0cec3a349e5811e0332335c40b0cd5274e0b386f693a30a5c2eb49cb8c1a181c12e85f893930c144e54669882a105c334465d860a19724e1c10b020a15ca4d5c35b1365146e0af851a892303ac0c84259853226aa0dfc491037d02660c8818f013204b211ac23504b119ce120825488e3046c2384321864219ca4d5c23904e10ece0b5819081530ecc05482648ed325d412d4763846a09523aec40f050a0ada379c6f309621bd215dc41505751d6e1f883ff073511b623682b88347068c1ce4431874a10c23a8c41905751cf620c82b68e6b0f441e6892a8e5b1f6c3e582070ef1027604e8192899f040c0de84ce8993132424b4729804e04ba392c207041d1c8e1c589668e3f0a741114717835623ea0b2c33b00ea0592007c00f02e111c60ef84708e1700dc38b450b85b2142a382c2d90e1511fe188847e8dff106c4e146f9820e274227fc10909fd1bd602b89ee8de702a44e946df820e2792295c1090a5506b60dd81ac8daf040c4e446d5822227f2367c0810ca909a613482008d970e0450246c5853208cc138c0b104e11b0607580e3019d1a9e08181070a851a961c186be872f09741cb469f8216))) (q (ReplayFast.packedGroup 6 0x6ba32dc7770ae1149e2078527057100f601e81fc804b0094096435d82060762046c35d011a0fdc4d9431b90220824495411f8276047a18cc31b063108de4c08a24812f025c11b462786fa0b9a30fc01700dd17de4d885d88b7706cc2c14375805202b204fc375013d15c617d82d2846f08dc12b439988260e621acc3f706b10dfe1b8839a86b30bec1bf431986320d62282c825071620a20d1c42b0345033e08680ce8a03047c097441f87161b7a11cca170471101e40788070406202a200c809071220321bfc37f06f60b4a191c36b0b750c7e191831f06b30d643ad42f985f203f21fdc24507410f7e1ef83fb12920e3449f43fb87160e444a143f38ece022a1efc90d12120e2448243c186be107c1ed439d87ee0fb41ce439f82da004a10bc21704450d0e01e80fa867f0cfc42e823f10c10cfe123824312350b8e530825e85a30cec23142c1877a09ca158c24d00ee0ce437183de83eb02cc009419f83ea0f04535821680bb059c0cf402788ea01740a74025804e009407d42af85ae25f20d1c377034503a60748342855b03a419f423d81d2296a0eac0e91415047e07482e281fb03a420340fb81d203f207bc103036e07544db4057823e015a078c38905ae0934002867481d303a411e823f058103a615682af05a21c2420082ad07e61404157870d073e03c407d80f701d21c3c158824d0bf50b4615685010e3a1412157c2ad0a020abc20083f3073e141409b871d0b310abe28082ad01ee0fcc0748401073e1a4c16886830a021a741c680e901e205dc34380cd0d1602fc2c042ad82fa1b3c11e82c107f60fcc15680e901e20abc06683db0545140611e8245058112462ab855304ba156a220c24d07be1b8451443df849a11021a9c355058e263211ec23d07f60fcc13b83de847b0d4c11e82af05650d4e11e82ad0bcd09ee32d827b0cbd0ace30f85e4847b0acc157823d03f60d4a202c0210dc908f620283fb047a0bea1a9c3530d76081439f43538412080c356423d847a0d4c24882090d561af435782d90a0a001435a449184ee1aec280808104950d4e13b80e901e2092406783530eaa1b743a486bb0e720934060862686a709dc07880e9019e0ab415882090d561ad4357824d0bee0d4c31343d7850a13da0d9ca370ae206e42b9419f833e06cc248819107da0f5a2f7c5f304ba17ba372c24d00ee09842608433096a1b92003c33b05b20f3417a83550a0e11e424280068dbf28b409b83328da3104437c41d3875a0a0c0e946b188320cc2254c0530951133e14184ce8197040414580ca89d70a1c275465987da035a325c2851351018e0318012899f02944bd84c9099d14b6052810504cd12a6084852c893712a40f4420f84fe0c3c10742c9850a0b22244c0170065118e37584890a1509ae208826a87b30ee41ec410b8216118a236c10508d9114e031802887cb1b7c083845312ee268c24d84e307ca0762324c42313d118de08789f28c4b01544df461d82160cba30cc107148d137e0ce82ed09bd185e14389d8831f10b406b418d831e063430ac3ef07af038c4ce41b387ee0fbc1eb81b283a710444e781d28a53292c3d3833d0fa1137e20d89ba894312844ea84e2897310ac31d43ab86ee064a1d4c3ab0752137a15bc415056d10c62188032866712e417841e183c208a4294420f8966124c0f7820f0665184e0dd89b48c07180c2834591835e06c407083ed1339149e50684d28a4306f432c44ff837a2762275c04709fd032608180a50191132e1d6841107a9016e1bb805a896f0ddc0c744b1815e06ba049c9e1012512961fb83da889309e437943fd80a60fd6084806a87c704244bc82b887bb104c02a830f05da262a1ebc0e113390d3e08781da868f0694090432b938e12c426540cb808e032a179c0470a4d0b6e03283e285930c1419742bb833a177a05ac0b5007d09ae0dc83d684d302dc2c9426387fe0fc41d142398e462592118c5910b2902ee212870680e702ec039808a800f06ac003814081a302940684215820a09f415c41ff82120aea0c1c3d3135a0caa07cc9891459039e52f84a6808300ec10a81fc806b09ac3b14009808200d4104800910a6214442782d501ce2134002824510ad039e01a8209047e2142004c0410412092412388f911ea23b416c800504862392002c24d05ba07741c483390472002400281eb094e10cc25284e709d6137c378834e808300d4104884b048e234a01ac03511aa082401a804100320b5411881e511a10106467823f11a500d60738019008208fc0c182d903fe00d407c88e2806b0b7416c81dd006a01dc19c82390f3e226c010811913f908e619c82dd05b209341c4822f096e12d421b8507130907fe47388ef00161e8a0c1c041047e091447988eb00161e9a020c209030623e412087a111da0104472418386920824040818281cf020410480e7047e090447c818387c2231c06a80bf079a160a073c0e704122394471824511d60b6447380f98712230c05f83cd000201841ab40e78306039c17980190412077c03b80f903fe008447788ed05aa0b7412288f311360ce408c80370a5107fe46880f9830608240ff8040801701dc0ef80190015010603b81df003208c4005c021049a03e416482c503d612ac0d4844900160214020802e8463234c12288d683ff060c00c82d9067203e40f288d481f3) (q (ReplayFast.packedGroup 6 0xe24435422f90d2077416e86a2845b13ec0d4c9a309161452041c3110291000e00a808308c2117c22683a5005e000c0244085845a20841178801010a091c3f58825103601e42fa84bd035214443bc4085845e2004149822d104220ac40d8779104a17d425a8507010a20bc125833d0a1508be1178423080a206a211c245105e0f3440b422f903608b44108405048e09143f5882f104a01dc16c8339049a08bc25a8507148510161168779080a021612487eb002e0212202c17704950cf61c6817b101908b6121823f04821fac415882f07960b643bc8017045a09040b98825105e20341d0838d09021842116c82f0fd615ec4004085848a090441586ef104a01dc1268779080a09e4143822d144e0212149c33b067a20bc12088208407108c10182928af701d419d8a148407080c103882a8abf01dc2e486ec88470a4c103823f048e1de441087eb104a206c205c077049a15ec22e85108527207c1048959048e207c104895910ea1f2c11f895512ae002c4a641f788460a4a02fc05f03ed02ce059865e83c70ad43334105820a1b7a0efc1e303bd024e0848092878702e42af43c193260f02100c3c304010a4e1dc829287d70714205836b07d50dd608081030a9905be0b78375101602fc430447180da116c358406b8212275c03541618f0a223444587ef02c2219c238887288fb0314228447185aa0054441844f826e19e20b0c2d5002a06540b08871108e06ac51782f508fa113c43982dd08e221ec11f888704121c2a159c2b3050a1812338c59b0c22066c2e1444191960f2c46343b1920a22f44488903088224021a1c6e5121a241c1e5890a82c305f40b98444814f0ec40b080a685f3204c40c88170ff60be43fa407b80f606241a180128b8b17340ce85c4813305ac04c41ef83de26f44d085f68c8b15d42e381b70ba119060618000888b111446088ff0f4e23340c0824711fa23cc1d088f907c204dc1c883d10c8111163d388ff02f6215c4668803088a0b5447e446f87a218aa222c0bf0012005c0008461113a012e01b897f089a13cc237804b03761112076c0ed049219c2035c67700d518fe08581d8894b0fbc252445194621144222423d861e0c44322409f847a027a1f9c33b00ea0fca22cc897093a1164259872500d507360e481cd09b5050617a81408c7b0d8c1ec4635808e15aa319c6390c7a18d4379863e85e323b44578963000e2582018c03109460bc2060c0c10fd21a1a060c86b102a030449e43f982b6176a1f8c63307e20fe41ed43bb8776108c1ed43998b6a0e62377c95d104208244af426d84da00f2370c7f7105e001c40046a7916e20b4444896d11f619f600c89a68cf30e442774273873609ca333c10b0ccd19de08586670bb10c8e1b483228c670f6c37086ee84f709ec14286328ccf04242a644678d4e15ca1e9c67708ce19e2093c40b07a5025609380948c6709ec13c86668c6315f4509858089370a8c12544678cee18cc143867c85cf03f417383bc86fb0a64511437186e20e8a1bdc00b123508ee1be825483c30a6411d41df83be0782049c419012508e60ee849a81e7065411c40df80aa037a075c0eb01e618c20b7c375018a030c3f2402782de009a09fc0371462119c09f437590b2241c06088048223044430d40d392de25c41ba80d281330b3c1bd80988c0b09e430246438d26190a179c28705e518a6495891f0712249a194c4130651169e307857f037a176a1bfc22305b60572066c5ab06fe16ba047c08f01990cbe1f3832e8ad3043c30d437f84ba169a150c42906fd03b615080d4819b03b407280cc840302dc37b82008abf18a402385690376157a329c4f70891018e02f80628c53194c31481bb0cf118c601f897488eb177430881bd0b010d5e176832c863b0bb44cc416d863a06bc23a8356804f05b40134069808e01a206cc30f01b1159e2b380470c611be60ce85808de30e341c8882e8ddf0edc1ed45bb8b761512375c0c50c551b9639a8931079e24a2371c7dd02661e322f9c363136617cc370c3f705cd08ee11d82708dbf04042ab46dd821204142a1439f8bfa182c12e8610836326bc1cf81b08d9f26bc0d8816d036a004c07580ed00511af614d84808be70edc4d945cf8d06162a2ddc54d033a156a192c5f30ba506ce0d985bb0bbe06dc2e7411f833616da012c11f004901961928065029d1ad635a876d026e04c43f946bb8ef604dc416461584aa185412b46b5901a1dc409a87f086af03b40a7435186ae0b0c1a8440188022042357c98304aa095c17287288cf71b2c094812b0136263a1e0ca4703b219a433d41f593a607d40d7435f86be0e6c1e040b5816a004a327c6630c861994379864e86b3175412e85dc81c703ac071407d87fe0d6203dc07b00f9033e0588299019d0be616e833b0d450bde17b82f88a0308f428046ad853a288a355c3e713bd1a1e41180bf10f90fb62cb86550c190e6e1fb83ed07351a0e2c481b90b3514b6341858c81c7038c06643bf84fa14b218ec3bf0d0d067e18e819e823f047408f4183881a060a34ec4131439001616b80048c3b0c3c30e45f78826266a180c413060107ee2fb8594825b07ec0fe82cd001a04b2349c19d0b5d17ce0ce85f28d17105433744498bae17142ec85a10892174a03ec07d01f51a1e0b781b08d0717440cb85b68ceb081c48a465f82da) (ReplayFast.packedGroup 6 0x21e04380e7094e29743a04079802a02c415382a90da61b2436c86cd01f201e416186c3089e05d4363407985560a9c03c80ef0d9103ee12480b081eb191c043869681731acc34080e70d5102c607a80b10d661aa405c86b8810f0aac154808681730aa415280b881cf0aac15482a50042039c0f340f581ea02c415487370eca1a6416b841f00021c6207ac0b105520a9408d80f501f60e2412f84c1098610cc2668647023e03f207dc2ab05521ccc34b802103ce129c26280fa823f082414640f585560aa408f84a7027603d4399413b85520a941c4864704be2994393411f85520a9421c84c50456097c1c4874482370b64154872b0e9e1a4420f80010e2103f611f872e81f71d3c15482a504c103d60f380210d2d02e61c482e30c8d02c639d869b05560aa401081e7094e131415282610eb101660ca8a510a5a0ddc51a4049823e17aa00dc01b02ae03f426d401b82ae043402c80f502a603b403380b901fa294407d86bb023606240b381770112035430d80b104ee006c09d87db116e25444448015023200dc0ee80490896070c03b823f12bd04ee0ad83ed05da087411083250c9e18740fd411b8962171408d81370f821e940d587928237251c38b88b681fb065431740f581da06543c580f501f7056c1f68a51060a0aec30840f5875612dc0bb80e280f7041c51f4019803201ea074c01905cd009600c802481bf006417b40c38032140205ec01901d1025600c82ac8117006407e4089803203ea03fc15f0692020401c4073820e0c3c02a84590c310186172809480af0a7406a404384b6095411f82430d8100e60008180805f1e04437886d05aa08bc42c813710d621a41c884ef002a1f9a00fc38b02c1006620180f504b601fc09d81cf03921a8451581cd0e2a1a2409a82310442087c0ae400986ea119a003c41b06b9000e00f84890712128c00c400184020004001802f05b2001c00b8009079a15ea017c003001208040038001005e1944413867d116100be004817302fa05ec353400382fa000c017800900020804459808b1051000e0178201000201d400380170112117c1d2845d090a10cc23c800902e605f40bd80030dc21fe440e81ab05ea00e438d86e7027a015c0b1400380ea005c044845d0866046c05f808b000622ac45c81dd00421c0c0e188ad008608fc1f088b501aa11ba017c201000e005c000807502fa022422e895303ba008445d8327106100260be8009129608040038017000201d408d8173126e0774010808908ba070c49b81dd115200dc17c4019826a0aba004c201000e000400489470ca22502004c201000e005c000807502e605f416c80090a2219442bd845d06da0f2c16584b50a1e08fc51280190bea08da004c2d9005e000419d8201000e005c03a811b001224cc0ee8021140a2292017c201000e000440a8651102d0066177893a801324cc16e893e800f0004100817d000e1f7c3e080090f2606ac0b28487097608fc3e787d50bea1f1a004c0070f8205f43ef82010fb2030c1e787c102fa1f7c000820100c21e4a003c001040205f40bd80070f860b6400487bd07961dcc3b5801907e5002600387bb047e1ee4000817d0f860cec3df8a330a0e12d42fa87b6800f00041008009079a0b64003802f0edd01860d581be805f006405f83f2801305f410080010efa022c3ca400182e605f422282010012000447d83090f490006030800902e605f42228201047e00043ce85290f3e1e6403b86ed049a180a000c009047e05cc0be844500c20f34100801703ca07a447186fd0df6233c1c4802106a2141c287843306da111c516871b00e60004017824f017a02fc06f41e982e605f4222855f040107962af88e680c300240b9817d088a080446588c90f2e0b6400b823f11860794462400982e605f422283e100c211040b988cb0bda00243fd406182e608040be844503d207ac0b9817d088a08041478061049623da147c17311e200243fe424b80121ffa0f5c17d07c205cc22281eb11ee0f342f641eb82e605f422283e1040205ec1e780c3067907a647a88fb0f4623bc00b82d901860f3c320845d08c2117c1b688d50866133427983a50a1e0084373850d06a200bc16382c503d207ac12e824b060e07bc147433d81aa18aa030c3cf07120d440308640861308fc16b801711d2079447841bf837e059201cc1ab00720502177c8c30f72194449c42cb928a25ac1e6896881d703ac12d898f07ee196a149c14f02b9092e1e682d906a508de49a8389126d022e03a8019017e28bc500808a840308bc0be817b02e621544378201111100c601080308257050c0954201908a06ac10087ed10de058411b888507c203541e786ea846f0b5c11b420190de215442281ab02c20b5c1008237847e21e44408747071208da100c86f10aa21140d587ed02c222141f080d5079e03141028621040221da117c17b049605f40b0822f02e61f8c00387e084970a4c08d824b02fa05ec0b0822f079a0b6400383550a0e142427384b5086e20fc41d884303ba17d41c482dd05de0b2c41e82ff047e03541f086eb10810a4e125817d02f60584117817300120f3416c884b03ba214c16e84f11069092e0be817b02c208bc1e682d902e60b1c19d87e300120c2427a84e706a2213c1c48852845f05ec41c817d02c205cc424886d06760b641178507144a)))) (q (q (ReplayFast.packedGroup 6 0x8404480c112ca1f544b3894f104e04dc00a82d7006103060ab807d000200841d08a510112055c03e800102a600841d0821d0442056c0608209040e16641f681fb064a1cf42688a410c8503060378775026e1662044c15700fa00040a98021074208740498a51011220a41c5806e8113055c110815b0412081c0fd82b709a2135c25784f9011219542fb83248113163c4f6858480fb0d8c0008157008209241b08241048a01f401080c101d501f60bc81570442270c1a4815b00fa272c0778231010a028c1e9847502e901f64c186730d5e136c1fb86cf02f90106124824501a9004601a826d03fa084c0208089001a004403e40e7848e0f8205ac385070e0e2c07340b3836202dc05987630169061e18282850d6d05f60d983b082f710541ca85b5057104ee1888413066104361078503143503de14383e281e713dc32740eb8ae61be42b540e980aa0c3c09d40e18afa172c0dd860a81930e842cc40af826e04d40c340a3833a0bb426f81d907d209d204fc09f01da028c2cd82850b29028e2cd827f013e02444fb8592813f15ac04f828b0b35027e04f85950ad60a043248592813f0a1c2b5409b8dae13244e24093942e03cc010408d800218ba045c413063900a604d8028810b106c0bd407d813e022a03cc1d1078101d60b381f480df0214416405b8c6a151202cc6ab138101160ab878309b5006e14289c8800f01142f380070036283c02c85d10bda13fc2ba401b808a179c003805b021a006c13b89f30565006e00d805b808a01642e885e70a9e016c29584f700fa14b200dc0590ba201142f3858d003613da02dc277144501660ab80450bce001c2f680590bd214ec29e854f00de05442d1809300ea281c4dc857514ae016a037c04500b2179c2f480070bda10342e383af00de15d45078a07014606ec26884d308da123c2748081035a115c000815f0dd101be52b85eb008a179c2a7810900b2001c2f481510b1a168c17683110d4a28f402dc1bf0d7d011602281950242001c2f6808d0aea174436b849709d206f4110854f00de01140ca80590bd2103402d834903560f542f283af016e171a037c079044201bc2a7407984ee044c528804480df001c2f6808d0aea09dc08985d10dae127425982830bca01140ca80590bd210a410c82bf06e2178407082cd137a07b41604045811a15d400385ed00f20e0c110854f015e01bc2f28283008901be03c8361000e17b40468575015e174436b849d096608842a780590bd20a4415f821901c217844de81ed04e5011600385ed0ba21b5c24b84e9093a11ac0de80590bd210342f2817d03120eb429080c90a32011403740af868e01e62f5808d0aea001c2f680590bd214ec29e82210432153c1a085e1061e015405785d1022609dc14885e5075a029419581f303e216341ee85f7005a140c27e84f9092612cc274807904ca084418085b70d96178c11381de815f0154187840d03821b5c3128a39132a137c03d849d092a0bac17482fd008a12cc10886e7087e0e9423983a906ce021a046c0590bd216340c785d11442088410c85eb14a2153c4f285e080fb001c2f681b9037a171c2ba80af02ce06ba003c36300fa0d7c52885d107c209dc00384f70bcd001e1f0827700fa0d7c52880590bd2174420d829f03ee0eec2ba85e50b8e191400380f7092a0204247851b007101f62c6815706c601642f4835f0bd6153c176842501da15d420983d907b60f842f283a704ee0a6c2f389f9077e18b418881ed0bc20b6c2d1405982b201642e8821f0bce27ac10f85e700fa1afc2e88993093a12cc10d85e102aa168c4f681ed070203aa03ec08d043e179c2e8899303960acc18c8427043e179c2e88993092a268c24e84b302b6153c10d85e102aa168c2c68a590e2627b42db811d03da01f407441cb893a13642e8821f0bce10740ad854f020e0ae20dfc2b3046608ec15981bf141d02f610f8159066e0cd43178a5100421afc1c080970d96086c0aa867b0c4e03ac4cf86cf017a072c0c08245023d072e12180910c8a0ec20e4c30508fd016e528805b0a5906ae08381aa838703142ba41bf877a1b120d5c41103ae132a0b5c75d060a1a7208cc0d50ed615d2034c32d08b601a207ac16b007101d60498a1e80431eb4491890f03ba008440488a1120a03d400a8119006e05fc0bc80fd117e28bc03a89fe81eb24944048987035603d448f8921124a0b5c3d68015120a11f445041ab924a091c11f80fd123219ac48241898ba217b40e985e482fb17442f684cf0bc905ee20b84110cfd05d63de8945026e241a0b9c20312d1059605b85fe82c7166c2cb83050b1904f619185c106de17ea09dc10908e104be1c48203142d01de03b80d502de0f841a1858280ef03f449787b51226249400b823f123a01dc38181cb095503f64328863025e08fc42f824501fa0582058c483016104be432886305aa1f943bf80150fca2184104885902de0f442288836823f05bc06a85748237043c50140fd8efe216c1a483a107120b5c42e80f101fa08ec12b86cb026a026c097883281fb0ccc38140fb883a103c3454003826a000a07cc109020215f207ac923123e082440440ef86b2176203cc07907d5039e03c84ec817301e421d40b180f21392043c4e100f303ec05880b9048201e4342868d0d1e298c07a407980f2021c3958a670e4d) (q (ReplayFast.packedGroup 6 0xf4c049821707be08240e1401d8832085426b84f912ee134424789a309ba029413e8109062213ac02980b90106051c1fe84a913c20d144fc801d05be0b540194003800604920f2c0030b2d077e0018212810b000c04241638006058a0e6c003042106d600185a682e7000c0fa4079800601e20aec00307d9056e00185e882b3000c4e54155800619a20a0c00303c904d6001815c8267000c217412f8006077a096c0030b59047e00186608233000c30640fb8006181a079c003039903260018622818b000c32640c1800617e205ec0030b7d02ce001857e8153000c32b409580061802046c0030a7d01f6001854080df000c2ed406b8006183a02dc0030cd9012e1b18038807b0edc2b8403b800608742ef40358006001c30583050c0d00a6001815a804b01841694003800202f410f8003005200d412283a1000600a401a8159004202cc122824700ee04bc01285dc806b02cc06089288053000c01484270746098c1d0846506e6025432d4029806a00ec09b809f043e086c2cc838f072216542c781cb056e015426884dd095e127c0aa815900d616142c5802914a61bd407682690d0500ee001820312a2256c02d804b006a091c11f88890816257a01ac0030e5a023410d821f02b201bc0aa839103d2136c0fd85990d9617bc321813300fa03ba001c21b0002000c0aa812d0ec600f40da815903da02f4046821f03ee088401a81e903f603ec15982b909a21374257849f0892294c2e7832513da1a4a01ac21f0006023405e81fd00761d8c01e81b502b2293c0a78221006a09dc51185fe806b00d405480f30c1102a600a81f706f2112427b81d90b5602a42f84035813e194c111402589ee1822001c159016e055400180bd011a087c012837d03f207a407581b3008e031440a4003817a02dc0ac837d0006242c0d98025884218f2001c37d02aa02dc0ac802500060a5c0d980050015000e1be821f011a005424081f9004206cc0628003001500961be821f011a055405b815903f200942408021019206cc118820902e9009601a826d066e0454012405180a201b2067c2450fb90326010811d0cf6079c06683e501dd031607781e7073e1b4406640b384ee03042038205122d00563d9801500421ea43d880b3018a0fec11f82450f0e1eac06487b4802b1dc400a87b081931abc07840c58ee2005407e80c5047e091401087ab0f6a0ac43d440c58ee20054059c7710f5e082408c4015848e1ebc010824904861ed43d583890672118c3c8400381920054123823f048a03f403b80210abe000c44940158042005400382090492090407e837b122100560648343002a0b540598135111e2254062820908a102ce1d0802105aa16641c480b30636031422888a281930014448811f026a0322002c2d5000a08fc1238245120603f4067890c823f20144838209023d029e04e81510cf501be3e48775040e1f52025c20300de05cc102895a80670bd401b8015006610c421f844308f211cc02580a7028108ae51d825282030bb434a875107d20e6206cc05501b100be140802e80e304040384227852a18da035c2b500d5088e04f8632844326ac2f9412f869204ba10ec3050bb50496092815c842f10043788504818f031c06d83e2803f007c07e40b9838e014c05c405b84062592014c02900b5084e014837e801300a4004421180520a4a035c02900d50806014863e83ef00a433b41e38052078a082c029020907d6014821683e700a41e141f18052159a0f5c0290db907a601485ba83cf00a4248410b8052042a0ccc02903310796014871e82bb00a40ae4115805204520efc0290ab10776014854a83af00a42a841d3805215820e7c0290ab907360148564839700a42a241c18052151a0dfc0290aad06c60148552835f00a42a441ab8052156a0c4c0290a8505f6014854c82b700a41114157805215520a9c0290ac5040e00581370009030620382090ce900163e080070ee6002c10487bd0f76091411f87b90f6e00143e1400f801e04a2054c49513461274259871313da04d40f682031259026e11280a8805f040c290809b037a081c4ee400b80160004484400b928e1efc49a8153127e00bc0038817001608240604153928e0654453817f1292205c12383df02ee251416888c8819f0f7c30f40c982fe0f7c06440c1927608fc4a2409782e200e203ec317094101c602389f480cf0cbc29340458cba19ba018c305000d00a603e800102ae0114038806700620874110815b00521afc4e5839f01de055c110809302a608f434f8897059207ea038c07d0111019e1af807100ce16640228031043a08840ad86bf139603b40ab89c301de025c44b81530479025e19281fb01d60a1c30e4067808a00c403e8001142d0116110804500ce025c36585950b1a027c0ab84db148902ce1c88628812f019c0228031044208c2022c07d008a022600083a0808b0114038c157005301f436581a709b6087403881530cf60e0404b8029016605c40c08243048e02441d883e1036501160038031043a08840ad806713960c141cf80ed02ae270c0778631008a18242f8830f09bd01160ab8617050e06dc27b80450b89019e0ab807d07420d7c0ca80070442056c033860f0c0e0f5c1fc406780fa0e841cd835f032a001c11083050bbe182c27b8277141e0acc1388243019d00c603e80670002) (ReplayFast.packedGroup 6 0x441af85cf008a16540f2859b139a15ac01f800702c6027c1eb8067032a0d241ce8a08807300c400880450b2a001c04f84f7005e136c2b581bd036e00e42cd4031808a1654008803113b10116022801d82a20072022c0110d7a166c00d81e5000e01141e285cf0ad6196450440458036041c2cd81e502c6001c04f8058803b0114011859500ae14c429781e5003602942c9801d01da15aa02bc1e5008a165401f8023062202d42cd404f81f2006a022c007003610b435e802303ca166c4f380d70ad5008e011858480570924073402380460d7c2d88007026a008c1a3801b025a16ac182803f030e0b24325828507d21354033848d0692068c2ce802b0ada0bcc4f180dd015d00ae09a8a57004716bc0038383008a008c066801b026a04b417685ab030e16c401f8057014a16a44dc84d1098e104c365809300b60d2405d84a50b3e026c12a40238046006c09a812d05da01142d581870b6200fc02b8a3d014a16a435b8303061a0c2c1f385330a6a00b4015841314aa03b42b6804701720344063804f1475015e13b827901420ee42d44045808a08642d24045825a006c09a80bd03de15b411385a88047008c09682ed008a16ac00d80e90b49008e09682ed00ae08343e280070fb60bfc181877904121f5c11f87cd0d5e1e2408b802305c208e419c80ce80af04b41768045070603343e940458d7a16c402b8069025a006c2b68045000d01a6176812c80af063c09a40418dc604dc0988898807f042400d403b8622268c27d813b0d62182201cc7830b11009e00881b9034e104401782010932123409a8039068609dc27b86090b9612c4013815f023a06142de4039805e00441a4810b02f205fc25880d504ee13dc3048639014602a2017c091032a03b426d80e300ae04cc09a801303260ffc04781cc802704d404880e30296000c009818b008200e2009c123076606440b48013015a00fc06f82d28023006c008802f021201a42ef800700e209ec037803b00ce0d2404440718022006c034802f000e177c142810906c201bc01d82c907ce25cc05b862f073606cc0d081e104b2024404b406986be00ba008c0110bb100be03780110b161774176802f0bb2006c2e9862d00d2001a017c0110bb2001c00885dd02aa01bc2c582ed03ee006c03489a90d6e278401785a080d30a1c142857301da177a017c01b000e00442ee815500de162c17681f7007600bc3658587034e0b6c07681ed0ae60a1c05c80470e0a036c40583e704ce2742017c03b00de0bfc18185390a6e006c00885dd02aa162c17681f701de175450f8a49005e29541b484d509ae0c3407680eb097e25dc14380b905e6011c02880dd009e00b411580c680b70bb44fc83e902f5011618280688023001c10c806f0d7a177c35e805b002201142c5830506ae140c03881d3041e054a038c05b0bae1af402d8011008a162c0f785d2808b19bc02286650cc6103408640118852016c03f8245026a086415e801100e101fe09a82bf01ca0864214805b063e01fc0fe8763029e0034061407f826a0d84038c31f05420e6c17d405b8daa01fc06486bd00b603cc10c811f00e2115423480cb016e031203fc6d500121af400d85df0ae6011c06c82190ba501361ad80f48063027c003402f83c6162c08085dc803700bc0e7801b0312044c0828087025e06fc4d484d709f2072c018817d06be06ac04580aa806300bc0e78113037e07441af80f6805f04bc0038113037e006c0438031078e0c1401782a30ebe0544026807e82271af40e7802f02a2044c0e0402f800e00c40ab801b031200bc0be40f782fa021c0f484f6810f00c40ab801b031209f414181bf0d7a073a03fc03102ae0eb400d812f0832062410a80d109a20894043836500fe06ac21581a5074501fe1b58369035e260c0d84031825e046c0e780f70382006c0c4807f037e044c0be81bd0061044e09783470356145c0e5808b045a06ba018c0310dfd01fe097811b039e006c0c481eb0226281c26984e908d213442478289075e06ec0d6861300fe115a07bc0f7039e046e14b8480822702dc0ee40f781ee06fc148812f01ee06fc00383050036062410c81d7061e044c0be8009037a270207bc01b031227340a8817c816b0b24003404d8622070200dc01b01da073a00dc01b14ae06ac0038125037e0a1409783050122046c02681510396070417681c7062202d40c1404d8036024408d8a570356001c09281bf050a04bc182804d0692049c07b8523035e144c1cb86cb0361046e1d683af02ae077414c811a81ef0dac0e28285025e0c1420c81270a3a021c18880ab82a20702026c0910036295c0d5810f000e04bc1828125037e106401c81cb05da05ac0f380e3014e08d40d7804d015605c2026c10f025e05440ea81c1009a265a00dc007024a06fc142812f060a05f407b801b09a613a413581dd01220d8401c8167035e13dc0cb81ca824b001c09786bd039e0c140928a21003504960978a570a2e05440d581af039607041768311035213ec194401b825e001c182840d01221ab407b851f025e0c140be81bf03ee03dc142801b09ba149c0dc849f0692077401c81670332264a07bc12f037e07dc32540bd80e2116c2fb40518056014205cc04701ed02961dc82970141024e0cd80bd035e27842ce4083833e00a200fc0fd02c2007c1c6887e8067))) (q (q (ReplayFast.packedGroup 5 0x40028009002a0602011c04f005a038200ac1690006000409080a700520c840318173002a126c041805f00490056190823f134a09bc292805f00c1002e01086bf0c620e7c4f381e6800b000c00081810022001421280bb07b60ed400583f0800b000400181210c5e0044002801d0d6a006400a8a4d01fa02fc00780330036013c016857c803300743c581030ce20f340204017803a1e2c33883050091003600a80fd0042293405f8630800b0004001812100220604002812b001a0b3c1728769001602dc4d2849a8027040c338840d00360c440e3847f09c60f2409e80b0801f003c07d40118062000e000862f0005003e0a180228017050c007400982860262003c1430cf500160a181288007000c0488001000600bc09a801d0286002406a800500ca0502002c0e301aa00bc01080ed026a001409181110266004a002c0510d5a009c1cf4003803a004400180eb09b6067402b81028007000400a8135003a004400180650d6a2934002817702da002a002c0fd017e006c2c080b313ca15da001c135003a001c0918075000605fc0bb8005001700ac0d940058002201444f800b121600141ef890d117a0b440ba4003826a0074003812300ea000c0a5814d028600240d986bd009a045401e80190095002600b800a800f04740008009003a0044003817f048e0d0c1f08045093211dc09c805507be1842003c0010042002409a801d028600440238079093211dc09c801700aa00440048079093a12b40ef800703da12041b1827700ee082c27b838903e101560da82ed08e9005e000801501fa005c402889f1216001417a816f02ea082409f40478036002435e8219010a0114023807b0932201406e8055091a11d450c85b880af06dc23a87830b99014e07d82ed0c11014611f8256808f006c00380470ae602cc0398576808b02140ec403f86860e7a01bc1db094a27ba016c41913e1008e0118119007204d2011c045082a0e0c01182b50036014c000802d02b219ec09a82b502b2006c0ad80b90166043c069823f0c2900b6000801b003a008c0298045011a01f420a8383007e07fc01084d509a2135c0ae8093097e144c4d189770d9601441fa806d018200b4098813706d21c4c0a4814507260c4c18a8037000e011c059834f00d60d341a5843d04720df421a825104520252022c045003a0bb40118311056a00fc51e84df04ee004436d847b02c9011601f802306220074176808b1492137c27d825d0022268c0d4802300360c44271811d007e28f413b80450b66288c240800b0ade06ec2e1404584ee027451184810af20a242fe4039834a18ba018c1510045007600e80390062) (ReplayFast.packedGroup 3 0x35408e80090002000c0028031024212e400782770c76102400e834f0622006c271847f007600d409b84a880130004001800500620484007811d0c760fbc20484b9069e010c01086bf003607241cf40058006002402e8001003a00141b180110c5e0484053800f0016040c00d800d8046283c07040098002000c090862f0022003c00283630482002400b861500150026007801d023a1abc009800a800b000c00880010c5e0484002800903b60f8401b80ff04ee047400e800f0622006c271802d00a600ea004c001030200140018167003a18bc0908009013a1ad4006878b020601041e6858303e602fc00f40098022)) (q (ReplayFast.packedGroup 2 0x634004802b003100260028001000e000c0908009084a0fc2004c033004202041238243067e24ac49389290c2a03c44884007803a000c00280010242004400580090206003c0bb8007048e00cc2c882f1001a079a005c02b000900260038021048e00fa002c003000a15a407180d50012114c0a04009800a) (ReplayFast.packedGroup 0 0x202440024001800600e400282490002000c003800502ee)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14383 : (runProg 6 (evenMask 217) (s14383,get4 s14383 0) p14383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6427 := (m.poolC false [24, 40] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h76 h82 h84 h86 h88 h94 h98 h102 h104 h106 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R u82 (R (R Z914 u66 66) u81 81) 82) u84 84) u114 114)
  have u26 := (R u90 Z1288 90)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u100 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102) u114 114)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u104 (R u100 (R u98 Z1845 98) 100) 104)
  have u116 := (R u104 (R u100 (R u98 Z1856 98) 100) 104)
  have u68 := (R u104 (R u100 (R u98 Z1857 98) 100) 104)
  have good : Claims4 f s14383 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6968 u70 70) u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1922 u97 97) u102 102),(R u127 Z3258 127),(R (R Z5048 u12 12) u76 76)⟩,⟨⟨Z459,(R (R Z7165 u108 108) u118 118),Z459,Z459⟩,Z2357,Z3542,(R (R Z5955 u68 68) u70 70)⟩,⟨⟨(R u15 Z760 15),(R (R Z7634 u94 94) u99 99),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2764,Z3830,(R Z6430 u108 108)⟩,⟨(R (R u90 Z1337 90) u94 94),(R u127 Z3063 127),(R (R Z4919 u12 12) u76 76),(R (R Z6737 u68 68) u94 94)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7024 u70 70) u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u104 (R u100 Z2074 100) 104),(R u127 Z3292 127),Z5137⟩,⟨⟨Z618,(R (R Z7429 u85 85) u108 108),Z618,Z618⟩,(R u106 Z2393 106),Z3620,(R Z6038 u70 70)⟩,⟨⟨Z941,(R (R Z7679 u108 108) u116 116),Z941,Z941⟩,(R u127 Z2849 127),Z3875,(R (R Z6514 u94 94) u108 108)⟩,⟨(R u90 Z1424 90),(R (R Z3121 u108 108) u116 116),(R (R Z4955 u12 12) u76 76),(R Z6814 u68 68)⟩⟩,⟨⟨⟨Z249,(R Z7078 u85 85),Z249,Z249⟩,(R u106 (R u98 Z2170 98) 106),Z3352,(R Z5312 u84 84)⟩,⟨⟨Z689,Z7577,Z689,Z689⟩,(R u49 Z2509 49),Z3725,(R Z6112 u85 85)⟩,⟨⟨(R Z1048 u22 22),(R (R (R Z7725 u94 94) u108 108) u118 118),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u113 Z2943 113),(R (R Z4111 u12 12) u76 76),(R Z6655 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u127 Z3164 127),(R (R Z4989 u12 12) u76 76),(R (R (R Z6837 u68 68) u94 94) u118 118)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z7114,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R (R Z2264 u12 12) u36 36) u42 42),Z3415,Z5729⟩,⟨⟨(R u79 Z742 79),Z7611,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u49 Z2610 49),Z3767,(R Z6234 u85 85)⟩,⟨⟨Z1254,(R (R Z7844 u108 108) u118 118),Z1254,Z1254⟩,(R u106 (R u90 Z3007 90) 106),Z4851,(R Z6696 u118 118)⟩,⟨Z1782,(R (R Z3228 u94 94) u118 118),(R (R (R Z5021 u12 12) u76 76) u102 102),(R (R Z6886 u70 70) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6977 u70 70) u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1944,Z3264,(R (R Z5052 u12 12) u76 76)⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R (R Z7170 u116 116) u118 118),(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,Z2364,Z3561,(R Z5982 u68 68)⟩,⟨⟨(R u15 Z767 15),(R (R Z7640 u94 94) u116 116),(R u15 Z767 15),(R u15 Z767 15)⟩,(R Z2778 u22 22),Z3843,(R Z6460 u99 99)⟩,⟨Z1381,Z3085,(R (R (R Z4925 u12 12) u76 76) u84 84),(R (R Z6776 u68 68) u116 116)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R (R Z7030 u70 70) u108 108),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,Z2096,(R u127 Z3296 127),(R Z5163 u102 102)⟩,⟨⟨(R u15 Z634 15),(R (R Z7443 u85 85) u94 94),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u63 (R u15 Z2420 15) 63),Z3649,(R (R Z6067 u70 70) u99 99)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z7683 u118 118),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,(R Z2880 u40 40),Z3881,(R Z6580 u99 99)⟩,⟨Z1447,(R u63 Z3125 63),(R (R Z4961 u12 12) u76 76),(R (R Z6820 u68 68) u99 99)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z7096 u94 94),(R Z268 u22 22),(R Z268 u22 22)⟩,(R u106 (R u98 Z2182 98) 106),Z3359,Z5607⟩,⟨⟨Z694,(R (R Z7585 u94 94) u116 116),Z694,Z694⟩,(R u49 Z2522 49),Z3735,(R Z6135 u99 99)⟩,⟨⟨(R Z1154 u24 24),(R (R Z7731 u94 94) u116 116),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2965,(R (R Z4738 u12 12) u76 76),(R Z6668 u118 118)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z3186,(R (R Z4996 u12 12) u76 76),(R (R Z6858 u68 68) u108 108)⟩⟩,⟨⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z7119 u94 94) u99 99),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z2326,Z3452,Z5747⟩,⟨⟨(R u79 Z746 79),(R Z7621 u118 118),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2652,Z3774,(R Z6286 u118 118)⟩,⟨⟨(R u90 Z1264 90),(R (R Z7849 u116 116) u118 118),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u63 Z3024 63),Z4903,(R Z6712 u118 118)⟩,⟨(R Z1788 u36 36),(R u63 Z3241 63),(R (R (R Z5026 u12 12) u76 76) u102 102),(R (R Z6896 u70 70) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6981 u70 70),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z2002 u40 40),(R u63 Z3268 63),(R (R Z5056 u12 12) u76 76)⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z7332 u94 94),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,(R u106 Z2375 106),Z3598,(R (R Z6011 u68 68) u108 108)⟩,⟨⟨(R u79 Z788 79),(R Z7656 u99 99),(R u79 Z788 79),(R u79 Z788 79)⟩,(R u63 Z2815 63),Z3854,(R Z6475 u108 108)⟩,⟨Z1390,Z3091,(R (R (R Z4931 u12 12) u76 76) u84 84),(R (R Z6781 u68 68) u85 85)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z7036 u70 70) u118 118),(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z2108 u42 42),Z3317,Z5188⟩,⟨⟨(R u79 Z648 79),(R (R (R Z7481 u85 85) u108 108) u118 118),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u127 (R u79 Z2446 79) 127),Z3682,(R (R Z6082 u70 70) u108 108)⟩,⟨⟨Z978,(R Z7687 u118 118),Z978,Z978⟩,(R (R Z2884 u24 24) u40 40),(R (R (R Z4055 u12 12) u76 76) u84 84),(R Z6588 u99 99)⟩,⟨(R (R Z1495 u85 85) u94 94),(R u63 Z3137 63),(R (R Z4965 u12 12) u76 76),(R (R Z6826 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u15 Z305 15),Z7103,(R u15 Z305 15),(R u15 Z305 15)⟩,Z2210,Z3380,Z5662⟩,⟨⟨(R Z720 u94 94),(R (R Z7600 u99 99) u108 108),(R Z720 u94 94),(R Z720 u94 94)⟩,(R u113 Z2534 113),Z3758,(R Z6150 u108 108)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R (R Z7794 u99 99) u116 116) u118 118),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,(R (R Z2988 u26 26) u42 42),(R (R Z4743 u12 12) u76 76),(R (R Z6680 u108 108) u116 116)⟩,⟨Z1606,Z3197,(R (R (R Z5003 u12 12) u76 76) u102 102),(R Z6873 u68 68)⟩⟩,⟨⟨⟨(R u104 (R u88 Z389 88) 104),(R Z7127 u94 94),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,Z2344,Z3464,(R Z5802 u102 102)⟩,⟨⟨(R u79 Z750 79),(R (R Z7625 u108 108) u118 118),(R u79 Z750 79),(R u79 Z750 79)⟩,(R Z2671 u36 36),Z3810,(R (R Z6332 u85 85) u108 108)⟩,⟨(R Z1287 u81 81),(R u127 Z3045 127),(R (R Z4909 u12 12) u76 76),(R (R Z6719 u68 68) u70 70)⟩,⟨Z1885,(R u127 Z3250 127),(R (R Z5032 u12 12) u76 76),(R Z6920 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6991 u70 70) u94 94),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u104 (R u100 Z2061 100) 104),(R u63 Z3272 63),Z5101⟩,⟨⟨(R u79 Z555 79),(R Z7396 u116 116),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u106 Z2381 106),Z3616,(R (R Z6023 u68 68) u118 118)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7673 u108 108),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u127 Z2834 127),Z3866,(R Z6487 u118 118)⟩,⟨Z1401,Z3096,(R (R (R Z4935 u12 12) u76 76) u84 84),(R (R Z6809 u68 68) u99 99)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z7071 u85 85) u94 94),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u106 Z2115 106),Z3324,(R Z5254 u84 84)⟩,⟨⟨Z671,(R (R Z7487 u85 85) u116 116),Z671,Z671⟩,(R Z2478 u40 40),Z3703,(R (R Z6091 u70 70) u116 116)⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R (R Z7718 u94 94) u108 108),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,(R u49 Z2920 49),(R (R Z4079 u12 12) u76 76),(R (R Z6596 u99 99) u118 118)⟩,⟨Z1504,(R u127 Z3153 127),(R (R Z4983 u12 12) u76 76),(R (R Z6833 u68 68) u94 94)⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z7107 u94 94),(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z2238 u108 108),Z3397,Z5704⟩,⟨⟨(R u15 Z728 15),Z7606,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u49 Z2546 49),Z3762,(R Z6159 u116 116)⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z7812 u116 116),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,(R u106 Z2994 106),(R (R Z4748 u12 12) u76 76),(R Z6687 u108 108)⟩,⟨(R Z1631 u24 24),(R Z3224 u118 118),(R (R Z5008 u12 12) u76 76),(R (R Z6879 u68 68) u118 118)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z7161 u118 118),(R u1 Z426 1),(R u1 Z426 1)⟩,Z2350,Z3517,(R Z5816 u102 102)⟩,⟨⟨(R u79 Z754 79),Z7629,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u113 Z2743 113),Z3823,(R Z6416 u99 99)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u127 Z3056 127),(R (R Z4915 u12 12) u76 76),(R (R (R Z6728 u68 68) u70 70) u116 116)⟩,⟨Z1917,(R u127 Z3254 127),(R (R Z5044 u12 12) u76 76),(R (R Z6945 u70 70) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6970 u70 70),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1932,(R u127 Z3259 127),(R (R Z5049 u12 12) u76 76)⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z7166 u108 108),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,Z2358,Z3543,(R (R Z5956 u68 68) u70 70)⟩,⟨⟨(R u15 Z761 15),(R Z7637 u94 94),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2765,Z3831,Z6436⟩,⟨Z1343,Z3071,(R (R Z4920 u12 12) u76 76),(R Z6744 u68 68)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7027 u70 70) u108 108),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u104 (R Z2080 u102 102) 104),(R u127 Z3293 127),Z5145⟩,⟨⟨(R u15 Z621 15),(R Z7433 u85 85),(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z2398 u102 102),Z3642,(R (R Z6044 u70 70) u85 85)⟩,⟨⟨Z960,(R (R Z7680 u108 108) u118 118),Z960,Z960⟩,(R u127 Z2850 127),Z3876,(R (R Z6524 u94 94) u116 116)⟩,⟨Z1427,(R (R Z3122 u108 108) u116 116),(R (R (R Z4957 u12 12) u76 76) u102 102),(R (R Z6815 u68 68) u116 116)⟩⟩,⟨⟨⟨Z251,(R (R Z7079 u85 85) u116 116),Z251,Z251⟩,(R u106 (R u98 Z2171 98) 106),Z3353,Z5462⟩,⟨⟨Z690,(R Z7582 u94 94),Z690,Z690⟩,(R u49 Z2511 49),Z3727,Z6119⟩,⟨⟨Z1129,(R (R Z7726 u94 94) u108 108),Z1129,Z1129⟩,(R u113 Z2953 113),(R (R Z4733 u12 12) u76 76),Z6660⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u127 Z3165 127),(R (R Z4990 u12 12) u76 76),(R (R Z6838 u68 68) u94 94)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R Z7115 u116 116),(R u79 Z344 79),(R u79 Z344 79)⟩,Z2295,Z3417,Z5730⟩,⟨⟨(R u79 Z743 79),(R Z7618 u108 108),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u113 Z2633 113),Z3769,Z6242⟩,⟨⟨(R Z1256 u26 26),(R Z7845 u108 108),(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u106 (R u90 Z3010 90) 106),Z4854,Z6700⟩,⟨Z1783,(R (R Z3229 u94 94) u118 118),(R (R (R Z5023 u12 12) u76 76) u102 102),(R Z6888 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6978 u70 70),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1946 u34 34) u40 40),(R u63 Z3265 63),(R (R Z5053 u12 12) u76 76)⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z7171 u116 116),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,Z2368,Z3572,(R (R Z5988 u68 68) u94 94)⟩,⟨⟨(R u15 Z768 15),(R (R Z7641 u94 94) u118 118),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u63 Z2808 63),Z3845,Z6470⟩,⟨Z1382,Z3086,(R (R (R Z4926 u12 12) u76 76) u84 84),(R (R Z6777 u68 68) u118 118)⟩⟩,⟨⟨⟨Z147,(R (R Z7031 u70 70) u116 116),Z147,Z147⟩,(R Z2104 u42 42),(R u127 Z3297 127),(R Z5164 u102 102)⟩,⟨⟨(R u79 Z645 79),(R (R Z7460 u85 85) u99 99),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u63 (R u15 Z2421 15) 63),Z3651,(R (R Z6068 u70 70) u99 99)⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z7684,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,(R Z2881 u24 24),Z3884,(R (R Z6583 u99 99) u108 108)⟩,⟨Z1452,(R u63 Z3126 63),(R (R Z4962 u12 12) u76 76),(R Z6823 u68 68)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z7098 u99 99),(R Z272 u22 22),(R Z272 u22 22)⟩,(R (R u106 Z2185 106) u108 108),Z3372,Z5652⟩,⟨⟨Z695,(R (R Z7586 u94 94) u118 118),Z695,Z695⟩,(R u49 Z2524 49),Z3739,(R Z6136 u99 99)⟩,⟨⟨(R u88 Z1161 88),(R (R Z7732 u94 94) u118 118),(R u88 Z1161 88),(R u88 Z1161 88)⟩,Z2966,(R (R Z4739 u12 12) u76 76),(R Z6674 u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3194,(R (R Z4998 u12 12) u76 76),(R (R Z6860 u68 68) u116 116)⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z7123 u94 94) u108 108),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,Z2329,Z3456,Z5749⟩,⟨⟨(R u79 Z747 79),Z7622,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2658,Z3793,Z6290⟩,⟨⟨(R u90 Z1265 90),(R Z7850 u116 116),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u63 Z3025 63),(R (R (R Z4904 u12 12) u76 76) u84 84),(R (R Z6713 u68 68) u70 70)⟩,⟨(R Z1789 u36 36),(R u63 Z3247 63),(R (R (R Z5027 u12 12) u76 76) u102 102),(R (R Z6898 u70 70) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R Z6983 u70 70) u94 94) u99 99),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u104 Z2006 104),(R u63 Z3269 63),(R Z5061 u84 84)⟩,⟨⟨(R u15 Z524 15),Z7337,(R u15 Z524 15),(R u15 Z524 15)⟩,Z2377,Z3613,(R (R Z6012 u68 68) u108 108)⟩,⟨⟨(R u79 Z794 79),(R Z7659 u99 99),(R u79 Z794 79),(R u79 Z794 79)⟩,(R u63 Z2821 63),Z3860,(R Z6476 u108 108)⟩,⟨Z1392,Z3092,(R (R (R Z4932 u12 12) u76 76) u84 84),(R (R (R Z6791 u68 68) u85 85) u118 118)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z7056,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u106 Z2110 106),Z3318,Z5192⟩,⟨⟨(R u79 Z656 79),(R (R Z7482 u85 85) u108 108),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u127 (R u79 Z2447 79) 127),Z3686,(R (R Z6083 u70 70) u108 108)⟩,⟨⟨Z979,(R (R (R Z7700 u94 94) u99 99) u108 108),Z979,Z979⟩,(R (R Z2885 u24 24) u40 40),(R (R Z4061 u12 12) u76 76),(R (R Z6591 u99 99) u116 116)⟩,⟨(R Z1496 u94 94),(R u63 Z3140 63),(R (R Z4979 u12 12) u76 76),(R (R Z6827 u68 68) u118 118)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z7104 u116 116),(R u15 Z308 15),(R u15 Z308 15)⟩,Z2212,Z3392,(R Z5678 u102 102)⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z7601 u99 99),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z3759,(R Z6151 u108 108)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R Z7796 u99 99) u118 118),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,(R (R Z2989 u26 26) u42 42),(R (R Z4745 u12 12) u76 76),(R (R Z6682 u108 108) u118 118)⟩,⟨(R Z1628 u24 24),Z3198,(R (R Z5004 u12 12) u76 76),(R (R (R Z6875 u68 68) u108 108) u116 116)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z7144 u99 99),(R u1 Z411 1),(R u1 Z411 1)⟩,Z2345,Z3467,(R Z5803 u102 102)⟩,⟨⟨(R u79 Z751 79),(R Z7626 u108 108),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2700,Z3813,(R Z6336 u85 85)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u127 Z3049 127),(R (R Z4910 u12 12) u76 76),(R (R (R Z6720 u68 68) u70 70) u94 94)⟩,⟨Z1886,(R u127 Z3251 127),(R (R Z5034 u12 12) u76 76),(R (R Z6929 u70 70) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R (R Z7006 u70 70) u99 99) u116 116),Z88,Z88⟩,(R u104 (R u100 Z2062 100) 104),(R u63 Z3273 63),Z5115⟩,⟨⟨(R u79 Z556 79),(R (R Z7418 u85 85) u108 108),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u106 Z2386 106),Z3617,(R Z6027 u68 68)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7674,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u127 Z2837 127),Z3868,Z6490⟩,⟨Z1403,(R (R Z3118 u108 108) u116 116),(R (R (R Z4936 u12 12) u76 76) u84 84),(R Z6810 u68 68)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7073 u85 85) u99 99),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u106 Z2116 106),Z3325,(R Z5257 u84 84)⟩,⟨⟨Z677,(R (R Z7488 u85 85) u118 118),Z677,Z677⟩,(R Z2479 u40 40),Z3704,(R (R Z6096 u70 70) u118 118)⟩,⟨⟨Z1037,(R (R Z7720 u94 94) u116 116),Z1037,Z1037⟩,(R u49 Z2921 49),(R (R (R Z4085 u12 12) u76 76) u102 102),(R Z6599 u99 99)⟩,⟨Z1510,(R u127 Z3154 127),(R (R Z4985 u12 12) u76 76),(R (R (R Z6834 u68 68) u94 94) u108 108)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z7109 u99 99),(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z2240 u99 99) u108 108),Z3399,(R Z5720 u102 102)⟩,⟨⟨(R u15 Z732 15),(R Z7607 u108 108),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2594,Z3763,(R Z6160 u116 116)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R (R Z7815 u116 116) u118 118),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,(R u90 Z2998 90),(R (R Z4749 u12 12) u76 76),(R Z6688 u108 108)⟩,⟨(R Z1655 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z5009 u12 12) u76 76),(R (R (R Z6881 u68 68) u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z446 65),Z7162,(R u65 Z446 65),(R u65 Z446 65)⟩,Z2351,Z3521,Z5869⟩,⟨⟨(R u79 Z755 79),(R (R Z7630 u116 116) u118 118),(R u79 Z755 79),(R u79 Z755 79)⟩,(R (R Z2750 u85 85) u118 118),Z3826,Z6425⟩,⟨(R u90 (R u82 Z1328 82) 90),(R u127 Z3057 127),(R (R Z4916 u12 12) u76 76),(R (R (R Z6729 u68 68) u70 70) u118 118)⟩,⟨(R (R Z1918 u97 97) u102 102),(R u127 Z3255 127),(R (R Z5045 u12 12) u76 76),(R (R Z6960 u70 70) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6971 u70 70) u94 94),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1933,(R u127 Z3260 127),(R (R Z5050 u12 12) u76 76)⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z7168 u118 118),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z2362,Z3553,(R Z5959 u68 68)⟩,⟨⟨(R u15 Z762 15),(R (R Z7638 u94 94) u108 108),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2767,Z3832,(R Z6444 u118 118)⟩,⟨Z1363,Z3075,(R (R (R Z4922 u12 12) u76 76) u84 84),(R Z6747 u68 68)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z7028 u70 70) u108 108) u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,Z2083,(R u127 Z3294 127),Z5147⟩,⟨⟨(R u15 Z622 15),(R (R (R Z7439 u85 85) u94 94) u108 108),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u63 (R u15 Z2411 15) 63),Z3644,(R Z6052 u70 70)⟩,⟨⟨Z961,(R Z7681 u108 108),Z961,Z961⟩,(R u127 Z2852 127),Z3879,(R (R Z6528 u94 94) u118 118)⟩,⟨(R u90 Z1433 90),(R (R Z3123 u108 108) u116 116),(R (R Z4958 u12 12) u76 76),(R (R Z6816 u68 68) u118 118)⟩⟩,⟨⟨⟨Z258,(R (R Z7080 u85 85) u118 118),Z258,Z258⟩,(R u106 (R u98 Z2179 98) 106),Z3355,Z5486⟩,⟨⟨Z691,(R (R Z7583 u94 94) u108 108),Z691,Z691⟩,(R u49 Z2515 49),Z3729,Z6122⟩,⟨⟨(R Z1150 u24 24),(R (R Z7727 u94 94) u116 116),(R Z1150 u24 24),(R Z1150 u24 24)⟩,(R u113 Z2956 113),(R (R (R Z4734 u12 12) u76 76) u84 84),(R Z6663 u116 116)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u127 Z3166 127),(R (R Z4991 u12 12) u76 76),(R (R (R Z6853 u68 68) u99 99) u116 116)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z7116 u118 118),(R u79 Z346 79),(R u79 Z346 79)⟩,Z2318,Z3418,Z5745⟩,⟨⟨(R u79 Z744 79),Z7619,(R u79 Z744 79),(R u79 Z744 79)⟩,(R u113 Z2635 113),Z3771,Z6246⟩,⟨⟨(R Z1260 u26 26),(R (R (R Z7846 u108 108) u116 116) u118 118),(R Z1260 u26 26),(R Z1260 u26 26)⟩,Z3018,Z4856,(R (R Z6703 u116 116) u118 118)⟩,⟨(R Z1786 u36 36),(R u63 Z3234 63),(R (R (R Z5024 u12 12) u76 76) u102 102),(R Z6889 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6979 u70 70) u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1977,(R u63 Z3266 63),(R (R Z5054 u12 12) u76 76)⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),(R Z7172 u118 118),(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,(R Z2369 u42 42),Z3575,(R (R Z5995 u68 68) u99 99)⟩,⟨⟨(R u79 Z786 79),(R Z7642 u94 94),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u63 Z2811 63),Z3847,Z6472⟩,⟨Z1388,Z3087,(R (R (R (R Z4928 u12 12) u76 76) u84 84) u102 102),(R Z6778 u68 68)⟩⟩,⟨⟨⟨Z153,(R (R (R Z7034 u70 70) u116 116) u118 118),Z153,Z153⟩,(R Z2105 u42 42),(R u127 Z3300 127),Z5178⟩,⟨⟨(R u79 Z646 79),(R Z7478 u85 85),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u127 (R u79 Z2437 79) 127),Z3677,(R Z6072 u70 70)⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z7685 u116 116) u118 118),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,(R (R Z2882 u24 24) u40 40),Z3886,(R (R Z6584 u99 99) u108 108)⟩,⟨Z1470,(R u63 Z3127 63),(R (R Z4963 u12 12) u76 76),(R (R Z6824 u68 68) u108 108)⟩⟩,⟨⟨⟨Z300,Z7101,Z300,Z300⟩,Z2191,Z3375,Z5660⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z7587 u94 94),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,(R u113 Z2530 113),Z3745,Z6147⟩,⟨⟨(R u88 Z1162 88),(R (R Z7773 u99 99) u116 116),(R u88 Z1162 88),(R u88 Z1162 88)⟩,Z2976,(R (R Z4740 u12 12) u76 76),(R Z6676 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3195,(R (R Z5000 u12 12) u76 76),(R (R Z6871 u68 68) u116 116)⟩⟩,⟨⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z7125 u94 94) u116 116),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,Z2330,Z3458,Z5751⟩,⟨⟨(R u79 Z748 79),(R Z7623 u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2665,Z3794,(R Z6302 u85 85)⟩,⟨⟨(R u90 Z1267 90),(R (R Z7852 u116 116) u118 118),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u63 Z3031 63),(R (R Z4906 u12 12) u76 76),(R (R Z6715 u68 68) u70 70)⟩,⟨Z1871,(R u127 Z3248 127),(R (R (R Z5028 u12 12) u76 76) u102 102),(R (R Z6899 u70 70) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z6987 u70 70) u94 94) u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u104 Z2007 104),(R u63 Z3270 63),(R Z5072 u84 84)⟩,⟨⟨(R u79 Z550 79),Z7339,(R u79 Z550 79),(R u79 Z550 79)⟩,Z2378,Z3614,(R Z6016 u68 68)⟩,⟨⟨(R Z810 u76 76),Z7663,(R Z810 u76 76),(R Z810 u76 76)⟩,(R u63 Z2824 63),Z3861,(R Z6482 u116 116)⟩,⟨Z1394,Z3093,(R (R (R Z4933 u12 12) u76 76) u84 84),(R (R Z6792 u68 68) u85 85)⟩⟩,⟨⟨⟨Z194,(R Z7069 u85 85),Z194,Z194⟩,(R u106 Z2112 106),Z3319,(R Z5218 u84 84)⟩,⟨⟨(R u79 Z658 79),(R Z7485 u85 85),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2454,Z3697,(R (R Z6084 u70 70) u108 108)⟩,⟨⟨Z980,(R (R (R Z7702 u94 94) u99 99) u116 116),Z980,Z980⟩,(R u104 (R u88 Z2895 88) 104),(R (R Z4063 u12 12) u76 76),(R (R Z6592 u99 99) u116 116)⟩,⟨(R (R Z1497 u85 85) u94 94),(R u127 Z3151 127),(R (R Z4980 u12 12) u76 76),(R Z6828 u68 68)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z7105 u118 118),(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z2236 u99 99) u108 108),Z3393,Z5701⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z7602 u99 99) u116 116),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,(R u49 Z2542 49),Z3760,(R Z6152 u108 108)⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z7805 u116 116),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,(R (R Z2990 u26 26) u42 42),(R (R Z4746 u12 12) u76 76),(R (R Z6684 u108 108) u118 118)⟩,⟨Z1629,Z3200,(R (R Z5006 u12 12) u76 76),(R (R (R Z6876 u68 68) u108 108) u118 118)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z7149 u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,Z2347,Z3501,(R Z5805 u102 102)⟩,⟨⟨(R u79 Z752 79),(R Z7627 u116 116),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u49 Z2707 49),Z3814,(R (R Z6344 u85 85) u118 118)⟩,⟨(R u90 Z1318 90),(R u127 Z3050 127),(R (R (R Z4912 u12 12) u76 76) u102 102),(R (R (R Z6726 u68 68) u70 70) u108 108)⟩,⟨Z1911,(R u127 Z3252 127),(R (R Z5042 u12 12) u76 76),(R (R (R Z6935 u70 70) u85 85) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R Z7008 u70 70) u99 99),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u104 (R u100 Z2063 100) 104),(R u63 Z3274 63),Z5126⟩,⟨⟨(R u79 Z557 79),(R Z7422 u85 85),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u106 Z2387 106),Z3618,(R Z6028 u68 68)⟩,⟨⟨Z917,Z7677,Z917,Z917⟩,(R u127 Z2846 127),Z3873,Z6492⟩,⟨Z1412,(R Z3119 u116 116),(R (R Z4953 u12 12) u76 76),(R Z6812 u68 68)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7076 u85 85),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z2135 u97 97),Z3327,(R Z5288 u84 84)⟩,⟨⟨Z683,(R Z7567 u94 94),Z683,Z683⟩,(R u104 Z2495 104),Z3706,(R Z6100 u70 70)⟩,⟨⟨(R Z1045 u22 22),(R (R Z7723 u94 94) u108 108),(R Z1045 u22 22),(R Z1045 u22 22)⟩,(R u49 Z2932 49),(R (R (R Z4087 u12 12) u76 76) u102 102),(R Z6600 u99 99)⟩,⟨Z1516,(R u127 Z3162 127),(R (R Z4987 u12 12) u76 76),(R (R Z6835 u68 68) u94 94)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z7112,(R u79 Z340 79),(R u79 Z340 79)⟩,Z2248,Z3412,(R Z5723 u102 102)⟩,⟨⟨(R u15 Z735 15),Z7608,(R u15 Z735 15),(R u15 Z735 15)⟩,(R u49 Z2597 49),Z3764,(R Z6164 u118 118)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z7837 u116 116),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,(R u106 Z3003 106),(R (R Z4750 u12 12) u76 76),(R Z6692 u116 116)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z3226 u94 94),(R (R Z5010 u12 12) u76 76),(R (R Z6882 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z7163 u108 108),(R u65 Z449 65),(R u65 Z449 65)⟩,Z2352,Z3524,Z5871⟩,⟨⟨(R u79 Z757 79),(R Z7631 u116 116),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2755,Z3827,Z6427⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u127 Z3061 127),(R (R Z4917 u12 12) u76 76),(R (R Z6730 u68 68) u70 70)⟩,⟨(R (R Z1919 u97 97) u102 102),(R u127 Z3256 127),(R (R Z5046 u12 12) u76 76),(R (R Z6966 u70 70) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6974 u70 70),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1934,(R u127 Z3263 127),(R (R Z5051 u12 12) u76 76)⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),Z7169,(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,Z2363,Z3560,(R Z5960 u68 68)⟩,⟨⟨(R u15 Z766 15),(R Z7639 u94 94),(R u15 Z766 15),(R u15 Z766 15)⟩,(R Z2775 u22 22),Z3842,(R Z6458 u99 99)⟩,⟨Z1366,Z3084,(R (R (R Z4924 u12 12) u76 76) u84 84),(R Z6767 u68 68)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u65 Z128 65),(R u65 Z128 65)⟩,Z2095,(R u127 Z3295 127),(R Z5159 u102 102)⟩,⟨⟨(R u15 Z630 15),(R (R (R Z7441 u85 85) u94 94) u116 116),(R u15 Z630 15),(R u15 Z630 15)⟩,(R u63 (R u15 Z2417 15) 63),Z3647,(R (R Z6060 u70 70) u94 94)⟩,⟨⟨Z963,(R Z7682 u116 116),Z963,Z963⟩,Z2859,Z3880,(R Z6579 u99 99)⟩,⟨(R (R Z1445 u76 76) u84 84),Z3124,(R (R Z4960 u12 12) u76 76),(R Z6817 u68 68)⟩⟩,⟨⟨⟨Z262,(R Z7081 u85 85),Z262,Z262⟩,(R u106 (R u98 Z2180 98) 106),Z3357,Z5597⟩,⟨⟨Z693,(R Z7584 u94 94),Z693,Z693⟩,(R u49 Z2518 49),Z3733,Z6123⟩,⟨⟨(R Z1153 u24 24),(R (R (R Z7730 u94 94) u116 116) u118 118),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2958 113),(R (R Z4736 u12 12) u76 76),(R Z6664 u116 116)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3177,(R (R (R Z4993 u12 12) u76 76) u102 102),(R (R (R Z6854 u68 68) u99 99) u118 118)⟩⟩,⟨⟨⟨Z353,Z7117,Z353,Z353⟩,Z2319,Z3420,Z5746⟩,⟨⟨(R u79 Z745 79),(R Z7620 u116 116),(R u79 Z745 79),(R u79 Z745 79)⟩,(R (R Z2645 u99 99) u116 116),Z3773,(R Z6250 u94 94)⟩,⟨⟨(R u90 Z1262 90),(R (R Z7848 u108 108) u118 118),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u63 Z3019 63),Z4899,(R Z6708 u116 116)⟩,⟨(R Z1787 u36 36),(R u63 Z3238 63),(R (R (R Z5025 u12 12) u76 76) u102 102),(R (R Z6890 u70 70) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6980 u70 70) u118 118),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z2001 u40 40),(R u63 Z3267 63),(R (R Z5055 u12 12) u76 76)⟩,⟨⟨(R u90 Z491 90),(R Z7295 u85 85),(R u90 Z491 90),(R u90 Z491 90)⟩,(R Z2371 u42 42),Z3589,(R Z6007 u68 68)⟩,⟨⟨(R u79 Z787 79),(R (R Z7655 u99 99) u108 108),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u63 Z2814 63),Z3848,(R Z6474 u108 108)⟩,⟨Z1389,Z3089,(R (R (R Z4929 u12 12) u76 76) u84 84),(R (R Z6780 u68 68) u85 85)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z7035 u70 70) u116 116),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R Z2107 u42 42),Z3316,Z5179⟩,⟨⟨(R u79 Z647 79),(R (R Z7479 u85 85) u108 108),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u127 (R u79 Z2443 79) 127),Z3680,(R Z6080 u70 70)⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z7686 u116 116),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R (R Z2883 u24 24) u40 40),(R (R (R Z4053 u12 12) u76 76) u84 84),(R Z6587 u99 99)⟩,⟨(R (R Z1494 u85 85) u94 94),(R u63 Z3128 63),(R (R Z4964 u12 12) u76 76),(R Z6825 u68 68)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z7102 u108 108),(R u15 Z302 15),(R u15 Z302 15)⟩,Z2198,Z3378,Z5661⟩,⟨⟨(R Z719 u70 70),(R Z7599 u99 99),(R Z719 u70 70),(R Z719 u70 70)⟩,(R u113 Z2531 113),Z3756,Z6148⟩,⟨⟨(R Z1181 u85 85),(R (R (R Z7789 u99 99) u108 108) u118 118),(R Z1181 u85 85),(R Z1181 u85 85)⟩,(R Z2986 u42 42),(R (R (R Z4742 u12 12) u76 76) u102 102),(R (R Z6679 u108 108) u116 116)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3196,(R (R Z5001 u12 12) u76 76),(R (R Z6872 u68 68) u118 118)⟩⟩,⟨⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z7126 u94 94) u118 118),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,Z2339,Z3460,Z5752⟩,⟨⟨(R u79 Z749 79),(R (R Z7624 u108 108) u116 116),(R u79 Z749 79),(R u79 Z749 79)⟩,(R Z2668 u36 36),Z3799,(R (R Z6330 u85 85) u108 108)⟩,⟨(R u90 Z1268 90),(R u63 Z3037 63),(R (R Z4908 u12 12) u76 76),(R (R (R Z6716 u68 68) u70 70) u85 85)⟩,⟨Z1873,(R u127 Z3249 127),(R (R Z5030 u12 12) u76 76),(R Z6900 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z6989 u70 70) u94 94) u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z2029 u99 99),(R u63 Z3271 63),Z5090⟩,⟨⟨(R u79 Z551 79),(R (R Z7395 u116 116) u118 118),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u106 Z2380 106),Z3615,(R (R Z6019 u68 68) u116 116)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7665 u118 118),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u63 Z2826 63),Z3864,(R Z6484 u116 116)⟩,⟨Z1399,Z3094,(R (R (R Z4934 u12 12) u76 76) u84 84),(R (R Z6807 u68 68) u94 94)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7070 u85 85),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u106 Z2113 106),Z3320,(R Z5246 u84 84)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z7486 u85 85) u116 116) u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z2475 u40 40),Z3699,(R Z6088 u70 70)⟩,⟨⟨Z990,(R (R Z7704 u94 94) u99 99),Z990,Z990⟩,(R u104 (R u88 Z2905 88) 104),(R (R Z4077 u12 12) u76 76),(R (R Z6595 u99 99) u118 118)⟩,⟨Z1503,(R u127 Z3152 127),(R (R (R Z4982 u12 12) u76 76) u102 102),(R (R (R Z6830 u68 68) u94 94) u99 99)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z7106,(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R Z2237 u99 99) u108 108),Z3395,Z5702⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z7604 u99 99),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,(R u49 Z2543 49),Z3761,Z6156⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R (R Z7809 u108 108) u116 116),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,(R (R Z2991 u26 26) u42 42),(R (R Z4747 u12 12) u76 76),(R Z6686 u108 108)⟩,⟨(R Z1630 u24 24),Z3201,(R (R Z5007 u12 12) u76 76),(R (R Z6878 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z7150 u118 118),(R u1 Z415 1),(R u1 Z415 1)⟩,Z2348,Z3510,(R Z5812 u102 102)⟩,⟨⟨(R u79 Z753 79),(R Z7628 u118 118),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u113 Z2738 113),Z3817,Z6402⟩,⟨(R u90 (R u82 Z1322 82) 90),(R u127 Z3051 127),(R (R Z4913 u12 12) u76 76),(R (R Z6727 u68 68) u70 70)⟩,⟨Z1912,(R u127 Z3253 127),(R (R Z5043 u12 12) u76 76),(R (R (R Z6943 u70 70) u85 85) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z7013 u70 70) u116 116),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u104 (R u100 Z2073 100) 104),(R u127 Z3291 127),Z5127⟩,⟨⟨(R Z562 u76 76),(R (R Z7423 u85 85) u94 94),(R Z562 u76 76),(R Z562 u76 76)⟩,Z2390,Z3619,(R Z6032 u70 70)⟩,⟨⟨Z922,(R Z7678 u108 108),Z922,Z922⟩,(R u127 Z2847 127),Z3874,(R Z6512 u94 94)⟩,⟨(R u90 Z1421 90),(R Z3120 u108 108),(R (R Z4954 u12 12) u76 76),(R (R Z6813 u68 68) u108 108)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z7077 u85 85) u108 108),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,(R u106 (R u98 Z2167 98) 106),Z3351,(R Z5303 u84 84)⟩,⟨⟨Z688,(R Z7573 u108 108),Z688,Z688⟩,(R Z2503 u108 108),Z3719,Z6106⟩,⟨⟨(R Z1046 u22 22),(R (R (R Z7724 u94 94) u108 108) u116 116),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u113 Z2940 113),(R (R Z4109 u12 12) u76 76),(R Z6624 u118 118)⟩,⟨(R (R Z1525 u22 22) u26 26),(R u127 Z3163 127),(R (R Z4988 u12 12) u76 76),(R (R (R Z6836 u68 68) u94 94) u116 116)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z7113 u108 108),(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R Z2263 u36 36) u42 42),Z3413,(R Z5724 u102 102)⟩,⟨⟨(R u15 Z741 15),(R Z7609 u116 116),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u49 Z2598 49),Z3765,Z6168⟩,⟨⟨Z1235,(R (R Z7840 u116 116) u118 118),Z1235,Z1235⟩,(R u90 Z3004 90),Z4847,(R Z6693 u118 118)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z3227 u94 94) u118 118),(R (R Z5011 u12 12) u76 76),(R (R Z6883 u68 68) u118 118)⟩⟩,⟨⟨⟨(R u65 Z452 65),(R (R Z7164 u108 108) u116 116),(R u65 Z452 65),(R u65 Z452 65)⟩,Z2356,Z3536,Z5872⟩,⟨⟨Z758,(R Z7632 u118 118),Z758,Z758⟩,Z2756,Z3829,Z6428⟩,⟨(R u90 (R u82 Z1334 82) 90),(R u127 Z3062 127),(R (R Z4918 u12 12) u76 76),(R Z6736 u68 68)⟩,⟨(R (R Z1920 u97 97) u102 102),(R u127 Z3257 127),(R (R Z5047 u12 12) u76 76),(R Z6967 u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14383 ok14383)
