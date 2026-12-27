import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s19078 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1008926169741606928) (lf 90119) (lf 90119)) (node (lf 65424633258023) (lf 1004411578487455764) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852564549) (lf 7748434233061047418900) (lf 7852564549) (lf 7852564549)) (lf 3162439)) (node (node (lf 15944059559941) (lf 123151745187868) (lf 15944059559941) (lf 15944059559941)) (node (lf 99739700883462732043010058) (lf 909834883244310596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200723052) (lf 107759387836452) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3187075)) (node (node (lf 7896026202252887867526) (lf 123151745187886) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 6241853509) (lf 666607514057605128) (lf 6241853509) (lf 6241853509)) (node (lf 1121531563521933528) (lf 8560235103986494619698) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 117660831105064)) (node (node (lf 1368227) (lf 9150512914241415659596) (lf 1368227) (lf 1368227)) (node (lf 9224371956382669815962) (lf 81367618715660) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326221) (lf 9003002010946742485066) (lf 3326221) (lf 3326221)) (lf 981897981551394894))) (node (node (node (lf 872488965) (lf 83570400231448) (lf 872488965) (lf 872488965)) (node (lf 66524279119913) (lf 111057050353700) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577798375) (lf 882786898073387028) (lf 16577798375) (lf 16577798375)) (lf 3195219)) (node (node (lf 1224996691971784712) (lf 113258019799068) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 42336231399437) (lf 1004421477447696454) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315699) (lf 801731996895559718) (lf 16846315699) (lf 16846315699)) (lf 107212584452112)) (node (node (lf 84122707067016) (lf 123152819290158) (lf 84122707067016) (lf 84122707067016)) (node (lf 119311441748167) (lf 1098953083654012936) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329366109) (lf 1098986069003108408) (lf 68727329366109) (lf 68727329366109)) (lf 112163272884270)) (node (node (lf 31338833174565) (lf 113258020077646) (lf 31338833174565) (lf 31338833174565)) (node (lf 8389369885) (lf 91263223513100) (lf 8389369885) (lf 8389369885)) (lf 3359007) (lf 123158389555296))) (node (node (node (lf 4764852231) (lf 7896125281440327368728) (lf 4764852231) (lf 4764852231)) (node (lf 1663171) (lf 91266713640998) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004648) (lf 1098959680724369428) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3473761)) (node (node (lf 14161240211) (lf 113254932578344) (lf 14161240211) (lf 14161240211)) (node (lf 12322920488879339913230) (lf 990907373118521426) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443654372) (lf 972868786225610790) (lf 16443654372) (lf 16443654372)) (lf 107212584632344)) (node (node (lf 85837127537679366701088780) (lf 112158508154932) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 66526426882073) (lf 8117369107938839773192) (lf 66526426882073) (lf 66526426882073)) (node (lf 115457138689183988937637950) (lf 1098999263142838328) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 123158389325876)) (node (node (lf 11142328850567594819598) (lf 990866691188293640) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1843297) (lf 990902974870536204) (lf 1843297) (lf 1843297)) (lf 3162411) (lf 100059182333968))) (node (node (node (lf 22541666230281) (lf 119852807553052) (lf 22541666230281) (lf 22541666230281)) (node (lf 1777863) (lf 122607492759602) (lf 1777863) (lf 1777863)) (node (lf 13429788193594314408012) (lf 945853783786012708) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3342701)) (node (node (lf 1237015) (lf 1008918473160097832) (lf 1237015) (lf 1237015)) (node (lf 102158438020456222074355730) (lf 120953527591004) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 7748515314347014651954) (lf 16577781943) (lf 16577781943)) (lf 13086605340)) (node (node (lf 1269903) (lf 918834387058524214) (lf 1269903) (lf 1269903)) (node (lf 1117015867454570648) (lf 9002893888271801679880) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3252619) (lf 9002956971651933814852) (lf 3252619) (lf 3252619)) (lf 1116992774085738550)) (node (node (lf 64325255864371) (lf 120952655151116) (lf 64325255864371) (lf 64325255864371)) (node (lf 1925351) (lf 972858889278357524) (lf 1925351) (lf 1925351)) (lf 3506487) (lf 8321875984)))) (node (node (node (node (lf 1204357) (lf 83565970948120) (lf 1204357) (lf 1204357)) (node (lf 135801968418983) (lf 972858889748545556) (lf 135801968418983) (lf 135801968418983)) (node (lf 15638241477) (lf 891794094777892884) (lf 15638241477) (lf 15638241477)) (lf 3293511)) (node (node (lf 9887797112474035109892) (lf 918834384642424860) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 120410416455883) (lf 990899676537126980) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255348851) (lf 111057922768932) (lf 8255348851) (lf 8255348851)) (lf 3416479)) (node (node (lf 48929945346057) (lf 100063074762798) (lf 48929945346057) (lf 48929945346057)) (node (lf 5973254165) (lf 7748299118475156291592) (lf 5973254165) (lf 5973254165)) (node (lf 136905574121688) (lf 9002983983354093436978) (lf 136905574121688) (lf 136905574121688)) (lf 13087146024)) (node (node (lf 88255274414891845003001860) (lf 8265123241897275113548) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6241869901) (lf 1044916484389896204) (lf 6241869901) (lf 6241869901)) (node (lf 3490065) (lf 990907373990936658) (lf 3490065) (lf 3490065)) (lf 1117005970372755534))) (node (node (node (lf 1409392645) (lf 927825091356901400) (lf 1409392645) (lf 1409392645)) (node (lf 11585104751532957909018) (lf 122610042732580) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16577781959) (lf 8117459186528457113620) (lf 16577781959) (lf 16577781959)) (lf 3424599)) (node (node (lf 3422724115) (lf 123152819290140) (lf 3422724115) (lf 3422724115)) (node (lf 59929625468997) (lf 108858899685446) (lf 59929625468997) (lf 59929625468997)) (node (lf 8121131123) (lf 882796790993584166) (lf 8121131123) (lf 8121131123)) (lf 13086605328)) (node (node (lf 118757524668552) (lf 8322416686) (lf 118757524668552) (lf 118757524668552)) (node (lf 135804116164759) (lf 7231871349203642138632) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020088513050675347548) (lf 111057922768952) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 123158389325870)) (node (node (lf 57728185999399) (lf 1008926171620704346) (lf 57728185999399) (lf 57728185999399)) (node (lf 15034196186) (lf 107756703383564) (lf 15034196186) (lf 15034196186)) (lf 3490079) (lf 83564762955792))) (node (node (node (lf 10134560903) (lf 918817895189413912) (lf 10134560903) (lf 10134560903)) (node (lf 1026932878448541828) (lf 122608700391466) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925227) (lf 882796790993436708) (lf 1925227) (lf 1925227)) (lf 3162467)) (node (node (lf 1946329107) (lf 8321925160) (lf 1946329107) (lf 1946329107)) (node (lf 16040714383) (lf 115455969452114) (lf 16040714383) (lf 16040714383)) (node (lf 8121147479) (lf 882803388063301674) (lf 8121147479) (lf 8121147479)) (lf 918841536568459288)) (node (node (lf 10478164982626875768844) (lf 1008923970718318644) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 66526963769369) (lf 909801896486043656) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023647) (lf 7453376426261984362564) (lf 2023647) (lf 2023647)) (lf 13087146036)) (node (node (lf 63225878454323) (lf 1098953083654496264) (lf 63225878454323) (lf 63225878454323)) (node (lf 12987084341976450695200) (lf 1044953867785797644) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326251) (lf 7516520464))) (node (node (node (lf 10268778629) (lf 8321826844) (lf 10268778629) (lf 10268778629)) (node (lf 15637995657) (lf 122608700391480) (lf 15637995657) (lf 15637995657)) (node (lf 7584211051) (lf 1098976173398310948) (lf 7584211051) (lf 7584211051)) (lf 3441009)) (node (node (lf 5838675991) (lf 1008923970718318632) (lf 5838675991) (lf 5838675991)) (node (lf 1089990970752647314) (lf 1099005860212703327) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306077785) (lf 9002893911361545863218) (lf 66528306077785) (lf 66528306077785)) (lf 123158389325852)) (node (node (lf 122056126677134) (lf 927841586313281590) (lf 122056126677134) (lf 122056126677134)) (node (lf 104576584825608357357895706) (lf 909801898767892488) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326211) (lf 9002983993249698086980) (lf 3326211) (lf 3326211)) (lf 13087146042)) (node (node (lf 31339638464533) (lf 134148203995148) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990891) (lf 6567788569145960087572) (lf 1990891) (lf 1990891)) (lf 3359035) (lf 117653515960336)))) (node (node (node (node (lf 1204359) (lf 83570400133144) (lf 1204359) (lf 1204359)) (node (lf 135252212498582) (lf 1044916484390510612) (lf 135252212498582) (lf 135252212498582)) (node (lf 7986815079) (lf 990873288056438804) (lf 7986815079) (lf 7986815079)) (lf 3244363)) (node (node (lf 5301739535) (lf 963882476215304220) (lf 5301739535) (lf 5301739535)) (node (lf 8634058124478226456770) (lf 107759388057668) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7718199347) (lf 118754504278052) (lf 7718199347) (lf 7718199347)) (lf 3539325)) (node (node (lf 48932092846089) (lf 927853678659469358) (lf 48932092846089) (lf 48932092846089)) (node (lf 7852498965) (lf 747672307484622856) (lf 7852498965) (lf 7852498965)) (node (lf 8389615707) (lf 1098976173398786098) (lf 8389615707) (lf 8389615707)) (lf 8322048040)) (node (node (lf 30239724199943) (lf 1117004865827897420) (lf 30239724199943) (lf 30239724199943)) (node (lf 6510321741) (lf 97859890610188) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 9003056061838852423768) (lf 3424537) (lf 3424537)) (lf 117660831416406))) (node (node (node (lf 4630683653) (lf 83571205586968) (lf 4630683653) (lf 4630683653)) (node (lf 516143) (lf 134148203995172) (lf 516143) (lf 516143)) (node (lf 66528037642343) (lf 8117513229723985657876) (lf 66528037642343) (lf 66528037642343)) (lf 3277145)) (node (node (lf 82814444134824463330082835) (lf 112155286683688) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 13758980293) (lf 972888576562495562) (lf 13758980293) (lf 13758980293)) (node (lf 68727597867061) (lf 1044926379994841126) (lf 68727597867061) (lf 68727597867061)) (lf 107214597963792)) (node (node (lf 6107144219) (lf 1116992771199516724) (lf 6107144219) (lf 6107144219)) (node (lf 9076798002144061472918) (lf 9002758780282980319240) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056879) (lf 115455969345592) (lf 1056879) (lf 1056879)) (lf 136347495456814)) (node (node (lf 57727112224777) (lf 74773166489608) (lf 57727112224777) (lf 57727112224777)) (node (lf 794719) (lf 120952453529612) (lf 794719) (lf 794719)) (lf 3227941) (lf 1008889885857349648))) (node (node (node (lf 11208417415) (lf 9150593950447406153752) (lf 11208417415) (lf 11208417415)) (node (lf 12027736546106338197510) (lf 7248535594) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 1044926379994693668) (lf 7181262891) (lf 7181262891)) (lf 3342691)) (node (node (lf 1946329093) (lf 100063074762792) (lf 1946329093) (lf 1946329093)) (node (lf 1843405) (lf 1004423677678944344) (lf 1843405) (lf 1843405)) (node (lf 7986667575) (lf 127550328602666) (lf 7986667575) (lf 7986667575)) (lf 107212585173016)) (node (node (lf 778273) (lf 1117012562409111604) (lf 778273) (lf 778273)) (node (lf 123709622509721) (lf 1044909887320424456) (lf 123709622509721) (lf 123709622509721)) (node (lf 8658067553) (lf 7748542345840383574084) (lf 8658067553) (lf 8658067553)) (lf 100066497347638)) (node (node (lf 92487031301390908245950482) (lf 97862910623756) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 876645) (lf 1098999263142838284) (lf 876645) (lf 876645)) (lf 3457327) (lf 100059182383120))) (node (node (node (lf 5033271307) (lf 112155286683676) (lf 5033271307) (lf 5033271307)) (node (lf 15638143173) (lf 120952655151160) (lf 15638143173) (lf 15638143173)) (node (lf 7449927727) (lf 120952453529636) (lf 7449927727) (lf 7449927727)) (lf 3539313)) (node (node (lf 10268893331) (lf 123153624596520) (lf 10268893331) (lf 10268893331)) (node (lf 7852466259) (lf 666607512983797768) (lf 7852466259) (lf 7852466259)) (node (lf 113643749955258445950943320) (lf 8117459203021131530290) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 3489988643)) (node (node (lf 2214797329) (lf 1116992771199991862) (lf 2214797329) (lf 2214797329)) (node (lf 121510733373595) (lf 8117540244724680163336) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 9003056050843736145988) (lf 3178761) (lf 3178761)) (lf 981896882039767116)) (node (node (lf 11363716797751741530132) (lf 122605478952980) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8929278100447367282850) (lf 8560036929110215540756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522875) (lf 8321925136)))) (node (node (node (node (lf 1597579) (lf 83566776352792) (lf 1597579) (lf 1597579)) (node (lf 31339772715033) (lf 1099000914557960212) (lf 31339772715033) (lf 31339772715033)) (node (lf 7986798663) (lf 7453367392674450538516) (lf 7986798663) (lf 7986798663)) (lf 3457359)) (node (node (lf 9346855575561) (lf 112158508154908) (lf 9346855575561) (lf 9346855575561)) (node (lf 8634058124478159274122) (lf 909835982755938374) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 127550597431332) (lf 16443662515) (lf 16443662515)) (lf 3473791)) (node (node (lf 84628054252200188107194376) (lf 112158508154926) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1761367) (lf 972852292208590856) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 972885277557686328) (lf 8255135803) (lf 8255135803)) (lf 4496719918)) (node (node (lf 126456052375714) (lf 8265123242996786741326) (lf 126456052375714) (lf 126456052375714)) (node (lf 53332555702301) (lf 118753161674764) (lf 53332555702301) (lf 53332555702301)) (node (lf 3391773) (lf 1099005860212736104) (lf 3391773) (lf 3391773)) (lf 1117012567442522202))) (node (node (node (lf 1105927) (lf 1008889885857579032) (lf 1105927) (lf 1105927)) (node (lf 614467) (lf 1004418176765280294) (lf 614467) (lf 614467)) (node (lf 66528037642281) (lf 9002983966861419020308) (lf 66528037642281) (lf 66528037642281)) (lf 3318163)) (node (node (lf 14161191059) (lf 8321876008) (lf 14161191059) (lf 14161191059)) (node (lf 120960038027460) (lf 1044946171204460618) (lf 120960038027460) (lf 120960038027460)) (node (lf 8389566517) (lf 8560172046994641551398) (lf 8389566517) (lf 8389566517)) (lf 123158389325840)) (node (node (lf 119857170497674) (lf 927853678659469364) (lf 119857170497674) (lf 119857170497674)) (node (lf 8120901719) (lf 7231925392399170682888) (lf 8120901719) (lf 8120901719)) (node (lf 1007711) (lf 118754504278072) (lf 1007711) (lf 1007711)) (lf 107214597963828)) (node (node (lf 10994736874783047434250) (lf 945830694914506760) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1843423) (lf 909834881834975244) (lf 1843423) (lf 1843423)) (lf 3211559) (lf 3489890320))) (node (node (node (lf 13745036271623) (lf 3892641820) (lf 13745036271623) (lf 13745036271623)) (node (lf 15503909063) (lf 1004410480989077554) (lf 15503909063) (lf 15503909063)) (node (lf 68727060930667) (lf 127550328487972) (lf 68727060930667) (lf 68727060930667)) (lf 3309929)) (node (node (lf 10201768082) (lf 123151745237032) (lf 10201768082) (lf 10201768082)) (node (lf 5839151123) (lf 122610042896472) (lf 5839151123) (lf 5839151123)) (node (lf 16712130743) (lf 1044932977064607794) (lf 16712130743) (lf 16712130743)) (lf 10939072540)) (node (node (lf 188431) (lf 136347495825460) (lf 188431) (lf 188431)) (node (lf 16711950553) (lf 7748515291257270468616) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 9002920942854914785348) (lf 3162371) (lf 3162371)) (lf 981891933365026870)) (node (node (lf 133052920774802) (lf 122608834625548) (lf 133052920774802) (lf 133052920774802)) (node (lf 1925349) (lf 801722100888141844) (lf 1925349) (lf 1925349)) (lf 3375413) (lf 117653515911184))) (node (node (node (lf 13624369291) (lf 8321875996) (lf 13624369291) (lf 13624369291)) (node (lf 15638143113) (lf 134148203733048) (lf 15638143113) (lf 15638143113)) (node (lf 70926084186217) (lf 909834881834975268) (lf 70926084186217) (lf 70926084186217)) (lf 3424633)) (node (node (lf 14429642899) (lf 3892740142) (lf 14429642899) (lf 14429642899)) (node (lf 6241804309) (lf 882780298318807048) (lf 6241804309) (lf 6241804309)) (node (lf 113643749955258445145505848) (lf 8560199075189475590194) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 107214597963816)) (node (node (lf 303139) (lf 7896134317226884448332) (lf 303139) (lf 303139)) (node (lf 9224371956933029675210) (lf 990866692060708872) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 972886378411655238) (lf 3326217) (lf 3326217)) (lf 1117004865827602467)) (node (node (lf 65424767508531) (lf 81368088772628) (lf 65424767508531) (lf 65424767508531)) (node (lf 7047258149) (lf 801722101290909716) (lf 7047258149) (lf 7047258149)) (lf 3195205) (lf 963883575726948368))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123152819290128) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93696104730989123407855638) (lf 909808494965243924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852564517) (lf 7969795161945964691476) (lf 7852564517) (lf 7852564517)) (lf 3211591)) (node (node (lf 42332338626565) (lf 7516618780) (lf 42332338626565) (lf 42332338626565)) (node (lf 99740291179273090748661770) (lf 945863680263340100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657395039200723048) (lf 1098986069003108388) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3219847)) (node (node (lf 1253401) (lf 136347495333934) (lf 1253401) (lf 1253401)) (node (lf 7852499033) (lf 6567707497755597504520) (lf 7852499033) (lf 7852499033)) (node (lf 136905708437736) (lf 9002956961756329164850) (lf 136905708437736) (lf 136905708437736)) (lf 123151745310760)) (node (node (lf 1466531) (lf 927853681746493516) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 882786895388639244) (lf 1810525) (lf 1810525)) (node (lf 3375377) (lf 1098989367538319434) (lf 3375377) (lf 3375377)) (lf 1008919572671741987))) (node (node (node (lf 1409359877) (lf 83571205537816) (lf 1409359877) (lf 1409359877)) (node (lf 66524279119897) (lf 115455096930340) (lf 66524279119897) (lf 66524279119897)) (node (lf 15638257831) (lf 9002893894868871446548) (lf 15638257831) (lf 15638257831)) (lf 3277139)) (node (node (lf 1224996691971768328) (lf 1008923970718318620) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 59929625469003) (lf 990900776048754758) (lf 59929625469003) (lf 59929625469003)) (node (lf 16309182643) (lf 7231925408891845099558) (lf 16309182643) (lf 16309182643)) (lf 13086457872)) (node (node (lf 972861642219094152) (lf 1117015860944044078) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135804250415315) (lf 747672307753074696) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792889672658419804) (lf 972886377069330488) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 113262784528430)) (node (node (lf 22542605918217) (lf 1117005965608026190) (lf 22542605918217) (lf 22542605918217)) (node (lf 68725718491165) (lf 1044926379994693644) (lf 68725718491165) (lf 68725718491165)) (lf 3408159) (lf 136352529055856))) (node (node (node (lf 4764917767) (lf 8265060162915189489688) (lf 4764917767) (lf 4764917767)) (node (lf 1728707) (lf 122606687453222) (lf 1728707) (lf 1728707)) (node (lf 16712016103) (lf 91262283989028) (lf 16712016103) (lf 16712016103)) (lf 3490145)) (node (node (lf 14161436819) (lf 123151745187880) (lf 14161436819) (lf 14161436819)) (node (lf 13893198023) (lf 1004423677276291154) (lf 13893198023) (lf 13893198023)) (node (lf 16645005540) (lf 9002983976757023670310) (lf 16645005540) (lf 16645005540)) (lf 107212584681496)) (node (node (lf 10478164982626875818004) (lf 1008919572671742004) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8120967257) (lf 9002812823478508863496) (lf 8120967257) (lf 8120967257)) (node (lf 2056439) (lf 127550597431352) (lf 2056439) (lf 2056439)) (lf 7516618787)) (node (node (lf 1466419) (lf 1004423672310235144) (lf 1466419) (lf 1466419)) (node (lf 12987084341976450695256) (lf 111057922768908) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3195179) (lf 3892641808))) (node (node (node (lf 9740061023700435124228) (lf 123151745089564) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1908935) (lf 1098976173398417458) (lf 1908935) (lf 1908935)) (node (lf 13429788191944845590604) (lf 972875381952888868) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3285391)) (node (node (lf 1677910035) (lf 112158508154920) (lf 1677910035) (lf 1677910035)) (node (lf 1089990970954113218) (lf 122610311331932) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 7969876243231931924530) (lf 16577650871) (lf 16577650871)) (lf 13086654492)) (node (node (lf 1826971) (lf 9150503894947532996662) (lf 1826971) (lf 1826971)) (node (lf 1794139) (lf 7969885227341442498568) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 8117540277710028996676) (lf 3285391) (lf 3285391)) (lf 100066497888310)) (node (node (lf 29140480991253) (lf 122610311200780) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990887) (lf 1044916484390027284) (lf 1990887) (lf 1990887)) (lf 3522871) (lf 100059182432272)))) (node (node (node (node (lf 1335429) (lf 83566373601304) (lf 1335429) (lf 1335429)) (node (lf 100617260679318) (lf 1004421474092253204) (lf 100617260679318) (lf 100617260679318)) (node (lf 16443547845) (lf 909808493555810324) (lf 16443547845) (lf 16443547845)) (lf 3342663)) (node (node (lf 1171471) (lf 1116992771199516700) (lf 1171471) (lf 1171471)) (node (lf 129207314784459) (lf 1004423676336767044) (lf 129207314784459) (lf 129207314784459)) (node (lf 7852679251) (lf 972892974139195428) (lf 7852679251) (lf 7852679251)) (lf 3441021)) (node (node (lf 31337759285257) (lf 1116992771199516718) (lf 31337759285257) (lf 31337759285257)) (node (lf 7852466197) (lf 7969660047360073564168) (lf 7852466197) (lf 7852466197)) (node (lf 2056315) (lf 8560280139982768406578) (lf 2056315) (lf 2056315)) (lf 136352529055784)) (node (node (lf 10773348927598900822020) (lf 1008918474234003532) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8389369947) (lf 81371108376588) (lf 8389369947) (lf 8389369947)) (node (lf 3522833) (lf 9003002015344788996178) (lf 3522833) (lf 3522833)) (lf 981902379597906006))) (node (node (node (lf 2483134469) (lf 1008889885857529880) (lf 2483134469) (lf 2483134469)) (node (lf 11585104751532957843482) (lf 120952655151140) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16577781927) (lf 9002902902068126203924) (lf 16577781927) (lf 16577781927)) (lf 3490135)) (node (node (lf 5570207763) (lf 123153624596508) (lf 5570207763) (lf 5570207763)) (node (lf 51132458639373) (lf 122608834936902) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389566579) (lf 891803990382542886) (lf 8389566579) (lf 8389566579)) (lf 10939170832)) (node (node (lf 1269787) (lf 136347764326446) (lf 1269787) (lf 1269787)) (node (lf 9076798002144061571270) (lf 7969741112153366380552) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025498824900700) (lf 972892974139195448) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 10939662382)) (node (node (lf 57727112241161) (lf 74773166129160) (lf 57727112241161) (lf 57727112241161)) (node (lf 123160135155916) (lf 111055640920076) (lf 123160135155916) (lf 123160135155916)) (lf 3522847) (lf 83566373568528))) (node (node (node (lf 11208302727) (lf 8265069170114444247064) (lf 11208302727) (lf 11208302727)) (node (lf 1630279) (lf 122608834625578) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 891803990382395428) (lf 8255283307) (lf 8255283307)) (lf 3195235)) (node (node (lf 29139004497941) (lf 100059450884136) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781650092016033906830) (lf 122609640243282) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 972875381952888874) (lf 8121147447) (lf 8121147447)) (lf 963859940656201752)) (node (node (lf 270363) (lf 117655261069364) (lf 270363) (lf 270363)) (node (lf 12691900407449987498008) (lf 945830694041878536) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 137455464202462) (lf 7748524331441874059332) (lf 137455464202462) (lf 137455464202462)) (lf 8321925155)) (node (node (lf 32439284424723) (lf 81370235961356) (lf 32439284424723) (lf 32439284424723)) (node (lf 12987084341976450662432) (lf 118754504278028) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3359023) (lf 136347495235600))) (node (node (node (lf 83572078723204) (lf 3490037788) (lf 83572078723204) (lf 83572078723204)) (node (lf 1777861) (lf 108858027065400) (lf 1777861) (lf 1777861)) (node (lf 7584211047) (lf 107756703383588) (lf 7584211047) (lf 7584211047)) (lf 3457393)) (node (node (lf 3691175955) (lf 117655261069352) (lf 3691175955) (lf 3691175955)) (node (lf 8929206034056095482002) (lf 1099005867393450088) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 7453376416366379712562) (lf 66528306077753) (lf 66528306077753)) (lf 13087146012)) (node (node (lf 2214830105) (lf 927841587118587958) (lf 2214830105) (lf 2214830105)) (node (lf 121510733439179) (lf 7969939270536971042824) (lf 121510733439179) (lf 121510733439179)) (node (lf 3350935) (lf 990899677409542212) (lf 3350935) (lf 3350935)) (lf 136352529055802)) (node (node (lf 64325255864357) (lf 81370236092436) (lf 64325255864357) (lf 64325255864357)) (node (lf 1925315) (lf 747678905762365460) (lf 1925315) (lf 1925315)) (lf 3391803) (lf 123151745187856)))) (node (node (node (node (lf 1335431) (lf 1116976278524887064) (lf 1335431) (lf 1335431)) (node (lf 31339772813353) (lf 1044957719029415956) (lf 31339772813353) (lf 31339772813353)) (node (lf 7047274567) (lf 1044916484390191124) (lf 7047274567) (lf 7047274567)) (lf 3293515)) (node (node (lf 5301985295) (lf 1008918473160097820) (lf 5301985295) (lf 5301985295)) (node (lf 8043708269824413548682) (lf 122608700719172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577896691) (lf 1098997064119549988) (lf 16577896691) (lf 16577896691)) (lf 3359103)) (node (node (lf 84628054144109948558278664) (lf 1008918473160097838) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 7852302357) (lf 801715503818375176) (lf 7852302357) (lf 7852302357)) (node (lf 8389615675) (lf 891820483057057848) (lf 8389615675) (lf 8389615675)) (lf 13087244328)) (node (node (lf 56628540203047) (lf 112158508449868) (lf 56628540203047) (lf 56628540203047)) (node (lf 8389402717) (lf 3758391308) (lf 8389402717) (lf 8389402717)) (node (lf 3473689) (lf 1098997064119713880) (lf 3473689) (lf 3473689)) (lf 1008926169741606979))) (node (node (node (lf 4630814725) (lf 819738698689445912) (lf 4630814725) (lf 4630814725)) (node (lf 1597507) (lf 122606687027238) (lf 1597507) (lf 1597507)) (node (lf 62129454243881) (lf 9002956945263654748180) (lf 62129454243881) (lf 62129454243881)) (lf 3342681)) (node (node (lf 10134659219) (lf 113254932529192) (lf 10134659219) (lf 10134659219)) (node (lf 14832738507) (lf 1004421477716131914) (lf 14832738507) (lf 14832738507)) (node (lf 8121131109) (lf 91266713321510) (lf 8121131109) (lf 8121131109)) (lf 112163272884240)) (node (node (lf 3959644179) (lf 123151745237044) (lf 3959644179) (lf 3959644179)) (node (lf 9076798001593970114710) (lf 801715503818424328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056863) (lf 1098993765584617528) (lf 1056863) (lf 1056863)) (lf 136352529055790)) (node (node (lf 57728185999369) (lf 882780300131205128) (lf 57728185999369) (lf 57728185999369)) (node (lf 778331) (lf 127550328602636) (lf 778331) (lf 778331)) (lf 3260709) (lf 83571205406736))) (node (node (node (lf 13355901063) (lf 3087335452) (lf 13355901063) (lf 13355901063)) (node (lf 12027736550504384708614) (lf 134155384815658) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 91266713174052) (lf 16040943819) (lf 16040943819)) (lf 3178857)) (node (node (lf 3557007381) (lf 100063880069160) (lf 3557007381) (lf 3557007381)) (node (lf 15034073292) (lf 1044953867785855064) (lf 15034073292) (lf 15034073292)) (node (lf 16712130803) (lf 134148203675690) (lf 16712130803) (lf 16712130803)) (lf 1116999920173121560)) (node (node (lf 221207) (lf 123152819290164) (lf 221207) (lf 221207)) (node (lf 16711885015) (lf 74774038904840) (lf 16711885015) (lf 16711885015)) (node (lf 8658034801) (lf 7969903274725300846660) (lf 8658034801) (lf 8658034801)) (lf 107214597996598)) (node (node (lf 100067571941522) (lf 6375800844) (lf 100067571941522) (lf 100067571941522)) (node (lf 876647) (lf 1099005860212703244) (lf 876647) (lf 876647)) (lf 3506479) (lf 3892690960))) (node (node (node (lf 2885902347) (lf 123151745138716) (lf 2885902347) (lf 2885902347)) (node (lf 1908953) (lf 122610311200824) (lf 1908953) (lf 1908953)) (node (lf 7449731119) (lf 127550328602660) (lf 7449731119) (lf 7449731119)) (lf 3252619)) (node (node (lf 10268893319) (lf 136347495825448) (lf 10268893319) (lf 10268893319)) (node (lf 5973368853) (lf 74769206706184) (lf 5973368853) (lf 5973368853)) (node (lf 113643749955258445950943288) (lf 9002902918560800620594) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 10939170856)) (node (node (lf 6509830169) (lf 1116992771468492854) (lf 6509830169) (lf 6509830169)) (node (lf 138003407855819) (lf 8560262102494514708488) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211529) (lf 1098986069003436100) (lf 3211529) (lf 3211529)) (lf 1008918477656555596)) (node (node (lf 11363716796102272647188) (lf 801722101760671764) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1876069) (lf 9002758786880050085908) (lf 1876069) (lf 1876069)) (lf 3350935) (lf 1116992771199516688)))) (node (node (node (node (lf 1335443) (lf 918817891967893528) (lf 1335443) (lf 1335443)) (node (lf 66524279136297) (lf 107758515421220) (lf 66524279136297) (lf 66524279136297)) (node (lf 7986798631) (lf 7748515297854340235284) (lf 7986798631) (lf 7986798631)) (lf 3490127)) (node (node (lf 18143082815497) (lf 963883575726948380) (lf 18143082815497) (lf 18143082815497)) (node (lf 1679437) (lf 945864779774967878) (lf 1679437) (lf 1679437)) (node (lf 16577880275) (lf 134148204101668) (lf 16577880275) (lf 16577880275)) (lf 3506559)) (node (node (lf 84122774184073) (lf 1117005965339246638) (lf 84122774184073) (lf 84122774184073)) (node (lf 48934106587207) (lf 990866690986508296) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315739) (lf 990899676335603768) (lf 16846315739) (lf 16846315739)) (lf 13086654510)) (node (node (lf 126455045701766) (lf 9150593980134220103758) (lf 126455045701766) (lf 126455045701766)) (node (lf 68725987057693) (lf 127550328438796) (lf 68725987057693) (lf 68725987057693)) (lf 3473693) (lf 119859854671962))) (node (node (node (lf 1543577607) (lf 83570400329752) (lf 1543577607) (lf 1543577607)) (node (lf 680003) (lf 1004421475300212774) (lf 680003) (lf 680003)) (node (lf 13282196226605860044900) (lf 9003001981259928535060) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3375457)) (node (node (lf 12013723795) (lf 100059182432296) (lf 12013723795) (lf 12013723795)) (node (lf 1695823) (lf 111057922941002) (lf 1695823) (lf 1695823)) (node (lf 136355885498596) (lf 9002893904764476096550) (lf 136355885498596) (lf 136355885498596)) (lf 13087146000)) (node (node (lf 15944730714125) (lf 1008918473160097844) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973401625) (lf 7453286321284087955464) (lf 5973401625) (lf 5973401625)) (node (lf 974959) (lf 1098997064119550008) (lf 974959) (lf 974959)) (lf 10939220020)) (node (node (lf 10994736881380117200906) (lf 1004418174752014344) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1827035) (lf 990899676335603724) (lf 1827035) (lf 1827035)) (lf 3309863) (lf 112155286536208))) (node (node (node (lf 22541129293831) (lf 112155286634524) (lf 22541129293831) (lf 22541129293831)) (node (lf 8486466157489704943750) (lf 891810589130145842) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722662989) (lf 97860293378084) (lf 62129722662989) (lf 62129722662989)) (lf 3178861)) (node (node (lf 83572884127876) (lf 7516667944) (lf 83572884127876) (lf 83572884127876)) (node (lf 7718264915) (lf 1099000919121363032) (lf 7718264915) (lf 7718264915)) (node (lf 16577880279) (lf 1098976173398360114) (lf 16577880279) (lf 16577880279)) (lf 4496621596)) (node (node (lf 778263) (lf 8322416692) (lf 778263) (lf 778263)) (node (lf 15101272217) (lf 7969876220142187741192) (lf 15101272217) (lf 15101272217)) (node (lf 3187075) (lf 7969939303522319876164) (lf 3187075) (lf 3187075)) (lf 1008913531129298998)) (node (node (lf 1089971177395601554) (lf 111057050353676) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990885) (lf 81367618846740) (lf 1990885) (lf 1990885)) (lf 3424565) (lf 123151745138704))) (node (node (node (lf 111061010333835) (lf 3892740124) (lf 111061010333835) (lf 111061010333835)) (node (lf 1044953874094915720) (lf 134148203995192) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 13577380161132323242088) (lf 945863679390810148) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3449251)) (node (node (lf 12282159239) (lf 112155286732846) (lf 12282159239) (lf 12282159239)) (node (lf 7852417093) (lf 909801896485683208) (lf 7852417093) (lf 7852417093)) (node (lf 113643749955257345633878072) (lf 9002920932959310135346) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 10939220008)) (node (node (lf 319523) (lf 8043708269816829296716) (lf 319523) (lf 319523)) (node (lf 8191345281055680184474) (lf 9003001974662858768392) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178765) (lf 9003002008747719229510) (lf 3178765) (lf 3178765)) (lf 1117004870861127756)) (node (node (lf 31339772698647) (lf 882786897200971796) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852630117) (lf 7231925398996240449556) (lf 7852630117) (lf 7852630117)) (lf 3227973) (lf 113257214492688))))) (node (node (node (node (node (lf 1106053) (lf 123153624596496) (lf 1106053) (lf 1106053)) (node (lf 93696104730989123407757334) (lf 945837291984273428) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6778560549) (lf 8560090972305744085012) (lf 6778560549) (lf 6778560549)) (lf 3227975)) (node (node (lf 42333143965709) (lf 136347495333916) (lf 42333143965709) (lf 42333143965709)) (node (lf 99740291233316286277107722) (lf 1004418178778546244) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200706664) (lf 972886377069330468) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3375485)) (node (node (lf 13745439023113) (lf 8321925166) (lf 13745439023113) (lf 13745439023113)) (node (lf 6241853461) (lf 666607515399782408) (lf 6241853461) (lf 6241853461)) (node (lf 136905708437720) (lf 8117540267814424346674) (lf 136905708437720) (lf 136905708437720)) (lf 123158389325864)) (node (node (lf 29139809902597) (lf 8265105227498765598796) (lf 29139809902597) (lf 29139809902597)) (node (lf 6510321755) (lf 909808493555515404) (lf 6510321755) (lf 6510321755)) (node (lf 3408145) (lf 8117540285406610391122) (lf 3408145) (lf 3408145)) (lf 1008919579315667022))) (node (node (node (lf 2483101701) (lf 83566373748760) (lf 2483101701) (lf 2483101701)) (node (lf 66524279021593) (lf 122609640030244) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040911047) (lf 7748524305053594992660) (lf 16040911047) (lf 16040911047)) (lf 3424597)) (node (node (lf 1204243) (lf 1008926169741606940) (lf 1204243) (lf 1204243)) (node (lf 51132458688525) (lf 1004423676470984774) (lf 51132458688525) (lf 51132458688525)) (node (lf 2007157) (lf 8560090982201348735014) (lf 2007157) (lf 2007157)) (lf 10939072528)) (node (node (lf 118757524684948) (lf 123153624596526) (lf 118757524684948) (lf 118757524684948)) (node (lf 119311441748119) (lf 6567788562548890320904) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020102025499227619420) (lf 1098987168514752568) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 117660831105070)) (node (node (lf 57727112241189) (lf 8265123247394833252438) (lf 57727112241189) (lf 57727112241189)) (node (lf 123160135155916) (lf 97860293378060) (lf 123160135155916) (lf 123160135155916)) (lf 3440927) (lf 13087244400))) (node (node (node (lf 4765048839) (lf 918817894384107544) (lf 4765048839) (lf 4765048839)) (node (lf 1613893) (lf 14965735466) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 801731996492808228) (lf 16712016101) (lf 16712016101)) (lf 3514795)) (node (node (lf 1220629) (lf 7516618792) (lf 1220629) (lf 1220629)) (node (lf 16040714443) (lf 1044950569250971730) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 1044926380263669798) (lf 2023543) (lf 2023543)) (lf 878301993096364056)) (node (node (lf 10478164982626875817996) (lf 1117005965339246644) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 6510288921) (lf 882780298319167496) (lf 6510288921) (lf 6510288921)) (node (lf 2056431) (lf 1099005860212703288) (lf 2056431) (lf 2056431)) (lf 10939662388)) (node (node (lf 32439284441139) (lf 1044909887320743944) (lf 32439284441139) (lf 32439284441139)) (node (lf 12986944728738600517664) (lf 1098989367538040844) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244331) (lf 112155286634512))) (node (node (node (lf 9740061028098481635332) (lf 7516520476) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1630345) (lf 1098976173398679602) (lf 1630345) (lf 1630345)) (node (lf 13429788193594314358860) (lf 990889780730806308) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3375473)) (node (node (lf 1677910023) (lf 1008919572671741992) (lf 1677910023) (lf 1677910023)) (node (lf 981902380672499858) (lf 1099000919389798492) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 8117450195821876772914) (lf 2039929) (lf 2039929)) (lf 100066497314844)) (node (node (lf 1237135) (lf 918834387863830582) (lf 1237135) (lf 1237135)) (node (lf 51133398278219) (lf 891787500258377736) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293443) (lf 8560262135479863541828) (lf 3293443) (lf 3293443)) (lf 112163272884282)) (node (node (lf 64324987412517) (lf 127550328922124) (lf 64324987412517) (lf 64324987412517)) (node (lf 1892547) (lf 81371108507668) (lf 1892547) (lf 1892547)) (lf 3211577) (lf 3892740112)))) (node (node (node (node (lf 1597573) (lf 918817891967795224) (lf 1597573) (lf 1597573)) (node (lf 135252212596902) (lf 990873288258060308) (lf 135252212596902) (lf 135252212596902)) (node (lf 134155989721284) (lf 945837291111645204) (lf 134155989721284) (lf 134155989721284)) (lf 3162443)) (node (node (lf 1140973575) (lf 112155286781980) (lf 1140973575) (lf 1140973575)) (node (lf 129207314800843) (lf 1044942872669577284) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 1098993765584617508) (lf 7852679219) (lf 7852679219)) (lf 3473789)) (node (node (lf 48929945329673) (lf 100063880069166) (lf 48929945329673) (lf 48929945329673)) (node (lf 7852499013) (lf 8117233999950018412552) (lf 7852499013) (lf 7852499013)) (node (lf 8389615731) (lf 9003001997752602951730) (lf 8389615731) (lf 8389615731)) (lf 8321826851)) (node (node (lf 1368103) (lf 9150593979034708475980) (lf 1368103) (lf 1368103)) (node (lf 6241869853) (lf 1098959680723648524) (lf 6241869853) (lf 6241869853)) (node (lf 3391763) (lf 9003002018643323879512) (lf 3391763) (lf 3391763)) (lf 1008923977362178134))) (node (node (node (lf 4630618117) (lf 83570400280600) (lf 4630618117) (lf 4630618117)) (node (lf 516155) (lf 122610311200804) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 909808495837659156) (lf 15503777959) (lf 15503777959)) (lf 3178841)) (node (node (lf 5570256915) (lf 3490037800) (lf 5570256915) (lf 5570256915)) (node (lf 59928551661581) (lf 1098987168514957382) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329415221) (lf 945847186716295206) (lf 68727329415221) (lf 68727329415221)) (lf 4496719888)) (node (node (lf 1946378259) (lf 918834384642424884) (lf 1946378259) (lf 1946378259)) (node (lf 8191327264458147414166) (lf 8560036922513145774088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056891) (lf 990907372917112888) (lf 1056891) (lf 1056891)) (lf 13087146030)) (node (node (lf 31338833158153) (lf 666607518017028104) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832845004) (lf 115454224302092) (lf 14832845004) (lf 14832845004)) (lf 3178789) (lf 83566776221712))) (node (node (node (lf 11208351879) (lf 9150548914451132366872) (lf 11208351879) (lf 11208351879)) (node (lf 12027736550504854511682) (lf 122609640030250) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742795) (lf 972868784883023908) (lf 7315742795) (lf 7315742795)) (lf 3228003)) (node (node (lf 1946361877) (lf 918834384642424872) (lf 1946361877) (lf 1946361877)) (node (lf 1695949) (lf 1099000918718709842) (lf 1695949) (lf 1695949)) (node (lf 7986896983) (lf 107756703383594) (lf 7986896983) (lf 7986896983)) (lf 963877532842246168)) (node (node (lf 270359) (lf 1117010363385823284) (lf 270359) (lf 270359)) (node (lf 15101272279) (lf 972852292208754696) (lf 15101272279) (lf 15101272279)) (node (lf 8658067577) (lf 7969885260326791331908) (lf 8658067577) (lf 8658067577)) (lf 8322048052)) (node (node (lf 63225878470707) (lf 6375637004) (lf 63225878470707) (lf 63225878470707)) (node (lf 15101305049) (lf 1098997064119549964) (lf 15101305049) (lf 15101305049)) (lf 3408175) (lf 8321826832))) (node (node (node (lf 1812045835) (lf 100059182383132) (lf 1812045835) (lf 1812045835)) (node (lf 1908933) (lf 122608834625592) (lf 1908933) (lf 1908933)) (node (lf 7584211023) (lf 115454224302116) (lf 7584211023) (lf 7584211023)) (lf 3482023)) (node (node (lf 5838659603) (lf 123152819290152) (lf 5838659603) (lf 5838659603)) (node (lf 6241853523) (lf 134148204101727) (lf 6241853523) (lf 6241853523)) (node (lf 66528305946681) (lf 7748524321546269409330) (lf 66528305946681) (lf 66528305946681)) (lf 136352529055772)) (node (node (lf 2214830097) (lf 8265123229802647207990) (lf 2214830097) (lf 2214830097)) (node (lf 138003542139091) (lf 8117513223126915891208) (lf 138003542139091) (lf 138003542139091)) (node (lf 3482023) (lf 9003002007648207601732) (lf 3482023) (lf 3482023)) (lf 13087244346)) (node (node (lf 64325255864341) (lf 122605478903828) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990851) (lf 7231871355800711905300) (lf 1990851) (lf 1990851)) (lf 3440955) (lf 7516618768)))) (node (node (node (node (lf 1597575) (lf 83566373699608) (lf 1597575) (lf 1597575)) (node (lf 31339772813337) (lf 81371108990996) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047274535) (lf 81371108671508) (lf 7047274535) (lf 7047274535)) (lf 3342667)) (node (node (lf 13892706443) (lf 112157702848540) (lf 13892706443) (lf 13892706443)) (node (lf 8634004080183119200394) (lf 1098986069003329604) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846332147) (lf 1044956066809085988) (lf 16846332147) (lf 16846332147)) (lf 3383707)) (node (node (lf 84628054252200188107210772) (lf 112157702848558) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12544200349672228290580) (lf 74770549080072) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 8255332443) (lf 909834881834975288) (lf 8255332443) (lf 8255332443)) (lf 3490037795)) (node (node (lf 88859811120682653817520134) (lf 1117004866096398412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6510321693) (lf 107756703219724) (lf 6510321693) (lf 6510321693)) (node (lf 3490073) (lf 9003056064037875679324) (lf 3490073) (lf 3490073)) (lf 1008926176385433690))) (node (node (node (lf 10000343173) (lf 83566776451096) (lf 10000343173) (lf 10000343173)) (node (lf 565315) (lf 1004410480183771174) (lf 565315) (lf 565315)) (node (lf 66528037642341) (lf 8560262109091584475156) (lf 66528037642341) (lf 66528037642341)) (lf 3359067)) (node (node (lf 10403094675) (lf 123151745138728) (lf 10403094675) (lf 10403094675)) (node (lf 121509793849541) (lf 990902975072010314) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121131061) (lf 1098969576328593446) (lf 8121131061) (lf 8121131061)) (lf 117660831105040)) (node (node (lf 6107127827) (lf 7516667956) (lf 6107127827) (lf 6107127827)) (node (lf 1777753) (lf 74770549129224) (lf 1777753) (lf 1777753)) (node (lf 1007735) (lf 990910671452045368) (lf 1007735) (lf 1007735)) (lf 10939760686)) (node (node (lf 10920940896786378440712) (lf 891787499385962504) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 778327) (lf 7248216076) (lf 778327) (lf 778327)) (lf 3309861) (lf 2684583952))) (node (node (node (lf 13356032135) (lf 3489988636) (lf 13356032135) (lf 13356032135)) (node (lf 98531217821735768159698950) (lf 882803388063408178) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 1098969576328445988) (lf 16846250187) (lf 16846250187)) (lf 3211625)) (node (node (lf 83572884127876) (lf 112155286781992) (lf 83572884127876) (lf 83572884127876)) (node (lf 1728595) (lf 1044957723592818776) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 882803388063350834) (lf 16712130791) (lf 16712130791)) (lf 107212585271320)) (node (node (lf 221199) (lf 1117015860944044084) (lf 221199) (lf 221199)) (node (lf 14564384921) (lf 1098953083654176776) (lf 14564384921) (lf 14564384921)) (node (lf 8658034785) (lf 8117477227315245695044) (lf 8658034785) (lf 8658034785)) (lf 918841538581725238)) (node (node (lf 133053122240674) (lf 107758515421196) (lf 133053122240674) (lf 133053122240674)) (node (lf 106994141370981130044981282) (lf 134148204101644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522863) (lf 112155286683664))) (node (node (node (lf 5033517067) (lf 7516569628) (lf 5033517067) (lf 5033517067)) (node (lf 1777801) (lf 7248535608) (lf 1777801) (lf 1777801)) (node (lf 131407344877774) (lf 7248216100) (lf 131407344877774) (lf 131407344877774)) (lf 3375481)) (node (node (lf 12282175639) (lf 8322416680) (lf 12282175639) (lf 12282175639)) (node (lf 6241804357) (lf 747672307484426248) (lf 6241804357) (lf 6241804357)) (node (lf 113643749955258445950812216) (lf 7748542335944778924082) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 4496719912)) (node (node (lf 6509830161) (lf 112157702848570) (lf 6509830161) (lf 6509830161)) (node (lf 120410684874907) (lf 972852293551194120) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 9002956972751445442630) (lf 3227913) (lf 3227913)) (lf 1008918479804039244)) (node (node (lf 31339772796967) (lf 801722103908155412) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315726437) (lf 801722100888190996) (lf 7315726437) (lf 7315726437)) (lf 3547567) (lf 1008918473160097808)))) (node (node (node (node (lf 1597587) (lf 963853888912687128) (lf 1597587) (lf 1597587)) (node (lf 66524279136281) (lf 122608700391460) (lf 66524279136281) (lf 66524279136281)) (node (lf 6912794663) (lf 7969876226739257507860) (lf 6912794663) (lf 6912794663)) (lf 3539279)) (node (node (lf 1224988445433233416) (lf 1008919572671741980) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 51132458688581) (lf 1004418178912763974) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880243) (lf 91263223545894) (lf 16577880243) (lf 16577880243)) (lf 3539327)) (node (node (lf 119307280507029) (lf 113258019799086) (lf 119307280507029) (lf 119307280507029)) (node (lf 103367511432038939215151126) (lf 1044909887320260616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250203) (lf 1044942872669356088) (lf 16846250203) (lf 16846250203)) (lf 107214597963822)) (node (node (lf 1035927981061849222) (lf 1008919574550937678) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8389369933) (lf 7248052236) (lf 8389369933) (lf 8389369933)) (lf 3490077) (lf 123158389456992))) (node (node (node (lf 2617319431) (lf 1116976278525083672) (lf 2617319431) (lf 2617319431)) (node (lf 1614019) (lf 1004423674323501094) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820840) (lf 1044916484659019796) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408225)) (node (node (lf 14161207443) (lf 3892740136) (lf 14161207443) (lf 14161207443)) (node (lf 43435743043599) (lf 972892974609006674) (lf 43435743043599) (lf 43435743043599)) (node (lf 136355885498596) (lf 8560235097389424853030) (lf 136355885498596) (lf 136355885498596)) (lf 136352529055760)) (node (node (lf 18143888187405) (lf 112157702848564) (lf 18143888187405) (lf 18143888187405)) (node (lf 66526963769431) (lf 7748434226463977652232) (lf 66526963769431) (lf 66526963769431)) (node (lf 974943) (lf 1044956066809086008) (lf 974943) (lf 974943)) (lf 112163272884276)) (node (node (lf 25841409253391) (lf 972852292678778888) (lf 25841409253391) (lf 25841409253391)) (node (lf 1827031) (lf 107759387836428) (lf 1827031) (lf 1827031)) (lf 3326247) (lf 3087335440))) (node (node (node (lf 13745036271621) (lf 113254932480028) (lf 13745036271621) (lf 13745036271621)) (node (lf 1630405) (lf 1004423675128807474) (lf 1630405) (lf 1630405)) (node (lf 68727060930637) (lf 882803388063301668) (lf 68727060930637) (lf 68727060930637)) (lf 3244397)) (node (node (lf 10000416900) (lf 136347495383080) (lf 10000416900) (lf 10000416900)) (node (lf 7718199315) (lf 1044956066809110620) (lf 7718199315) (lf 7718199315)) (node (lf 16577880247) (lf 7305793456577180106802) (lf 16577880247) (lf 16577880247)) (lf 13086556188)) (node (node (lf 86441664369572614215221262) (lf 136347764326452) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 136904298930329) (lf 8117450172732132589576) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195139) (lf 8117513256112264724548) (lf 3195139) (lf 3195139)) (lf 100066497790006)) (node (node (lf 31339638579237) (lf 115455096930316) (lf 31339638579237) (lf 31339638579237)) (node (lf 1876163) (lf 882786895388770324) (lf 1876163) (lf 1876163)) (lf 3359031) (lf 7516569616))) (node (node (node (lf 15944059559947) (lf 112155286732828) (lf 15944059559947) (lf 15944059559947)) (node (lf 1663051) (lf 891820484734795844) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242088) (lf 972885277557686308) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3473785)) (node (node (lf 14429642887) (lf 113254932578350) (lf 14429642887) (lf 14429642887)) (node (lf 5570600981) (lf 990866690986311688) (lf 5570600981) (lf 5570600981)) (node (lf 136905775554793) (lf 7969939293626715226162) (lf 136905775554793) (lf 136905775554793)) (lf 13086703656)) (node (node (lf 352291) (lf 8265069198701746569292) (lf 352291) (lf 352291)) (node (lf 9224371956933029675162) (lf 1098953083654602760) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244301) (lf 972888577434910794) (lf 3244301) (lf 3244301)) (lf 112163273277516)) (node (node (lf 65424767508519) (lf 1004410478975811604) (lf 65424767508519) (lf 65424767508519)) (node (lf 7315693637) (lf 7305712375291212873748) (lf 7315693637) (lf 7315693637)) (lf 3293509) (lf 113258019799056))))) (node (node (node (node (node (lf 1138821) (lf 83565568294936) (lf 1138821) (lf 1138821)) (node (lf 100617327796375) (lf 1004418175557320724) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443580645) (lf 882786895388934164) (lf 16443580645) (lf 16443580645)) (lf 3260743)) (node (node (lf 9887797105876965343236) (lf 8321925148) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 99740291233317385788735498) (lf 972885278027612228) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 972888576092618788) (lf 1990771) (lf 1990771)) (lf 3391869)) (node (node (lf 48929945346069) (lf 918834384642424878) (lf 48929945346069) (lf 48929945346069)) (node (lf 7852466245) (lf 7231790284410349322248) (lf 7852466245) (lf 7852466245)) (node (lf 136905708339416) (lf 8560262125584258891826) (lf 136905708339416) (lf 136905708339416)) (lf 10939662376)) (node (node (lf 10773348921001831055364) (lf 9150548943038434689100) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 53332555817037) (lf 972858889278226444) (lf 53332555817037) (lf 53332555817037)) (node (lf 3457297) (lf 9002984000946279481426) (lf 3457297) (lf 3457297)) (lf 113262784806990))) (node (node (node (lf 4630585349) (lf 83566776401944) (lf 4630585349) (lf 4630585349)) (node (lf 11511308765289616048152) (lf 118753631862820) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16040911015) (lf 7969885233938512265236) (lf 16040911015) (lf 16040911015)) (lf 3408215)) (node (node (lf 1543675923) (lf 119855089664028) (lf 1543675923) (lf 1543675923)) (node (lf 59928551710733) (lf 1044943972181205062) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867123) (lf 9002812839971183280166) (lf 68727597867123) (lf 68727597867123)) (lf 10939121680)) (node (node (lf 118757524684936) (lf 136347495825454) (lf 118757524684936) (lf 118757524684936)) (node (lf 118211661586583) (lf 747672308692598792) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227553884) (lf 972888576092618808) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 119859854393390)) (node (node (lf 31338833174537) (lf 9150593986731289870426) (lf 31338833174537) (lf 31338833174537)) (node (lf 123160135155916) (lf 1098976173398310924) (lf 123160135155916) (lf 123160135155916)) (lf 3473695) (lf 136352529088632))) (node (node (node (lf 9597689991) (lf 9150503878454858579992) (lf 9597689991) (lf 9597689991)) (node (lf 11953940561512599404548) (lf 107758515421226) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136355080093924) (lf 91263223513124) (lf 136355080093924) (lf 136355080093924)) (lf 3539297)) (node (node (lf 29139004465171) (lf 136347495333928) (lf 29139004465171) (lf 29139004465171)) (node (lf 13893197967) (lf 1044957723190165586) (lf 13893197967) (lf 13893197967)) (node (lf 8121147507) (lf 1098969576329019430) (lf 8121147507) (lf 8121147507)) (lf 918823944382414872)) (node (node (lf 10478164980977407000588) (lf 113258019799092) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8120901657) (lf 891787497708126216) (lf 8120901657) (lf 8120901657)) (node (lf 2023663) (lf 134148204101688) (lf 2023663) (lf 2023663)) (lf 7516741684)) (node (node (lf 32439150206995) (lf 74774039224328) (lf 32439150206995) (lf 32439150206995)) (node (lf 106390194929471084095537184) (lf 1098993765584617484) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3309867) (lf 123151745089552))) (node (node (node (lf 10268778631) (lf 136347495235612) (lf 10268778631) (lf 10268778631)) (node (lf 14564253833) (lf 107758515421240) (lf 14564253833) (lf 14564253833)) (node (lf 1957999) (lf 1044932977064558628) (lf 1957999) (lf 1957999)) (lf 3408241)) (node (node (lf 3691192343) (lf 113257214492712) (lf 3691192343) (lf 3691192343)) (node (lf 1089988771729391762) (lf 127550597431391) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440295513) (lf 8560172053591711318066) (lf 66528440295513) (lf 66528440295513)) (lf 112163272884252)) (node (node (lf 1826967) (lf 8265069186607118663734) (lf 1826967) (lf 1826967)) (node (lf 104576584825608357357961242) (lf 7969903241739952013320) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 972885278900027460) (lf 3318163) (lf 3318163)) (lf 123158389325882)) (node (node (lf 64324987412501) (lf 7248535564) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892515) (lf 1098959680723779604) (lf 1892515) (lf 1892515)) (lf 3277113) (lf 113254932578320)))) (node (node (node (node (lf 1138823) (lf 1008889885857382424) (lf 1138823) (lf 1138823)) (node (lf 135252212596886) (lf 1004423673115541524) (lf 135252212596886) (lf 135252212596886)) (node (lf 1892455) (lf 972858889278521364) (lf 1892455) (lf 1892455)) (lf 3195211)) (node (node (lf 3154255887) (lf 927853678659469340) (lf 3154255887) (lf 3154255887)) (node (lf 120410416439435) (lf 1044957722250641476) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896947) (lf 1044953867785797668) (lf 7986896947) (lf 7986896947)) (lf 3506557)) (node (node (lf 48932092846101) (lf 112155286781998) (lf 48932092846101) (lf 48932092846101)) (node (lf 6241689621) (lf 9002677715489687502856) (lf 6241689621) (lf 6241689621)) (node (lf 8389615723) (lf 9003056040948131495986) (lf 8389615723) (lf 8389615723)) (lf 10939760680)) (node (node (lf 30239724216359) (lf 1008918475039309900) (lf 30239724216359) (lf 30239724216359)) (node (lf 68725718605853) (lf 91262015537164) (lf 68725718605853) (lf 68725718605853)) (node (lf 3375385) (lf 1044953868054364248) (lf 3375385) (lf 3375385)) (lf 117660831318102))) (node (node (node (lf 2483200005) (lf 1116976278525034520) (lf 2483200005) (lf 2483200005)) (node (lf 516151) (lf 7248535588) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 7969939277134040809492) (lf 1908841) (lf 1908841)) (lf 3227993)) (node (node (lf 5570453523) (lf 3892690984) (lf 5570453523) (lf 5570453523)) (node (lf 59929625468941) (lf 1004418179181199434) (lf 59929625468941) (lf 59929625468941)) (node (lf 8389599349) (lf 972868784883171366) (lf 8389599349) (lf 8389599349)) (lf 100066497314832)) (node (node (lf 3959660571) (lf 1008906378532012084) (lf 3959660571) (lf 3959660571)) (node (lf 9076798002144061571222) (lf 747672312182259720) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056887) (lf 1044950569250865208) (lf 1056887) (lf 1056887)) (lf 136347495284771)) (node (node (lf 57728185999397) (lf 74773166325768) (lf 57728185999397) (lf 57728185999397)) (node (lf 15034196172) (lf 118753161838604) (lf 15034196172) (lf 15034196172)) (lf 3195173) (lf 918817891967762448))) (node (node (node (lf 13355835527) (lf 8265123213309972791320) (lf 13355835527) (lf 13355835527)) (node (lf 12027664488512300269574) (lf 122610311200810) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742763) (lf 990883183660941348) (lf 7315742763) (lf 7315742763)) (lf 3309923)) (node (node (lf 3556974613) (lf 1008906378532012072) (lf 3556974613) (lf 3556974613)) (node (lf 1843407) (lf 990910671653404760) (lf 1843407) (lf 1843407)) (node (lf 7986798647) (lf 118753161838634) (lf 7986798647) (lf 7986798647)) (lf 1008913529116033048)) (node (node (lf 270351) (lf 1008926169741606964) (lf 270351) (lf 270351)) (node (lf 136904298930391) (lf 990866690986672136) (lf 136904298930391) (lf 136904298930391)) (node (lf 8658067569) (lf 9002902928456405270596) (lf 8658067569) (lf 8658067569)) (lf 13087244340)) (node (node (lf 63225878437907) (lf 122606686879756) (lf 63225878437907) (lf 63225878437907)) (node (lf 123709958095064) (lf 120953527566348) (lf 123709958095064) (lf 123709958095064)) (lf 3440943) (lf 3490037776))) (node (node (node (lf 2885787659) (lf 3892690972) (lf 2885787659) (lf 2885787659)) (node (lf 1613961) (lf 118753161895992) (lf 1613961) (lf 1613961)) (node (lf 7584210991) (lf 118753161838628) (lf 7584210991) (lf 7584210991)) (lf 3506545)) (node (node (lf 5838921751) (lf 1117015860944044072) (lf 5838921751) (lf 5838921751)) (node (lf 5973368901) (lf 134155384815724) (lf 5973368901) (lf 5973368901)) (node (lf 66527500640313) (lf 7969885250431186681906) (lf 66527500640313) (lf 66527500640313)) (lf 13087244316)) (node (node (lf 6509830173) (lf 9150593966940080570422) (lf 6509830173) (lf 6509830173)) (node (lf 138003542139083) (lf 9002956938666584981512) (lf 138003542139083) (lf 138003542139083)) (node (lf 3383707) (lf 1044942872938086468) (lf 3383707) (lf 3383707)) (lf 963882483530252364)) (node (node (lf 64324987297813) (lf 1004393986301149204) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990819) (lf 7748380189865518874644) (lf 1990819) (lf 1990819)) (lf 3506491) (lf 136347495333904)))) (node (node (node (node (lf 1204363) (lf 819738698689347608) (lf 1204363) (lf 1204363)) (node (lf 66524279136309) (lf 122605479493652) (lf 66524279136309) (lf 66524279136309)) (node (lf 7449927751) (lf 1098959680723943444) (lf 7449927751) (lf 7449927751)) (lf 3359055)) (node (node (lf 113259295359110) (lf 1117004865827602460) (lf 113259295359110) (lf 113259295359110)) (node (lf 8634058123378647646346) (lf 1099000917779185732) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443662547) (lf 1098999263142838308) (lf 16443662547) (lf 16443662547)) (lf 3408255)) (node (node (lf 84628054252200188107210760) (lf 1117004865827602478) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12544308438262308438036) (lf 882780298319003656) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 8255332411) (lf 945863679390810168) (lf 8255332411) (lf 8255332411)) (lf 10939170862)) (node (node (lf 100066766635142) (lf 8265105228598277226574) (lf 100066766635142) (lf 100066766635142)) (node (lf 68725987057741) (lf 111055640756236) (lf 68725987057741) (lf 68725987057741)) (node (lf 3375389) (lf 1098999263142969436) (lf 3375389) (lf 3375389)) (lf 119859854573658))) (node (node (node (lf 13221666949) (lf 918817891967991832) (lf 13221666949) (lf 13221666949)) (node (lf 581699) (lf 1004411579695415334) (lf 581699) (lf 581699)) (node (lf 62129454227497) (lf 972858890620960788) (lf 62129454227497) (lf 62129454227497)) (lf 3391835)) (node (node (lf 12013707411) (lf 7516569640) (lf 12013707411) (lf 12013707411)) (node (lf 14832738501) (lf 1004423676739420234) (lf 14832738501) (lf 14832738501)) (node (lf 8389566565) (lf 7748515307749944885286) (lf 8389566565) (lf 8389566565)) (lf 119859854393360)) (node (node (lf 6107389979) (lf 136347495383092) (lf 6107389979) (lf 6107389979)) (node (lf 6510288983) (lf 801715504221143048) (lf 6510288983) (lf 6510288983)) (node (lf 1007727) (lf 1044953867785797688) (lf 1007727) (lf 1007727)) (lf 100066497314868)) (node (node (lf 58827831894059) (lf 909801897895477256) (lf 58827831894059) (lf 58827831894059)) (node (lf 778319) (lf 134148203675660) (lf 778319) (lf 778319)) (lf 3326245) (lf 3087237136))) (node (node (node (lf 1122313) (lf 100059182333980) (lf 1122313) (lf 1122313)) (node (lf 14430101703) (lf 882803389875388466) (lf 14430101703) (lf 14430101703)) (node (lf 137454927306954) (lf 3758440484) (lf 137454927306954) (lf 137454927306954)) (lf 3228009)) (node (node (lf 83572884127876) (lf 113254932627496) (lf 83572884127876) (lf 83572884127876)) (node (lf 6107619411) (lf 118754504335448) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 972875381952938034) (lf 16712130775) (lf 16712130775)) (lf 2684641308)) (node (node (lf 778267) (lf 123153624596532) (lf 778267) (lf 778267)) (node (lf 136903762043033) (lf 7453367386077380771848) (lf 136903762043033) (lf 136903762043033)) (node (lf 8657969249) (lf 909834884116725828) (lf 8657969249) (lf 8657969249)) (lf 927848737836482614)) (node (node (lf 1089971177395601554) (lf 108858027065356) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1892581) (lf 747678904554389524) (lf 1892581) (lf 1892581)) (lf 3162419) (lf 113254932529168))) (node (node (node (lf 13624270987) (lf 136347495284764) (lf 13624270987) (lf 13624270987)) (node (lf 1908873) (lf 14966161464) (lf 1908873) (lf 1908873)) (node (lf 62129856946281) (lf 134148203675684) (lf 62129856946281) (lf 62129856946281)) (lf 3408249)) (node (node (lf 14429659287) (lf 136347764326440) (lf 14429659287) (lf 14429659287)) (node (lf 7852499027) (lf 74770548883464) (lf 7852499027) (lf 7852499027)) (node (lf 113643491687329514818043960) (lf 7969903264829696196658) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 13086654504)) (node (node (lf 1335331) (lf 1008919572671742010) (lf 1335331) (lf 1335331)) (node (lf 138003407855771) (lf 8560280116893024223240) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293449) (lf 8560262136579375169606) (lf 3293449) (lf 3293449)) (lf 112163273179212)) (node (node (lf 31339772796951) (lf 1004400583371014164) (lf 31339772796951) (lf 31339772796951)) (node (lf 7047258181) (lf 81367618895892) (lf 7047258181) (lf 7047258181)) (lf 3178821) (lf 112157702848528)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008889885857480728) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638497305) (lf 108858027065380) (lf 31339638497305) (lf 31339638497305)) (node (lf 16040927463) (lf 8560172037099036901396) (lf 16040927463) (lf 16040927463)) (lf 3162451)) (node (node (lf 1224996691971784716) (lf 113257214492700) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 59928551710789) (lf 972886377539240006) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315731) (lf 1044926379994726438) (lf 16846315731) (lf 16846315731)) (lf 136352529055779)) (node (node (lf 119307280490633) (lf 1117010363385823278) (lf 119307280490633) (lf 119307280490633)) (node (lf 103367511432038939215052822) (lf 74774038741000) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084845) (lf 107759387836472) (lf 68727732084845) (lf 68727732084845)) (lf 10939220014)) (node (node (lf 1035927981061849222) (lf 1117005965339525198) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241755165) (lf 134148203511820) (lf 6241755165) (lf 6241755165)) (lf 3522845) (lf 1117015865977405536))) (node (node (node (lf 4764803079) (lf 918817891968040984) (lf 4764803079) (lf 4764803079)) (node (lf 1630403) (lf 1044926379995160614) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040680) (lf 9003056024455457079316) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440993)) (node (node (lf 12013756563) (lf 112155286732840) (lf 12013756563) (lf 12013756563)) (node (lf 12322920488879339945998) (lf 1004421478253002834) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16645005554) (lf 9002956955159259398182) (lf 16645005554) (lf 16645005554)) (lf 107212584583192)) (node (node (lf 51129237020685) (lf 1117004865827602484) (lf 51129237020685) (lf 51129237020685)) (node (lf 53332287348761) (lf 7969795155348894924808) (lf 53332287348761) (lf 53332287348761)) (node (lf 909375) (lf 120953527566392) (lf 909375) (lf 909375)) (lf 117660831105076)) (node (node (lf 11142328850567594852366) (lf 1004421473286946824) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1827023) (lf 1098986069003108364) (lf 1827023) (lf 1827023)) (lf 3375401) (lf 3489988624))) (node (node (node (lf 22541129293829) (lf 117653515862044) (lf 22541129293829) (lf 22541129293829)) (node (lf 14564253893) (lf 97863783407666) (lf 14564253893) (lf 14564253893)) (node (lf 13429734148749317144652) (lf 909824986230177828) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3309933)) (node (node (lf 10201768068) (lf 8321974312) (lf 10201768068) (lf 10201768068)) (node (lf 63227757748243) (lf 1044957723861254236) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577781975) (lf 7453367409167124955186) (lf 16577781975) (lf 16577781975)) (lf 10939121692)) (node (node (lf 1269911) (lf 8265060179407863906358) (lf 1269911) (lf 1269911)) (node (lf 16711884953) (lf 882780301003620360) (lf 16711884953) (lf 16711884953)) (node (lf 3219847) (lf 8560235113882099269700) (lf 3219847) (lf 3219847)) (lf 107214598438966)) (node (node (lf 31339638579221) (lf 118753631862796) (lf 31339638579221) (lf 31339638579221)) (node (lf 1876131) (lf 945837291111481364) (lf 1876131) (lf 1876131)) (lf 3424567) (lf 136347495284752))) (node (node (node (lf 42332338626571) (lf 113254932578332) (lf 42332338626571) (lf 42332338626571)) (node (lf 99740291233317385855918146) (lf 1004411581708681284) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1657386792662171752) (lf 1044942872669356068) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3506553)) (node (node (lf 14429905047) (lf 117653515960366) (lf 14429905047) (lf 14429905047)) (node (lf 7852417045) (lf 74774038544392) (lf 7852417045) (lf 7852417045)) (node (lf 136905775554777) (lf 8117513246216660074546) (lf 136905775554777) (lf 136905775554777)) (lf 112163272884264)) (node (node (lf 417827) (lf 927853680941187148) (lf 417827) (lf 417827)) (node (lf 9224371956933029609626) (lf 81366276538380) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293453) (lf 990902975944425546) (lf 3293453) (lf 3293453)) (lf 963883583041880142)) (node (node (lf 65424767508503) (lf 891794096455729172) (lf 65424767508503) (lf 65424767508503)) (node (lf 7315693605) (lf 7453286327881157722132) (lf 7315693605) (lf 7315693605)) (lf 3342661) (lf 1008923970718318608))))))
set_option maxRecDepth 524288 in
private def p19078 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x154216825a985f0f9400a819a983b136460dc0f5041d2fbe5f782f106160c1c60d4bef97de0bfc17d8c1c97df30bc1898d5a85cf090c1734bed97da2fbc1898cb697db0bfc17d8bec8c4f04bc0a1414d8aaa0ed471382d70c6a18dc34a86890c76189c702814d063938ae0b78e298c8e050c2cfc5f50b3d389e09b851905ae0d9a1e5c3b10795082e07a820a9c4b18fc33cc67b0cf1388e1d8816f072a0f1a65fc04b006a01aa5e2c29f055a2f1265dcc231ad20bcc6b04c3b987635b417e8d8a85cf128c1734bf397e632fc17e8cba85cf030c1734e2184f60b0c12d4e1f8772386a70ec15f0241386e1ad83ce8b93113c03783d5037219442f985c89c33059c0904e1781720ba26dfc00d002a01aa6d1c03501ae2f3e008806a945328a45164bc3877a0ee41b04a29944a0bb4514419d809606725b8c3bb077a0b8a0e8c42b084e152a0bfc17f03a12dae12180b905cd0be617c8b6d05e62dc217cc30505f22daa5e0c24305cd1966209803f088201942e5c6590aef18e42bb456b8302108c0cc448f9b7e172a20dc08f0381080620d848f04020f540ca856b0ca12ef62a684b10a492eee1fb8440977305f403781ba8547368c13d429d97720a745dd829f179d0a765dc82a3053a2ef2151c2a317732f0c5e082a9177138562e0857a9c27150c2834e118a9e1492707c2a5054235aa706c17d00ea06ea2fec6390bf9382e0af81269c130aa41558afe9b4f10b46d34e0781a6050a702c343078d380e2378231011e06fa700c4810d0e1a243334dff8762155c1e44dfd87fe113c0be806f1bca06e42e085ac9bf708fc1df83bd04b5175e34085d69bf337e40d681a7189137e665481a318d537de6fb840307fe35ca6fbcc8107f6320a6f6c0c305d5080e11782029bd7009c1234de78d2a172a0a0c3b1079205046f1c63d1baf1a242cc4dd381ee049a6e3c4cb1b8d066e0c0819a9b4f06046d34dd182aa027a6e7c46f09053726237818f0381190e32286429b8f08bc0c7846f03820564102465d8a3204dc11441d78946030c0eb460d87aa379c231460187f206222b9c41d008a094a2b3c1870ac3018c2adc5af081b1a0c2b943f387e634dc2048d19080e34e46e78bae87e710345a68c6f0362371c3008d2707e634e422681870b62158432e855b08c60a9c5d7455b881a2d3463781b11b8e0fcc2b38d39030e16b42ad860d0c02349c6eb8d3b175e148469a844d047201c4153828506c6378a2b3c40d169a31bc0d881791b8e375c69d83f307be0f6c2b3818903de07946e94567881a2d3468c8dc70c02349c11c83f30b6a159c2fe824705422eba6e3c02518dd18066e383dd07b2180411a82371a32348c15882c3052918066e3840d169a0fcc1ee83d91b92346463782b1052a06c40c385ad0ab618046e84dcd9bb216c26e4cdd71a760c4c18682fb181e34d469580b91b91371e6eb8d3b07e6005c6e38d191b9a37ac6f68dc91a6937366e68d389bdf06c40c34dcd8bee156c3248601081a2d346e38d19046a333c00b8dd71a76113c6f78cd71ba237326e3c40d169a2ebc0108ccf02fa005c6eb8d3b07e631bc69c81b1089e061c2d685b10ab61584324865d1bea34d46e38d2b0476122c1ea841304ba348a6e3c3dd07b6371a6fac521055e118a6f9c26f1a3137c66dd85f69bdf0f7c1ed81d89bdb0aac5d74dc987ba0f6c17d8dc89bd708d41238de9805a2eba206cdd7085e09bc2064de78cb61a043244de582f200ac0c54de3856e0eb26f0c44d08bd377e227845e9bbb091c2318ddb8bf63766339865c9baf34e46eb8c6f0816346401983f307be0f5c0c381a5036232bc5a6804b0335375e2da85670bfa31bc2058d19006608d41f982471bab0ab45d74dd185760b0c6918413007e09426e7cc6f005634ec0bc83df07b609142068dd11b9e370c6e9ccd7181e02dc0ec4dd1855a08d41ee83db0b5a156c3068313061a0bec6078d351a5602e4174836306d6349c038844d0509373e0bf83f3080e31bc69d81e5031537360e1817f07e60f7c1ee83d7091a0f5420984151a4632bc02a825b033a372e27180ff041d37266958dc786d60ba26e2c60d0d0216b208dc11b02d1370e20181ef03150cbe27180ff065d36860b7815d078e168434a863a8b2b1a1c344858488cb1834340857a88c313f42a540df8b2a191433f40d981be002406c43d188ca0f4423040b5889a0a8c23140b3816a02cc0b445bd830636822b5c56b0b79182631c86089b83150424186931b7f1a543324dbd8d021832124c23d049136ee2ad86009b73180434086529b6308f46d845c18d021702311c01701b9158e2b186228cab104c128455f8abe1952301c55f0c0536de2318db58c1a1a0432d4db38a9e120a2dcc6830b7136c620582489b5f02dc06e46138ace184a6d6c55309e9171633985c49b57028c6d4c6410b0f19b42c340fd81f203f400f40f381e603c400f4da780aa06722b7c5e90d2a1a122b6c46f0aae0ecc0478175079218ec320856f0ada18d42c3866b06d2027c1538480898702dc0eb44bf89860f6c25f484d866e21326d2cda505da0c0468b4da59a320bd46954da3859a096a6d0c0b70932075a6cfc0f5024d34a66cf8d29055a34526cfc2a70542347a0c3c179030d3676026805102d12bc66cd8af1004200945bf4af19b362c040158af09b37008c014802f15e5) (ReplayFast.packedGroup 6 0x9041bd4e7f8022035273ec0ef09a2368273dc59d028537766ee80a09b8f02846e381429cf316742f74e778bd6173234dc6410a6e1a6a73ac1b3090539ce2cf85248b330e6c2cc4e71845a17a42b4822901c239be0e1820e8c270b0415f84130c260a12736c133045139ae04385810bfd39a60dd803d1ccf15942e34471818e11c2732c55f0bf1398e4a683c69cc303d40924e5f82e201840504e5d8122027a338c45d0ce12dae24b8b6a9c37199424041198796386c08c456d826e14642b64e5b8b02198272cce471c71395e26d854a9cab11cc15f4e53893a152a728c4411c9f157c2d746138c26169a726c5590b5a062a338c08f08de19c2725c39b1c9315441e44e478c8219ac2c3863b1bce023c2378e459b9e106c0d580a09c8704bc289822a9c830d446e94e219c42120271ec3cb1c36045a4a8c55712a238e24aec5b70bfd1a466f385828baf059409044cf81260b02238c12d02850c7e26880ef063d05fe289812f045a0e6c2a8816f076218ec31e85e91bae198c11582290286051429385250d2601bc227848d0152021422f865b0b82175c2d581b902fe133c238864a84fb09f42368e3c8b3f167c3484959828a371c04f4369826e0da24aac0f5042124c621189038096066a463c95107912216211819a8fdf0ffc71b86879b9a118a298c8c70d0e25644ae854f110a24c44aa839b02de0f2431d86411bce19ac3f7890308de373c0d2841a890b03340a1447f890a14c423f4e3f8a4e14dc2404e3d81220afa714c12f0289389e0a28de3079138866f583ca9c1f04c4288836785ae0d9a702c46d090537d61e48deb8c8619ba6eec6170b053746050858b0905371e2c3859a9b87059409349518a4e2536331863c927f38e449bcda9014124c64ae893f11090126023804902d120f62b285a68d0f2574442883d12a224c419a835b12aa154471186410b0e24dc02b87ef02de1a1c0ac80a0926f154449b87ee928b37440a249378d0e251407080c5024124c641e895d110a254449f89550aa205bc1d887ef128a031409280e101ea03dc498894d045e134449b4dab9b5638e249bc937120625640978513011e11bc6d0c15d0c9925160b7893712b204bc7148e38927f0b3c1688945127e25643f7809108da021422e854f02da19c604f84810b17162c338483d9b4209d441e4687926e240c116812f011e1a1a41ec83d110a12fc06c80cd17c22f9c183826f17b9368641e8885118e03640668b0100c21fba65dc257066125461c189508d3b0244050469b8cd6120234cc5f10c8d1a5e06184a303b11a56002801101b91a4e29283fb0a4d1a261208e208b9305f42e4468787623682341c2351bb915b61c3856c829b13240a6420182f608020a0c16f02811a0610d8dc68cf72fbc65d46738aaa3812336c3fb1be919561d98e268c8b0a9c707441b8462106a31cc2351bd5186e11b86548c0300bc6e145f582f218020dfc231037d06ee0be81ba837305f40dc428784720a1a1e4c3b10791093611b824c84a708dc1294205845e08120cac17b0329070611881c0850708e4141418982f206220c5c1790315091e11a8246849f08dc1274251846e094212ac23704a90b8611d82e086d30ecc1b442bf876e0afa2d0c5f50b4117c62fa85f08bc717d42f145d58bea17522c5c5f50b150576322815c8b3b19142ce45f38c8a186a2c4c6450b11000e2f980028b6f17cc2db45818be616022bcc5f30af1159631c85648aff18e42bf466b8cda19aa30cc66d0c31174633685d08c4b19ec31245db8cf6176a314c67b0c5102c634480b08cc71a2434346378d1218da2f5c6890bd5192e34a864a8ad31a542b446358d2a18d230bc6950c2d17a634a85e88bbb1a542ee46318cc618c22f3c6630bcd184633986108afb19cc2be45e58d0617922d5c6810b55156634085588c3f1a0430f45418d321502328c69d0a81193e34b85408c9b1a6c2a0464b8d2615021eac64d07a9192632583d48b5719241ea45a98ca20f522d3c64f07a905762d4815c8b4b169c0ae45a18b5605722c6c5a502b915a62d0815c8163163405840038ad2000a2b2c565000515762ae80028ab31564001459982de0ec41e4863d0d12166409781430d0e144c292863b0d2a17a40f382289c7700dc1244229845a08a2115c22d04550d9e1d98366863b0ed418e431f876a0c7a160c3b705810a0611c8280850b08e4142427f847209fa1e3c3b1078d0f0e1d883c2878b0ec41e2419d8302067270bc2431c2d38e60ba8dfe9c1b11447064ded894637b271bc3ff1bc91976116865c8ae708dc2b942cb877e0b2a1bcc3bb06f10a66120829885270904149429184820a42261c18309850b8e12182e2833306040cc419f8302067a0e9c18303a50bae12182ea85cb090c17241978302065a199c3bd06650cc61de833083b7060c0ed41d5830607520ecc18303b1096e11f825a852b090414a429784820a5a174c24305d10cae1de832a865b0ef419643cf87720f3a1c0c3bb07010df61dd837c86f70eec1bd437f87760dfa65bc23f196d2dc61218b70865f0ef419741d78306075a71ac0371b6138ce34486870a4938c620384bc9c5f045470dc63f0b2319ec2c84951871e0e6c4a889550776386a2d1c5a302b92fce1f184bc8c57191431545df8cf6177a5f6cbed17e510ae21584230a0538b61ad8126996f)) (q (ReplayFast.packedGroup 6 0x253e11d89bf089e01bc01583f902f20eec1df85ab090e076405280170022156414c83e11bf62804022819b13dd1e4e2f689f100060e9412083bd077637b479189f705361e4c15889fc8f2726fc01583f9046a091c22781790bee17fc2e085ab0b6e3bec0e48e368bdb0ee41df85ed05a5197e2ff85811db517b614d89f1000600ac1d283f90bda3af42c0857f0bfe16d40c381af048e0ac453445ed800627c414d844f00560e941fc817907720eec15982b10cbe117c23185ed0b5a16d42e085fd1df6091c54586571dd20e3c1cd8a970f263c842d5894f039229622f6c44f00560fe40bc81871c6e06bc2198a69046a091c2fb85c10b563bec28681c9095a04bc11481f10bb617b232fc02b07f2197c33085fd0b6e061c0d7824714d128a61d0846293e3000c4f883a507f205e41dd83bf147a3c8c1498291149a003c22483e107b20fa411d8dfb1496104c51a85ad0b56122c5144a3d94760ac45278a4905ea3c245264a3b85663c6a51ac02b07f2061c0d78a44945313045294a1982da371a505c3f91bdd26ee5558cb71485000e788800285b70f5c1f184c08007000c16d8a0f143226ec18689fc937f0ef41df8415082627bc65b8a0093772864135830314150b6e00182db137609ac78489bf05da0c0c56649bf95b60bdc55f49bb85b6000c4dd8f09137e0c3456649bf85b6000c17a89bb9e122a5c17b8a848caf0ef41df8415082628d465b8a7e8aeb0ef41df8a3b196e2a8216dc0031e122b0c57282db1e122b0c13582fb15150b6e57282f115a10a9651e8cb71549000e56a800305720ee41df82d2816b36f42fb8246811300b404485810bfe091a001cb71074a38d414d826b04de09740018aaf15660bb455b400396e208e403882db0aea0bb456c89bf15420fd42268021007e104c15280b50c2a181412982d91452000a2bacacb157e26ec54e83f5004200fc2098adf016a18142ba8252816b184405a45758aea195c032857d8682110205ac57d01692b7e0d88a2485b701c411c8b7115a22b0c57189c3154a0fd4226803f08260c6c12986050c0618441428ac305b61924514c17914512b565b88a0f140e0bd417689fd04d6282a563c3f91bc902d66ec80b4951f02dc0ec40b580e2113414280710169284e2028ef4874b3c745478ad5074a2b7c5098b7105da2b1a1d2cf1d151e0ee41dd82b707493c765098b71158e0ee41dd82f507522b7a575c045083a0942509cf1d151e2bac7928a1306162b52794c61105053c965758f091e4a2b1a793ce2509f13c76575831305f63c745094f2585e22b561358ad49e470ef41dd83bf05260a4400b83e905d53c8605b8f1f8932076278cc2b11e313c767848ac69e370ee41dd83a49e330eec1df82930522001c1ec824893b30ef41dd89d89e2f02dc06d4f1589321302789c21103a93c461dc83bb07513c3e0b7865d079120f6055848b10793c362ab8e390cbb37ac24145eb8a3217ac32e4f0b81720baa784c3bd07763c1a5b8c49716e13c1e05c82e493b3090c6f649cf93b232dc4e74f058aa214aa781c3b1072612bc3398f019c4a13d21b2c4ef03521102152c071054a0d9277fc071054e021a036c23b015a01b42ac428380e211341414efd882600fc1284efb889e2ee20cac41503293be620984409def0f346cb4283854e0a0a6bec4e31af93bd6019818a9b6f01c422682a71b6e0a0a779c02b004a2be2778c4971ddf0dac70b4eed853e11342314eeb821a0192774c44f0cd90d961b282849b9b373422f40b581120e3c05a443f882610fa2e3c5c70afe3af2773c4971781182630485a69dcb15dc76f458d8bbe1632771c0e91aaa037e06f81149dc30dac1714edf807e0192754c02f021606b47544edd807e042c0324edb80de021a76cc44f0b553b5e1fc8e510be9156e2ad81869dab180c2ae4ed386360932768c11100c93b3e03885b50afe0222766c41304993b2e03a845105093b2603880889d8f08dc20985aa9d8b0ab41234ec3892e12ea760cebb010d16962e885a49d7f396c0444ebd80de022275dc57d0b613ae627485309d6f104c01f82529d6b02e406d4eb3892e385a758c04b032d3abe23784809d5b08b4289864a9d5725740c34e538942394a293c5130a4d39560498e54857f05d404882bf07953aa6032855b03113a9e0b981150b2218fc1e54e858aa23a12752c12f1d47144c1144ea182ea397274fc17507953a7626880ef040905161cd81448bd717ac32745a98b6e16a274dc46d0901166e335859a9c97132c1024e059c0a350c2768d989c0b13a42778d469aff10e47024d7d81fe0cca08bc173022d355626484f481830a743228d55055a35fa05ec0c1017a05a25e5cd7d17960a846b34e3d8aaa05cc1a48e3c8d370e8c22e854f02de392c34d88c68ce305b42a780850ce1386e3258e1a9c8b153c0ba83931cb1165e237808f0b2e166c6f385870cd639124a2c16d0b1216744a24e97810a3a5a74cc0911d2f05b47258e959b52027a083c175076202842c185870ad2190408383ca832b00f40ca4e93819605ac0a14e9182de392a73cce7902850afe15f86198c321902747c155045119760e2865c9d1b071411445e381de178a745c0b703a53a2607f83309d0f03dc1984e85878e3a0e4a685248bc70ed411684d1038a080c2f186509d030244047891a918f1544463437b8486) (ReplayFast.packedGroup 6 0x12bc61d4f0f8be6174a5b7c5571e1d28ee1fe8a3a829b0e140a64ad9880a2dba555c21d15b1133e23984ce833b00940ce4a7787fe28da216c4e3155501562168054854729dc1514eed9dda2b32792cd3718de0694657465f8cbe091a193c32705d530ce33d8bef06120bbc61944278096109a6fac5571bea1202597c33b11d12c7e5978c751e4a2c7a597cf2b1e4a06845974f2b96a6068c6594f25835a069c6294f1d855a1a0a65ac1ad034632d2782c1a718a932361778c8c96b3301c60b82fb1819284e509895d92ba287258ecf05165a2c7458881a916292cb65ac81af03422cb25accb5916a13c1678281b3034e06b46284f1b81f60662782cd6f188e06ac6394d6f8362068c6584b6f87fa0fdc64c4b6187f20ffc2028d6e884f109c0cd4b59834a2c9a584cb0906260bf46994b099a420bfc68b4b0796b22c1c58482fb161d2d665ac831305fa2dba5accb6105fe2d62781cb4d18de068c6574f0187fe0fd46474ef797c2042c63744a385de0c1c5b740c38946030a77ac02f160d3bce1fe8df69ddb155c32e4ee986aa374a06fc21d01bd3b8e4c6834710853b7605e82e49db30a84713c405150937ae6f5847e9c43155c7104a77847e08f413d46999d221a647214a4d8aaa29da40ec555067a293440e407b82be059403d80f29aaf114c16282908407080c0a982288c8b05d4713429d895e0d0c1c98e8481830a740608645055e0aac6ab494d929a2ef2713c0850732389a76bc6971af912161d084848a4f11742934ebb9dee364a74ec16b01963a72291c6630a45030e06182e884ab011412a4eab8aa20b02754c59d028d156e2ad80649d3b07146f64c79873631e2744c2a1184139e624c81da8acf00942b340fd9b8e03f2732c4530529398e0028007012d38be05f81d295df13246fd480f901e034c41c414587362bbc0a24dc9868e088c6e44e2b831e3a722cfc3e307d211d2107c59f1779037e07384cb01bd03ee107820d01f6066a70cc5ef045134a61d08d2888f7154c258845d08f613ca703c12f1c0d383e12b832a89ef389427b4dfb9d5a144c6f7c6850a49107e20f84469bdb3a940978e789bcb153425784f49bab34e46ea8d189b93033c25a80de9b8f090c11f832a8a5f079c63144fb868a05cc0668e2f1c4503f607e833089ef13ec29784f69b8b12bc2924dab932a12d44a04d83819e03344354d298a4a167c0a14c89897214c263cce630a4d30c61ce84b90a55037e06f84f48bd70ecc2f54bd58aaa0f2a5e1c0170022025a5ddce631e092eae06680cf110517ae11785ea973b38ac1e44b9782e605c43e34aef9bc60f1a56fc55107260f1a56dc34d13ed2b66073820295ab10342ae46778cc619da566c55707952b2e2ef8204957f104c76b4ab38b822ee2557cd29176a2ea414f8baa8a3f147c3254489891216aa12ac41d04a915860128a0b007e1582555c0ff04212a861a78506953b1704503457d8afa15ca542c03315092a5e05f81d89527363c5e482ad1ac92a167558a1c829700ac76d8ebb030d05266e28284828f051c0a581488b3315442cc4a7f99022e741508c8880ab01540cd4a7789623c041e54a6d8a9a12c427a4a698aaa05cc1a483ca94c3008c58b447b88f619f2529c4eb1b25293671283ca88f719ac23d4a4b949631e41538b9494970ab414f8b96949335cc6c182a117a9291633a84f4948700440ed4a3d86823b8a08cc17302311a0e1fe8682947700b476246198a9a186251cc1e91d5105160b78144829b0cf40a649cf82ea273a0cec3f9033928de01581868caf00bc32b4a3587fa3bb2519c38d1c1d19ce1d88672945308c46e44a1d880a2872505c025141506560d58194944b00cc779460182f2180250ec033048d285e1fb8638940f01bc22781b894030dac14b49fd816603724fbc4e31d1127c620f84210a9518661a18f028407132c10142c18792186416049ef83d207b4590404f809e05a2366ce5303b11b2e36586cd07e1207619e881c85af0b5c1c68c3083e307140f849cf811e3a5471c49bf812211b41604851856601e41b88296909b11b4786481d8aaa355232bc1e9031115d608f83608a93008c76e4267903e0cdc40e425f84ea04920cec1b10311059e2098415085e273c0b3819d018a049420984150aea27bc0878549085e141c27783b910a20ef4426419d882a104c0ce89d904be099c1de83bf147232dc54e425f882a104c21789ce833b27dc4df819d04be15242178bc30a06104c5b88a9d04cf0bf44f8425f882a103c1de83bb077e32dc6fd825f0022195c17e82e5147106760b38549041e104c20a840f1c32099c0ce8a3693ef1054209842f018a273a4f8c26b0cad273e00189ce93df0ef41df8a6d196e28ca4e7c3bd077e273a4f6c5790c1526ee0ba8daa8bdb05f41fa8ed88007000c2f689ec800717b40018a3b145a26ec78c8a1c93773c2417a8a2487570acc1d5494f9cca2eea3c9c0210cb117b600183a50bda285c4a787931e122b2a4a7c3bd077e105420989ba8f270eec1df817907f227bc3c9844905220a6c015894f030e16d42fe824705622a4a4f7c02b07f216b40c3894f835e29da06ac01701a91e4e11d85ab0922122c5308f2115dd17b64f88003074a17b43c98a3b140e08ec4df844f07f205e44f785ab129e12444fb49ef941e0abc227802b07f215ec32d8a291d79))) (q (q (ReplayFast.packedGroup 6 0x338418d82530c1615e459d8cd48273108c15680ab14b20abc67282a719be168c0cd801100a201340b4837102712cee0d38ed093e73d147a38efd0b8227ca581c31905d527d6428816893e70a9c15680ab0126281c66445a3801e066a2c6c45506de0a5a204c49f05d10c8603b82c7052502c61b883a68157102405582a7053609b4137826b01622ffc67c8b3b19ee38d467d8c5f01db13a410140b184d609bc136840901560c846028b03180602c46008a851e8a2f62058c409007e008405589f513e608dc16a8bd917ea05e4037844f077a3d1c7a28559013602640398eb701da02c42d1432184d609bc136840904960a9c157829b1c6a00dc1908d0d1682342c68282f119fe02e412483db18c90c8614d8e3504d609b471d83db1dde16341908d0705e2343a2c6c26b04de102411b84130b1a2cf46848c63167e122c7a385ed19952cf61788c6916863d14542458d98c22cf41018d0309d233f2204c0ab054e0abc14d825d04d62ff46788ceb19de38ec71a83db19e60bc47778cec864309b468040ab854e0abc14d858d0156002400b824907b2102c204832116b20c2c67d8a011a192d661358b5886430a6c0558009049210241ec80170b1a0a9c135832116b32dc468343218b1a00a408682f31a5509c620584c081572eec2c682a7055e3774138826b0b1a00a46318cfd02f208ec0558b5904ba282c677803f077a16b403f855884e32f046d3832118ca36ac555827119f136ae1388d0a9b4f33dc5558d0498cb2f0418c8da7155636ac6324da79b4e317a6eecbbb0b1a00a415382af021a0bcc6958bc1063237745558c5f04da097467c8da79b4e33aa6eecc6504da09746858dab99e2369e7a28eb69a573184136825d1a0233b450581b119eb3b942da4bbb8b1a0a6c15382af07d20f6c124800717760c2c179825d19ea09b414b8d2b1a160dac6804cf599ea125c67d4d2b87d20a6c14a8297057634ac24b836b1a1934ae6308ced1e8a3bf25ddc2a716b22dc614d825d04d633bc6318cf7052a3d1415d8efc96b309b41358d068b1b0a6c15382af04de2d0459d858d1b6209ac0048b3f05e62cf4584c49715570dac174458d96860c2c1358b3e81cf039c2c68aaa95cb3b5c6e5456187b20fa426043bd836215820a7c3e905d1028e1de8e56813b02740a780a295c708bc07385a095a302446ee89be8a4f153c2934ac39bd638e255bc18f011e11bc20d8aa58d220282545c4d90a0d29ce237865d8aae197474f4a6d96122d62527c1d901f528b625788c88d932f446d546c78d921b1c00f41b5887206d2224c23d0891283e79f8ce903c6308a4f1c40507f234724eccd191a560bf4607498793b2261c19d884693b30ce41a3884093870f941ee84468ceb0f9c1ef84468abb0cbc6d34449879a0302206c3ff1b9a29da1dfc03513f90e962278462854b396c75e4003800628b20b3c17d00de1562001c1671386000c1378a8a8007059c4e189e3054a2b945b88ac305fa0bbc001827915a10a9618982fb1776283a0b3c9e3005605e41de83bb054a1034572840313b2157455b8a4f00de19d40c385ad02ce2a2c11a855905f602941728ac282cf00ac0c385ad02f20eec1df82b105223c8c2248ac3047616ac1368167074919d6536867504da2a2a52ece6b0c7119d65368273060e2b422aec40d15ca100c4f18a7300e208e4152802b02f2061c76c85ad1516156433a8f08881b1034152c3bd077e00f401f82a4881b278c015817914ba0a6c5718ab7047201c41508a8b1c6a283c135867515a209b412e855d021a29b4552840d1dbd2b8e57182ad1e322a2a542c31b1d6d29764f18a4f00de2a145458b71158608ec7278675015e283c7908a5c9c9f00ac0bc85650b6a282c7274f0984da000a542c405150a29ce0d68a729c9f09b41d24bbb9e122b0a33ac0ab015219d2536c3a5035e29ca4ecc48d091619d652e89d9158517662a88bba84070fe40d88a0b1c9e3be20f8c217038a132c289854d0962080c2ec86750d0a07c453683050a49080e2ee85e9040539ce26b832a9977135c1a98cba890b0e8473984849eb73d6c183830305e22a241b58a829eb72a1c17d830d157a0dac5674f5995a60c1c5464f578a3614741f840d5800e03527aac45d15213d4e21084db07e13d461868ace9e9f180c7664287805a02d41404075876e0ecc03a8451050d3d366dd8ecd153d0a061db83b3050109fe1db83b3089a09fa766c3b7076a3b3232bc1af0cad0a0603882809e9736ec75b4133807e093a039c5c100e606ec09985589e9311341424f478b5a282a7a2c60b1e5f16dc5054e5586ae3cba049c0931ca93d0e26c854a9b3b36740cf4f3f9e7e07bc0f28bfa9e83137c1984f3f97ba079c62e4e539ca60752644cbd10f4e12d43a74bd1895e322224fc49f0936152a5e3cbd1177e0bd45e347af82d605b43d746778cee2ef224ac4950926152a741c551072612e42898e8307853cf626a84d307e13cee6958d3b05f6346279cc0f509b230740928f210a093cde264834109f1119677f846505053a7e2ab8e9e851f0a3c1654f358872154c047848f9b9e123c5144e4189ae3a1c1328e409e67154c74f863f0c8219e433584f10a76120a798c18f04093cbe26b8330885310a42a54f0f896a14c425c88f69cab11cc72a8f0f03813cb607a812085c7125c1714f2b8716) (ReplayFast.packedGroup 6 0x379c30b85870cd6051432587330d7a05d47018eaf011e29cc723844f01420fd420882cd08821e2432984cf1b7616ac2668eb6828b05143cc85190ed5184e1188732896f2ff43cf81450f320e143d28b41078505163768bfd0f3e1e9c1c9824304821dac28983630f461c4c3d2829b0d3e2d04119823d047e05bc711812f0c7618f47428c79028a17a430b8dd7096e12ac22c8e430c4e270c03782ff06260b341398d5f1aa2352c3c482bd0c252ff65a083ed07ba0b443858019079a12ec3bd87a3047a090c3d3839d08ba36246b582fb1b2d1c2e13a86d39682270a365c23d04820ae406087748d8b1b4c38582230d7d0fae1f683dd07d60f9411f82430992132c3658d7d0d891b4e5fa86d304421b0a5fac21f044a14c249bc175126d29665a08f248f1708fc12184c9099629623bfc08f0e5111265a082410892270a3abc23f04861d5c6be877e8d6308fc12186b08e3b08fc121871d1afa1c923acc78b1afa1d62291c5230c792f561098e2a85d70bac18382ef1a652f2e0af8124977710e46e04bab88de1ca25ccc08f0e412dd604289ce96e330bc105445180e211440dd4b6785a20eb25a0c01d047a00341218b4101ba2cea0b1c1630a952d8663e8c8b05f6324a5adc4d904190b861da83b305c12d660bc802b00e239322d4c17907fe11342d4818a96830fb41ee84c0967f036c59f49c387da00741ee800d01ba130459f476999ae079469d475b889a0a7c22f4755803a003406e4749880a061a39ec46f0e411c4e23787328d8f0ff422f8ddb0c710f2e2a18504803308fc11e827b07960b443a489c3185e00643638dd50dfd1b1e11f823d04f60f2c4e182d10e9230bc7818019803a005400c800d16821c4c3ad873d0426087c3aa8f390d8d1d6e3ad81ad0ed11c4e37f845d0e251da611e824118fa321c1508b988e930f2c16887770d761d6c11e82410e1201843688d9f0ebe2abc10987488eb708f41208b5b16ce0a7c5ba43cb87961da437543cb87961d6c2a787a08eb70f2c35c823f047a09ec217872908de023c38284830cde19942c48de71cbe28a43678d9f0eb50f2e2ab8b591d3e0f2c0b786a296b3155c11f823d04f610bc32085870cd6120c23f846708de11b45ac823d047e090416982cb0e421aa4045845b08ba05d404f8db7055a354a5acc557047e08f413d842f0c8219ac241846d08de0b343914b41847a09046608b7519222f2c0d186fe967f08f41218bef1ad22cf661c82fd1b0d2cee19a8c329673023c581c175013d12160ba8e9507910d4607b835082d705ac3a78c8909092b662a9809108da10e46e84a7f82ea37d21a8c23f04860d441964a598eb635f43c646b59afa1d52358c6b11afa1ad252ac359079d1e963d2879f0aae1e8a3d2c5530aaa1e723b4c7a50e921da42cc879c94a711b4710417f9d2216640bf4a4b87420e4c3744a3381ee0cb2507c35309ae371a4fac0d3097234a24f9c23f048603dc1aa832c929f08f412188c79b0a358c17d8d8c90a31444519854d095e18d46f7483b88ba37d2408ca4b14fd19261d088928b93320c69081e91845171e1cd816f118d04e679f81388b4730e45f081e5180515ce5d5881101a620ea2aecc7d19160bf45f0441d892e0ba21b2c5470a0d0c9e5b08ad919020fd463f432594a6363a175cd1705e23482172c2e5186e0c1c62042e586120c4c6c942df983e0c2c6b842dd8062091a16ccdf1143906f60ba8bd4829f253c50b4139941e320a073c36b018502b62e38efa8157044476f4063855a02ac52c82a719be018c59c827519c602b467080e700ee0bcc1df8bfa81cf039c05582ad00c62ce41328cdd04ea338c0568ce1063604e46738413054e337c14d8295057609346dd8653037a053c65141bd81560ab40318b39054e337c14d8a59055e33942c681d11205039e05582ad00c62ce41f080e71206328a073c2ad0156018c59c827519c604e467383f504ca33740568ce10636104c2b98dbb0ca6039a0a7c2ad0156018c59c813919ce099466e841304ea338c1fa80e786ca3352056c2ad015629641578ce5054e337c14d836b064202f4056814f10a102b605582ad054e337c1578ce514b20a6c1b58321017a018c59c8169009202b414b800700d603dc17240ad855a02ac52c829b054e337c1578ce506d60c840b480bd1aae0fa422a82eb0652152a031c139055a02ac52c82af19ca0a9c66f829b00ae018c670836b064202f4056827b05860a4c148807907d20c9c0b440ad817a0dac76e8aab064a0fa44fa4063855a02ac09c8ce701ce337403189f318b9018e05582ad19920ab4055813919ce05ec0738cdd0042295452b806f00c602b401f823b1b76156416f8eb681cf02ac156823b05aa008409c8ce714aa295c1538cdf04c20b0c66482d902fa01bc651803d00c602b416e8558815b16b45058c5c80c700f40d58415089e01bc0be823b00420fd42f685c90c92169c2b88653037a16e42b2806300ca11040ca80ad0136039a16cc55d196d094e01f8413047600841fa817d00de113c32485a70c06159416c8eb6827302ac156826319ba08dc13b8b39007e00841398ce314b20abc67282a719be0a6c664817d089e04e4651841d04a60dac19080bd161233a41fd8cd5167615c46dd85ab0ae6121c581425381560ab41318cdd0272328c20e8277167200fc010827319c6)) (q (ReplayFast.packedGroup 6 0x71471b43ed84ee09941378cb1195632a40e6c413046e28ec2fb85c10bda073477d41bd87ca06046598c9d089e2e84623802b037a023c5938b1d036209b465482ad0d061b1c2a7848e87d712e41c9852487cb06f40c783dd80261cdc35786e50eba1d440b58762878f04bc28989f485af0e6c786401383060604105800b002601ac58e83df16b60b5a1e1c1a918b10f0626b83530a0d0eb664e81a519a10e265d081a5176508f60b7823c803b0c0c00e428785420a1a1a8c35116590e1e019874886f70fe432b437986ba3ce21b4c16f17390d460d68d6e8457379c20d41b7845206dc1154201805a3af20dbc1b704010bb60d38c4c85af0f9c22342cb8872120a129c0f71ca9090e6598d43034a31d2120ccaf034a34da11fcba11726068c57b41f5897214920dec7170e3e1cd439586df0d4e05ae289854f025e05b44fa41178a5614b4294411589fe152a06dcbef0cf62cec59e408b804e1a0a00ec30705e2357200cc30306020bb46b04015871a0e841ca89a8801b2d044e1808b06b200343a08b411386022c1af800d0d8600542ab81f5001a05ac39f80e909f61b8a006cb411386022c1ac8b41138600340b5808b168207d41af878d0d9e03a406786b90efe05c408a85930b0e397c382400d9682270c006805704e6022c1af81f5185e2c7400a855702d62d0435f870101d2033c753400d9682270c006816b01160074617835f04ea09cc06d8b1d160a033c35f4015802a06f41f2819f0e1200646df808b06be09dc0b58a58803309040458b4100320d7c1ac81f50e1208fc0b5878f0f3a1b4426880ef022e163c39685dd1e6109060de875e847f022c5a0805700320d7c38486d100c21aea11ec3951c0d05ae045816b06b21b4a0b5c08b02d60d7c369416b82d62d0435f86cf0d421b4474f81750aae391c360416b81160fb400e83e503b205ac26c80fa83eb283c04541bd811613641f6801d07ca293a0b5c16b0dee085437c416b843e086439c41458bca16ba09bcb3303ea2c8a045c08b05a205aa045c13701161d9a09bcb41028a04dc1c981bd0c7a198c31f86791912155411e82cb1bc908f611f824304a635f41208b41028a04dc1c981bd0c7a198c31f8679191215541e083ed07ba12ec11e82cb09e230bc37b81b303522cc4661857517d90b2e29a852484a72d040a28137072606f431f867901161d4c2658de504361bf2120cb41028a04dc1c981bd0c7e19e404582410ea6132c10b8de484830f041f6801d047e090c6be824103b22dc2120c3ed07ba12ec5a0801d001a0d8459f416b82d6022c3b241bd8aaa0f0a0b5c14507da0f7411e8241097604dc25780d6826f022c3b640d794922f146ac82a7177d022e0458137073a051425783ed07ba12ec5a0801d047a003412181bd04a630ec4a7837b01ae057c08f8e2d02d5094e5a08253079a270a129c08b05360eba0dec243011604dc1ce8145095e0fb41ee84bb047a09040de8d811ada0a845e341bd81160a6c1d6408b82d6022c16886e682d7022c09b86e90dc21bac36e8e450d4504de377808b826e0514045816b037a1e840b78b410aaa0f1c31e8dd71c0e1d3a0dec2d1011505ae1ca82d10f4104de045813705a2292a09bc145095e04dc2a685130a4a1a3c2ce868b0cf204bc5a0816b1d261b141f584f482d705ac361413787da0f7425d8513028a153425785250d0a17a47528755047a090c53681c3185e082c5f6813703ea088437c408b87da0f7425d8145003a08f4006824306d2094c1d6808b0a260b2c3b881bd1e56214406b83510edd0b2e045851304a60eb41b483ed07ba12ec0a2854d047a090412184af1b02362c6b6852505420bf4754868e8117094c1d683690efa022c1f683dd09762d044a7879b003a003412182cb01ae1b5406682d7069a1e42165c3ed07ba12ec5a0835b129d094e129851306f21df2129c25306d20b2a1bcc44904a50da61cf83a10ef90b2e0a2823f048611243be854d095e14943428de70e421acc3bb86ff17321cf451486b5028a1df43b7854d095e0ed4577425386f2142c12941bd828a06f43ba4253875e051411e82410d9603040dec16f053a1df20a6cad500c904de38d8739031e1bda045c145168208fc121808b0f3a1e5c39686bb029a0ec409b808f02ea1e3c0de8d7d0c8e1d7c57189f30da1022e25b84110f4a08b40a28b4104a60ecc28c808b0f161ca45d586b90a82193c1c4808f0b0e19ac31b848106d21954153878d1386027c1aa81710d9d022e09b851907661e941168145168208fc12083870786191c321845b0c9a119c23782cb0d521c2c045814d02ea006438e872515c60d54360445b8992132c38e856d0d61094e1168145168208f411f824104861e54393845b0d6e0e441d883c3011e29cc2378175139e18ec3208df51bce192c2c382a7055a06fc28b80a11a92094c6a844b785760b4a22dc23f04861324265875888231e94116814516821e143c38781076205341c285190eae0f0c26586430c9a11bc3914145828a1dec35e841117fa1e7c0ba83910f461c4c6fa44118d7a10443d143798482090c1d7837888232ff43cf8713028a1dec1c887331e1a116c2ab8b4102ea0f143208587047a08fc12089cf011e391c15682a701420afc6a48efd046736e477c41458c262ff43cf83b10d3e2d0411987a30f4a1c4c25b863b0c82) (ReplayFast.packedGroup 6 0x320c63e82f118f50cee27889850676210a390c1d90b3e184a38fcd4503ca3362352c6a5103d1c7640881e90d451a9635288068e37304c63981e319b11a9640a88190b32208a351c6a30d4a0a9c1568c188e2f0fe4728818685230fa4148440994020fa4555416382c6102205fce79017702fc05d8168852f114c14b47138d3a162c74d429996120dac00b856105311156260859f0929114e22984548bcb179407c470f83de3ae2383c0330e0d1636732858d0a951c2e6e580e71af91c266b28c3506263642368c02d0da11c1e015802f170514661f1851885eb0bd46c3470592be2adc4894701912a10e444b46ff80122f3a365c9310d950fae2a883ea89430ffc1d24411894207521ecc55508210ba61b582b507b20a5c00b83db05d11bf61da8e7c8df7009c52e423984722d62039c17d00e51be62a98d7e8def0e645b7435786ae3902379c39d11551bbe3778c0705e6345a377c2ef06123032376c21511991bae5a282ad16a51ba646788f1118623bc0f888d88dcf153425884f28a530a9c29446e58dca2bec14f8afe8dcb0ab41508b6887230e443724409817a1022372c393072a2262291c5510a460f22134c25301ee0d5c13481268027004c2a5407980f20a4a371c05103351b8602a8b1c8d7b150c35e464f8c9e2a5c10546df9bf22d1236ecc6f1a6e06c45a646d9835a068459541d183a206622d4c2390b511b5617380da82032d3c69e81b118e1012602481008da70e541c988688da300c45bf46cf995231ac0d28d1c871306a40d78c48870b0e245c940b3870a229a00fc3d717e5006e00f801b01660492366cc8f03662c62270c4e118350bfe17f8d4a8d97367c70586088d8f236428988f08d8b154c27c46c39b06202406988248d8310042028ef31935182621186088d7f151c28246bd88ae04da35dc49f17811ae65e484eb17991ade00b80968d6b01440cb46b3809a067a0f3cc7718b6079c5ed46758cc6045a2d1c175149903e60e8819e8147075c07c40138146137c009452f8b4619d42978c928d630c4c5e643dd82ea0f7429a86188d5f13ac0e543259c0a0c92355c49f0d5302f45e046a7975e13a45d946a59d1230b2351cb8317160a7c5c243118d460c3c1888d208d47346c1898d408d430c3460844e189c21374009445588aa152a34fc2e51acd047608e81688d17150c2814101820205a233dc495002515ee2bd87ab01a61ea22bdc0cd019e1ee20a4c44d029101de03c807702350dde76d81670af5058e1bb81628a5301c429446758b4607bc0f18d088caf078c0f48cd68cab13945e8834307263632327c0f502d115d61d0857480a301440268168804700fc0d9810b00460192198c42d05cd043e13282750661013e027810f022204345ed410f962a043c580404f9dee2c62001c003009d05de0018176822b000c08a46378006394a204c00308110efe00183be8c27000c366449f8006127a24ac003092918260018d9c8bcb000c7a14593800627f208dc0030235163e00189f0817b000c05e4049800601220e8c00303a1118600184608167000c059454b8006152a0b4c00302d115d62a68dc48adb0d1c06f426784ce0d14597452b81e61412294ce3700563b0221fc5af0abe10fa28cc3db088d122e24585ec8a170ab471344fb804a00f40d180648777001473f43b9806a0372001c3b91e22000a1dcc3b90776005427d8385071622aa27dc3bb077200544538393114913d62648553177513c619b8345108110461a18e2284670d0c1a2882e83973adc0d9823281f3072c07c832c8017002c20886f289b72e4c5db81e51749133e0f78bf8899b153c22e8eae885315ec75e4411899a104400587070e1e05ac21444cd80161bea25dc4d70a0912de2ab8482891f023c0e6445b87322dd2224c3a51b6a3b2a214c00b0db1109606981468823002c35243f1803e048a029c4070981013e029804e87db1114221801287cb02144a243df872e37fa1eec175053907360ba893e83970cac4fb84db03b506f6304825083070e5c41d418180463baa0bbc425085100360068f56826f00347a940f3801a3cf203dc00d00f5007e00680f28037003400f4013801a0fc2005c13707ca06040058c47037a0f72005c13707ca060c00d81810016004c0de8ca102ee0f940c08137002606f42988675196210e43a241bd8426086c2984013802604dc1f283ef03060f7c0c087610eba19d439b84bd087232940f282211a8904de0c1818116b604dc0de81cb0302060c1f28c450036002c39b81df01ba2f5a0e5c3e50306006c0c0800b0e6e07a40ee80dd17d106f609b818103062d6c39b83e50302060c6508c470036002c0bbc1e301ba2faa09bc3e50306060409b8177188e328464e8ba1196600ac0de8edb055a32a4137826d163906f62bd857f0b8216d42084177826e084c355413787ca060c0c081bd04260fb409b8c43188a314c0bb827704de09946288c49039a312a0bbc18107ca310c0378c53030631140bb8b1d1622016c02f826304da312c6fc823714761cec2fb81cb0ab104de0de83ed07ca060c0c081ad08b62c9458e8137163e11241368a3b1651116e0d783ed07ca060c0c08277194a327c662826f089228ec65c43ed87ca06045c781ad035e2bd413b8ba2837b0f940c18181194232745d08cb307da06f2224c5f70bfe17042db84119df6)))) (q (q (q (ReplayFast.packedGroup 6 0xba62968534814f01bc1fe8235089e04f409d80210d06138431c86fb0a9e17dc04c85c1140e11bc241866f02ba029c01d816684930ba41248007001210220a4c3ff02910e361fe875a86cf0e341b3404d809a066a147c2450da1025604a828e89c30ff43a943e787ce13822b3c3451d0515060aa8644845f08bc2a684cb0a810ea62e5818086e30dc463f431f8fd20c7c3f14111988204446118be7171a142c2b38c3f04ee0ea4587456798822f9c0888c23171a1eac28543a9835a305a1b1cdbd07520d8c7a4411184da04442b34149854e01c453b8149089a0a9c3c8838f0d0d04466208c17187e2e341fa802104ba30ac3d381b309de044432c456784de2c3a2adc1b1007e00942ad81870ace080c21f81710b5a154c51e8f4a8f5706bc60b47a784d630e23d2c1dd00c51e8e01f8ed51d6d073e28b81cf1cd9030e1b180c28f43028c173477587ea19622aec7750ab91e76289845d12a11e1e0d081af0f0d1e6e3ba81e903ba2fec1778c008f330a9c6f080711d7d10ae16d842a87130e24367462b96aa079459b45e580563b6a2bec0cd019e215221ecb670751103e66381a319350e1e70983650bc906260b281248157100c01281eb035a0622031c063194e31a41c381a3034a02ac5a1438798d20e1c6748d110a162e9a1c3c38704ba33ca1c3c063194e09b4687841518d234441ff83870b5e157c2da85770b5a36ec1358d0904de2d0c2be84fa870f103c6878c69070e1e6a207cc69070e282c674826f16850d0601a811f1d6902ae13b8d0e80c731a40558d0f00c62d0c5d38d1104de33a428581af19b5018e20780ab1a1e31a45328a63174e1e7450585ad1b7606c401283f902f208dc209803f077a080c3cf8efd1d6e026c04c855308da13241a080e900da19bc3268e9b0896018c2d5850d0d0d01b6315815d00da0c72207c0ab1a1e31a42078b43087e1e72207c0ab1a1e31a466d81af07f2240c2078ba7146e16bc2af843d09de1e6221fc3f9036210fc505479f87f206c401f855a8f3b015467940ab974e24c45a18c69004a344402a8cf319b606b453b85b50aee02ac1398d088f3709b4674479984ea34222e3c5130b8d1e5e216805515c91e56161827a8f2300ac7678a368f1f3af472d83a486530ca40b4478d88da11bc48d47758f1a0c243ba478d98f60bcc5ee448b8476122a1b3c13106cd076639281d9002e011a08bce01022d19d633a866688eb114c23a41bb889e06ea3bfcd1b142631c220fc6bf083d1b4638386d08ee3369468d8d2d05de34d205ec0bd161113de25784f715bd156e012855a808f011c04b42ff86260bfa278c4f116c114d629a84f28ddf1bbc4ec468787fe1a1c53b44a385da128c17544f18ee213c2372c6e50efd1e2e71286c48f1301c47a4478797e232f417e8cb88d831b046fb46fd8a3238c2080c6fd0201193e1ca8368893b082c4aa849d0c9d0dc60d08cb880f30dc403c451f88ee147a3c2c7c50f9211743e64781987a0ab45c4477f96be2d5c1538af8814727dc05145a38992168a3becd2103ca33523bdc3b1076a0edc4cb47599206138475846d38da61d6447843f180ce0fc23bbc35f097d1dd61778bde8ebf0d6428346fd8ebe2ddc0d78b1a89bf09dc094425989be09620dbc535036d13d61da84f48d7b05b44ac41bd846e06f22a3c5470d790e2e11786fc816702cc1c5456f8ade3a920dcc06f1d7a38540dc4771860e3232370c6e104f5096e5aa8b4505f62d2a0e9c27b059e096a03dc07b024d02ee05d81d284b30964195476f9616080c613412386b6048a3b6c25d04d627da09bc1371d0d0e761ce839f110d1ade29b8df481bb1a542c986b701b91dae0138031160118de41580611169114634a819685ef16b42e0845085eb11bc32642c982ea294a0eac46f08da22ca00ec1d30c6e075405d82c90b3d006600e801905ea0c3417b42f580320bd46b4401d918e00746b682ef1b151d9e21c847e8ecb10e46e7438b91560e2c45240138a86151c00947638176076a17bc2f71ab5058e07f84e302c635f23a9c75308bd13861eb83e107c62a3c27047619c122d7c1578af88ebf06b40d98c94801b00341c0475d9e1e28b429847598742218a276c4ed09de2f4a324c3910c92263a3abc4d715411d5600880970175085646788c3042a207a0c5c44f03151ac61568b5c8d431ac45c343118622301c3508c168dd71bac57b47539bb6091a3a4c7490ea60aac1568d3e8ea72ed41548bb08ea3009c0198b148e9f3b8c1a28343108d1d2668f8d1b055e2ea23a2c2eb1e75062e1ff8dcd03151d065aa81ef16091cfe62e81e119051cf639e81eb03c22c4a39ecb4303ba2c8239dccd518d607946904739917e235442d88e30b32238239bc53106860d1c41c47359a32389c63746a998ae32740d18b34828b089c0a2818886530ca435446dd919e23bc10b88c2833f03dc4fb8f41033d1036042840c89471b7425184f10e67068459446dd835a1cca23ac54b0b1e11d2028c05101f11b666378a131a31058e0b1816885db0bb478146cd8dba1b340d786d88e67069c6fc830718a91cb60d681a7189d0cc61fb83fd1a85075e19881d68e5701840b88ad88d4f1a9c5db46d9835a2dca176c6d905d91ca665a8c7680a71254029472788de3882176c2ed16311c9605d81d8816700541c980b28e47034c067880c89e3) (ReplayFast.packedGroup 6 0x1dec4fb8f2112ee259c52d81c51285035606a8137049e182c2db81cb1521093e40f82908397035414880d514360ffc51b81ad14cd04de06a8a91151a3b3430585b707ea286c51b81af14cd01d603a8a4681ab02ac71a829b056209b413780d50c1618142db861105022ae409b89b681ab3b3440f89c4816b02ac05a89cb01aa275471a89e705360ac412e826d13b6275c4f2825504fd035606a80b501b2272a06ac0d503960c044f041cb81aa072c3168dbd049e0bbc4ee424f816a272c05584971dde276c14f89e68397072c4f2810301aa0ed41d8834b09de274a0e5c1cb04c6275a0e5c103039626ac127862d1b763b341f7424f816a272c08189d301aa092c055800b066a0ed41d8834b05de13bc4ee89e516d6125c2038e871dde151a0e5c027103e182c2bc81ca81ab277c13089d705b226ac013881f0c1615e406a810303973b7c4e981ad139903564ef824f01560a5c14d89df13ce0aa44f0826113ae0b644d5881f0c0e158c1e683fd016a272c06a89dd03960d846be85bd13a20c0e24880af05c1072e1da84e50396274a16cc9df016a272c08f80d8852f277c14b827513550a5e4ef827313ca285c2fb8dbb103e0c0a05ac297016a2784135830f13a90a5e05a89e1060a277a05ac0b513aa09bc136825d04d626ac6cd89e5139a275c4ef81b11d9a04344f68ede816b0bf4018830913ba277c12783f701aa0a6c15989e713b602d414f40d58156125c13089d71d9a181430889e7053e276c584836b1dc2005c1918296815702ac06a89cd05b209bc4d542d981aa02ac13689e503620354055826d13ca0b644f383fb04d6277c12e84e913ae3be46dc881e815703544ea80ab01aa0b6418689e0852309dc4d940ab8522035416c89d501560c4c4e5424f84e62792055c0d513ce27341a089dd049e277c1e683a713b60a7c30a85b701550e9e1b583a687df09dc4f2434181aa0b6416a8840860709844eb429181aa0b6415989e713aa276c14f86150b6e0c4c4e580d505b20bec18389dd13be2734055c0d505b2274c1a080ab135509567a7860e82670edc1da825481ab03540998a91049e2b5c139840115cd093e18382d882670b6412e826d04d609bc5548ae715ae271c2748203145d035616c80d504ba09b4135826f049e0bc40998a9b13722b1427482031445093e54f8ad3137a3b3430585b71416289a099c3b706060a44099824f050618443174291876e26d44e289c11d9a09243028f29136d093e181830b07f60edc1da83b1004204cc1418db708ca183c25786030696016412789ff006e0fba099c3b7076a0a442d68dbb02662a641248aa287df0fec1db83b5076236dc257834b02063ad2148c29115ba282c515429184922ae409bca0b1441035616c83b7076a0a44139827704c61abc31c89b314fa00fc12786050c220a0c540830b05e20c0c7ad89fb15062a247838e1705660fa41ed83ef140204dc06a46af8522098c13982d90d5e0c1c54f46af805a1eac2fb8dbb05b20a4413b8273103e0c1c4de429185b20a44546802d10761eac55385f71b76207c4e282751eb10a4616c8291005a20ec3d58401060e3d342fb429185b20ed41d882911366099413a8a7d150e3b3427486070c620d2c18581030d5d0a4616c829110a3282c50d4291876e16b46dd8dbd1d9a0a0c53e8a8104c22a1c18582f1060627ec54182911511211e12e826315190a461618f5b1dde0acc14846af9b4627ea200c83b108e0b6420083b504ea214455489c70d5e29d2428c401050e00b415687ab0bee36ec7668a9910a20c34551485187660ec41b583cd0566262241dc84705b21004143826105b20edc1d9830710762b5c558836b05660ab4161897a908f0b6401682fb15921eac2fb8dbb108e2a6c13083071579211e766881f158a09dc4dc484185f6277241dc3071ea120466f88ecc869f0d3c25d42d995da0b6451847ab87fa3b1216cc7ab10222a544f482ad10762ab416c881e907727a44088a950f56142c0d8826315d1207e1db83b502650a7e14f827e902320441368ae890231eac1db8a0b0b5a36ec77e825d15591eae4e487ab04ee2ba23d5c9c913d209bc54a82ad12ba29dc0d78a7a8bbb177420d479b968a389c58a46cf84de04a21f8c005001e0fc232bcb7b192e1e7c6bd44cf8dde15743cd81dd0cae300a059c0b306e1079e29d86c483cb079c0f2811103c6018a0f2c1e5099d08a60978228871306740128cf4870b1eac1c243718d9e0e241b847c5902206840d78cc48f571f140d081af174502ce3d580b30f8a0ab4408cc990352314a3e2cb9b03522e3a3d5c243055a0e12059c1a1035e2e8c1568cc4802b00540594753873605bc7488de31c51167e1878752893f2f042cf849e8eab07740f48c048e4707ac08847218e42005c3aa4623800e188a0f8c8e3119a23540f888be8d93036439186c9097e0442391c0cd0e4620da3d3c307061204423adc1a51c4d1d4e18681108da300dc78b42f584620bd22cdc80701a6205215ac06f0f45092615a82488297101401681870b6a0ab42d88dd90afe16b42e0814b040205b41568ddf140e3bec10083a50742153c313859b1b9d1a1e22784e08d07163c28346819016215403087b88c7309cc54345a58462169451445dd9596173a2e5c6650a6b379c2ee8680881311bc0e042cb8aa60b2a0f9ce6f03e5)) (q (ReplayFast.packedGroup 6 0x1473840af800a0572055c0050ad1025600285a080eb00143284023800a1932009c0050c950026203867a800b0014004807500460f3405780ab0026008c03a8095079a00240028a0506122af2057c0af05fa2822057c2ef00090256159836b064202f2011c005012a02bc1878acf04c22a8c0588add1d9a182c2bc80b51382008c53840b5800a02bc187809504ea2b3a058c005015e0c3c04a8273159d02be04a8009000a02d45068a09055609844ff80b1015e2842058c00507ee02d40168811048d02be004809504e6282204ac009015e0012009c009000a025400980af86120c045064013812a00240028013156a0c3c5014013812a02bc05a809501620a046de85f70012001406a82730026284206ac095000a0c3c06a827315b9035604a80b101a902be0048005159e0c3c504409580ea0f3404a8ab100ea0f3405740d5800a0fdc16e40af816a001415082811b7a17dc01687ab15ad0256002830901bd01d61d983b1012a22941db8999016a0b3403a8988812b025405782b3053600240028539076e055c0a8853307620b3407c899d13ea284c06a80df0612289a06fc009000a02d45018a1507fa0a1a06ac3b1076e1dec1aa884b019a27aa057c3af012b025406a80af01f103561d880d5015e224a04ac0b5000a00b405583b107fa0ab404a82d31126262c3fa87ab050e17dc6dd80df05fa04fc5608ab5092e0dcc1ba82c5058e0ca42a540df876a0ec44c282570012054450189ff058a0b1c40f873902c61c1204ac005048a0edc1d882b905120252057c009016a285409f8ae080270fdc1434009800a02d40048013018a02bc06f83b10156129429c815702a214cc4c78d291125037e0048005048a0ae407c8383015e031405584a50a720edc0ab81510a660ec40a1859d0d1e1494166899c815f0b3c00480c50156129429c83b702ae054429982d1015e072a058c005016a0a841558ab4815f001405a801385420ab455d40098026002470f80d880270ec400983b7012b14e40ab81510a66250c44e89f51339004e00480d5015e04dc05583b307620b0c00980951d6635f44b64095815e0ec41448dcb12bd004e16182c7058a002406a80af018a001412280ab076204cc759837306ea025414682890ee6037c00980b109ae118407e80350f29004e1d88773015e02ac743811b0026101c3ca40b18762263405584a502a214cc058884281bf031405584a502a214cc1d88335022a04744c680df108504ce161800901aa02bc06280ab094a054429983b102660cd40ad8289033a0ccc26b898d01be0d54421419d801203541d880c5015e04cc19a80ab094a054429980f71086037c1a9898c82b7002406a83b307620b344c44133815612941d981510a660ec41958e73065a28cc2a1815f06fa269c2b6884e815f0ecc1da83b10ef6261414489a48013002416780ab1de20acc00280b5076a0ec40578133033a2612099c0af00120b0c0558ef104a902c63a780de815f0acc0588009058e0b140ad80c5023a02bc19a80ab094a0ecc0a8853307622624421895f06de037c08a898c815f02ac00482c7056602c408e82c31de204dc00280b5055a2aa45648a5f06061884301881f0266271c65f8a40801302ac77882b3026e031405a8005005a08d41db83b507620024127827f0f0625f4156829104ea09cc5548ac914be294457389c7015e0ad2148c3b1076e39cc519899b10960d1c56b427f818a02ac778824f00120f3412ace73097d0676156819c849f02ac1598261000a02d42528539076e055c0a88533033a0ab40e5c88f1a52260a0cec00515920bbc56b415b81563bc40ad8009065e09846be4009816a00243bd415b81563bc41618d7d056602d41da83b1059e26143ff8085114504de79080aa81ab001405a82ad05562b8203ac0851001001605a8075000a27ec1db80d5059e0b440ad8137111d056e1db815b113e2a4422e88a082b70edc04287fb1eaa1ff206ac3b70762035444e813781a604da06ac3b1059a0354449813f075e2a2206ac3b101aa22a4548845d115503561d8808510063d544024009876e0ed416882cf113625e404287f8800b01d405a800505360ac415b800901aa03e409f8ab50502183c301881f04ba2a8a07cc3b707620b44166889c81ab0024158829b14060a043078603103e09744ff4009801209bc4d64009856e09bc4e0830504d626f2002c26d04ba09bc29e815102b614cc5788005135a27fc50889eb103e00fc0d883f90826182c6dd85790b6e194c032819d1b921102002c0d504d60974055840b076a0ec40028a1f144e0bcc40f810d1446181c318834b09ca3b0a002c26b04da09741da83b1000a182c319881f153e2a9c086834b09de29aa002c0ab1b620024002826b04da15e47978ad305e604341828ac509f62b7420e8ee706da28fc3b680f881ab09b412e826f138a26bc4da8ecd0c1616dc1bd89b080eb02d406a807504ba09944d98851108d01d612e8a1b04ba16b46de807515020b0c13289b3108e0edc1d881b103960b4447241cb84ba16b46de807515020b0c09b861f0b82291c0e5824f1df62a42127c0ab1e42295c0e481c705c20a6454141cb84ba16b46de807515020b0c13083b707622a2454882af079e25f209bc3b70762250c16887e71272021443f40d581560edc1d880d514fa09ac71a82d1059a) (ReplayFast.packedGroup 6 0x154c3b2403f84da00fc3af84d304d609c4284403f84da09ac2848e3502ba09bc094825d09ca0f0419d80390d9a013c01f810b03d21dba01fcc351aee363c5b9803f1e0228e2085c5f5157e16cc5b18c270bce042c113404f809e32446428c8f16323c0432c420b8dda22fa101c039061200020ecc1ed03d62f920e4c20b09ba2a3a0e3c39f0de5071654780ec834707845c841819cc603720bbc69f05ca30841858d7281ff03fc5128b1700422e520aec28f02ba09bc578415d8e0e2e540148bdc82a3078c78a8b36826b144c107862681d3205440d8823102e201c40c83a3038a15bc29340c7825e3a3205fc1eb09d62afa045ce61031202fa036c4bf17a2044201cc06d169a00e413b8d368073333c01c8baf00da2d3469c80e9089e31bc015806d169a09bc2708d18807331bc1fc8baf199e01bc015806d169a00e414d8d3908ee022c0d2843304de346436c82350f5602242fb85ff0b8217b42c08efb140e072428b85e5083639dc114408b8536054439a4039818e0b3c09a808b1a3201b45a6827704ca34e41988d371a4600e42098ccf1a3237a412385f70b8208d40368b4d1c1a17b424386d903b2072466b4039818e04d40458d1902ba0ff46f482470bf637642fc855f0bee36ec11a806d169a29bc167827704ca333c69b8d2302fa113c1d2841308ee16ac0bb8441007206040368b4d00963c920c0cf25031a0e1c0498916807334dc30d8aeb130200e41c38cae82bb0ff46f482470bf637646ef8cce826b01b45a680e99be609146ea40c780da2d341378dd500da2d3413b8d391a6e0994691841304de34641fb82d30576057463786d90e6a287412085f70bf217ec6dd855f1bb209340638a1d0bf637642fe81791a6e0fdc07484a1199d03a60368b4d00960fcc22c85a7090e12b469d83870979031e3fb898b0876168c1e8408b80da09bc5a6406d80da34dc1368d3918de34646ea80e903461b645d780210f5617ec6ec85ff0b0217dc6dd85c100da34dc63783ff02f2098c691803f018e04d412883d30832105c045845f1b66153c33280b51df6333a09ac093140e333a063cdbd046a008422680711dfe0e3451a82831d920a142ac809b08da36cc0638135071e39ec33740e99baa1cd2036ca6f1a72060423c8477038e09746918baf18de0084209803f046e0fd40bc8a0b077a080c3cf85ad0132026c6dd8eb7099203a4036867f004635542258488830306040e3cdd5085e015c366873483030974691843f18dd05de263850d094e15340098a4482a30adc158815082cf1a2c28e851b07d9052e3158b14806300cc3b5402f806200bc530402783de055c01341318ce222b2076c1eb0f49030e2c7817704f502961528dde80870ffc3c8402784da09bc12e826b1a8a2d5463b80011a760434692803f036206041c4857103ca36ec54287a11a65000660a8bdb004e304c1fa8001180e09bc0618b04804f00041368c06800330545c08245004e029401680ed18262c141328c090f5617fc2c085f71b76170420982ad07fa27e45ed875b02620944000804100860224043816d0142160c055812f1df62fda098cbf70126281a052cb05014a0e0c0988265181104c603882ad005a0ff43d580890bee17fc6de85811e920a0c77f8131057a2862076c24504ee009c58240a5982a02945828bdb07fe009c061c26d04ba09ac6098c09181e03b42ad402797b62e04603850b0362009c60940a5982209bc13a8c070602303a013cc07004e2e045fb8c15055a030a013cc07080a10bc013823517022fdc60a806f055a052c3d58a130df617dc02d85c102ce3bec05281c71e3e2fe2061ca1317b6044420181e514da0c4406180e71815030e25c8a6d018611220fac4bf1e1e0364088419f868613da087c4111c5e0142004c4fd08a6002207fc02d004e00cc579406780ce055c3a04067962a27bc580401d80ce224400e8339003a139442d8701112a03fc033889109921b1433f867d0c8619ac3dd819f11260b3c37c888e81ff007442d822110f9019e07f880d00ce3ba207fc89501fe224c3dd801d09ca216c380810681ff1eec00e834d059e223c44a8255111203fc271810f1b3e07d44064255803a22542a982cf111e1394265885b0e021be410d866910fa19e425a84f283eb1cac42d401d90b6007444a87bb02ea155c4388e47072238e20dac6910d39007644b8893112a007444c419f867a3a7a00ec85b003a0cd443e888d079e144c1c1819f097238420cfc68d0cd61a1442d801d066a22342a782cf111e11b46d980b5085e1314283401d833e0074406419f8f7621c40b88061011e02842ca888d033e21f200ec88d10fa216c1bc835d1112084c0e2801d19ad067e289854f14aa0e0c0fa406780ce0d540da8265033d06d644a824f112e216c02b842d1112086c4388535031e16fc0da424f84d20f02117c8f711a6085c46441cb8afa166a0cec5030d1613640e8416397c20c4c649415d846a08dc6a6415b816a2ee2012c0251de9055e0f487228233379c2f48e8f0811041e0ba855500c20d241128eed1c7a046429f815902a6041a0a8cc6f1a6a34e45d781491a4d04de6d48e9e800b001417a4133800a08ba08ec0050b49029e00280a680db00140364115800a147a07ec0051b4103e60028e1a81bf00146e040d5800a2b8a05ec0051bf502d60028eac8163))) (q (q (ReplayFast.packedGroup 6 0x113c0528b45055e19b40148b551c6a00020ddc1d716a202945a28037000229dc2d7855f07fe06ec0528b4504ba2d1c77c84e5097d075e052826d168905260528b45056e0ac45a78149169106ee0dd8b54839f0a9c3c441bb84d60c2c01c4029827e00a475e41379b5e052a052cb53048a04dc5aa80330dd62c5405283510f3504de5a286eb094a096c58a80a503ae052c50940a58dd62bdc052818d168a00b41fe82470bee17fc2e08581166a281c2f28201011e10240b68aa4814b1bac57b8b45162a2cd401683fd014a062c069800101b204d634a8253032d04060e383af0201038e1c1813503e225d406ac54d0872035429d85370cee13ca06ac54d090619a433386790cc60aa2055c9bf0c3a185c2ea86650df2258c5148916807700ec01e8e4a80e7128c149405d88de023c1188175159a0af43938a73026e18ec323805900ba379c701841b089e01bc0558073025a10a2055c0d50156065407185ba825b023c096414d807a0082096c12f025a0a62075c0eb02990086227806f004201940a685710b8216ac0e781ba851f1a5414742c78d1e30c2089c33f022620f418e42b58732021415a864482c31974566853b0f15057e0af8161024a0efc70542c58c6e1f6a10ac16d042902fe0d780be82971cf40a542c3853a32fa0fec6ab17861aea00ac23103fa07fc00a4137826e2c0a142c8c10f7e0b24461403f80720a1401f42bf884e184a15ec9371d3d0ae635384ed0d7105060a082b582aa12120c2c751030a31aa155c4b10cfe1a3c154c2e91779072612981c884f703642bd806c8483039413d40f3866e00e204ac35d09bd01de118808f012900c61d68c56805f01dc2748240804b00c4012802e8017002c079429f801614aa03dc00b00f5059e0058166853b002c3ac420d98ee06c46a2406b963a00240358b55041a2c82035ccb500d50a4e06388bf11921efc098c13110a9086610c834e84cf103c5be40b981720ee212cca43032d094e34a83e70335092e4a68e48843300243ab40a780de0ab41fe80a7011102b668f80ad199908560428e5c83f7144c2ba40fd811e01d407e85d503f6106a072c35f0d9e039401b859281cb0d7c1378dc2804f009c00040e381c603942b241638e121e9c16f40cf819e058c63e420d83422cc2105c02d0cbd07d635b852283e70f8c2118f1282d7172c027413995161364004850481f7002428340f78172127a074c06f1cce281a067c7a717ba0c2c641407780722a4c14384eb053d006e01a811f001601dc163801a818304e43d3852e80d73c14394405381b203da01fcc6303c2324a004c0090df9005605785d30811003e22e83971585001e007800700d5003640780cd019e2202004c03f0ad613f40048273080e130422a80d900a6125c1678e0f08ce003420384c1092e002413982cd01b210bc13b81c7075e005439680c704ce03a45cb8eed042901c6107820b043e0864496403f89fa110c2038f1501f5005617c8b0c801b09b437740098dfa002c13980150886101c004803f04c6094c5b5827704da1b2c0064015807e09cc22184fd04c6094c5b5827704da101c2a286cb001a0b1423a400d9c16002c006843d0396005406082b90e721dc4176872d16da0bbc5ae403f84e6137a017c02f17b9005e1b58b09002e0a4a019c273006609b4375403380e2101c019803f088e05ac761825882d738d4094803f130e00e2019cb4515ee2c54509803316a607cc2ff85810bee17042fd83fd166a376476d8ebd1bbe0e940b58efa83e728ec57b4071853609b45a28af703e60acc5a98b4900e20b4451d83630bed07ce139803904da2d141808b4e838b07140ab41cb887a29520d9c3990909051e2968537090503de3ae81cb022103be3da87c707361f32065ce390c82161c0ba869d03662132063c0cb018e2192065c8f5118a032c41088ed0ace236a065c865118a1f240b680cb11d6031c4768337072a0f1431e8dd71c0e236a065c0c711ea23144768551072a03dc3e4816d0196089c129824b1976239c04882c11d2214dc31e866307d5032e25c80d3072a1f240b683dd0ce60a741a182170c7e18f428785d911a2176c6eb84e303e610340a340c78f9205b447a88c511b6031c113854d078d031e065882111ea236c289812f045a23143e4816d06ae0de447588d1116e03bc063808f015e17ba065c1f506b207d446280cb11b623d43e4816d079e0e0c74e8ded11a2070c26c8a8b041a108c07d41f5918a032c08181f4854b11b42ab82be854304bc28980fc853f2f341568d68848313bc69041eb993607ac13b8d9883d7351c21781af04ea0a1c284822683cb0e8c1f241ab836606ac102406383ca018c0f58240838f0e440e3864881e703cc28342238446089a14cc41b1cd206fa14bc5510a823a5a148c76115fa1ac45bc428f80160fc20e4c1c904210a2632b8d94850f38141928038850b03b43b44043854e010a083c439020d0a0626a8682804b00cc012427f846e1e8a08ac479022909a6076877c84871f1412142558f4e1a82128c49b065109060f081ed17b108d60008235035e06a45eb423597c606845f840638222018c0ef81e48453059439241a389b603b40d18b9e844f23dc3e5886711e605b42a78531078e2372085c4a50a9e042a107c849108a007441b87af0a9e0f1c41f410b885e04542628500809f) (ReplayFast.packedGroup 6 0xe541d7816f00a237fc320866b012a23240278904812b139425f8051000612bc32a80a904e611746ca8439117d01c6028800302de0e546ff863f0cf20d0c03880798996086c03c407180e2232203cc4390d8901ce22585110a2a1832038c4cb000605bc02883951bfe18f4331861903f6086c45e4051800601444ad406d810a06ca028c7430e8e1fb449a817f1105011e16688c0805f0364017400392ae2204001893b12a61fac33889008007011c0018050808f1fac0b68880802b144c097822d002a07fc0fc80af1c310056289822d00ea011c2f881f71d49000e461890112a61fac499809108da000c03685311102255c097854f0a26005449784d90162160c3328e750d3901b623682cb15b219940d3822a8007005c01487eb000620e403088c28007254c00185310aa6005c77489490992230c21c806d066a13e433e866b1b9e2402036c8c3002e000c29889530fd6367c4978f351201000e0728881002e01241af80031186382c3f5816d12a63ce40938609125e24cc11f890101c204bc04c811c8007005c1af8e0b1c26090412780c300060a8c3448aaf1275014616689428093005c014404782da0a82006c0d909ca01b42bd8bd1001a1cdc2728f330872014a00dc0d909ca01b42bd8bd10aa6006c06683a102da014c02386c30a2607ec097846f011e1a1405e8535098a02c4419401b90160364272806d17a2014c340843917ea006c01482791a89011e41a80cd10f500be2b9806d12b5001e1ac80070023150c07d83ca800f0d640088073005e001a008c26d0a0e14242698270800f086452a82cf05a20d6409c807303a2001c140872100220024222841f03fa036a008cb1d03a60a4c0088050800f09dc00b826f000e1bfc03880470166012414980790e3901ce1ac813905a20b3c10c80950526036422880f7030203941df86e1001201ca04ac35914aa0b4416782190396036431180f701ca057c04a83810a8603ec0b340958b1a0a54269856109e207143a24051899e3b9c060402f82ba04e42728103024a04a40c48095179603c402b85071c261424193805104a200bc249855d0f0e05140ed84ce809b05940268210815b034c32740a9897e2f446cb402388da02441c584d10256008c1bf85f304f90056237808f0462005407e40a588de0b5a01ac26f006a09d40674035802e09d401a828704de02942778162814b058c0d784eb1ad2142c12a4035802e09d40ab85090a61005e02b8017048a09d401c802f006a02e4175403580ae09d40178035002e00e41778daf017234c46368da302be046c5d6850b097e307416d86b3195a00240d28d2e81370a2c14682d28127310c1e18030807700ec0154087829a102203dce910c8219ac2c3839b0a9e11b40488e99109a0b0434e8e9b01021dd202aca3b0bf637642ff85810bee170415683fb061a082c77d8ebd074a026c6f64045882a00f41d484408087055c0ec8c9a80671fc43f587b90d321f92017c203002d00ae04680a08037031401c8203021a005e0148277006600a468f8c6b13c634740bc8017175200ac00d8001027e04f4666806f089e00bc02a8cd50152078c71b85ad0b6a16c46de857f1bb201ec68a8aaf1dfe0a0c6f0804304720114568407b9a2e346c132836b1a2608dc20985650b5601142468ca91a423ac438582e280ab00cc01786971a2d00be0198029003600ba021c06f0b5a16d42e08dbd0afe281c141808708e606d420d402f85aa09d4377401b806600a45d48ccd003602e468b401b9a3e113c68e8035003631ac4f18179047600bc1b88a370b5a16ac2488daf19a900be13a803900960bc46908387097d006e20982651a25005e0198ba9006600a400b87491a3631ac0158d1f13c6333475e878f0afe14842da8d2114ee0dc416d8902802f31ac68f801700360acc68a804305860dc200dc275006a31ac0158d1d00aa00741328d13082600bc38b8371009632fc00d80dc805f139425f802e80ab2abc00e401784ea00041c18c6b0056347c4f18d1d00aa1854330801705360acc68a844d00861e640e78ec908c60694288857f0b6a38dc30081e31c221a1466680ad023206e200bcd1f00aa18543058c6b04ca344c04982bb00f6007455780170ddd01ee01c800118d601ec68e40939a3a104c01c8001049a0a0c18c831b1a2a345c1b582e300f73484284870e80ab000463585b71c6e078c66a86970ddd00de0f78000806709bc014cb53162a2cd409b80a5168a00a4000803704d638d4158807b01b100a609b803316a20524252806b00aa2d1c209818d014a2d1457b802916920ac40c58a070126054456385ad0b6a16c46dd857f1bb208045a7826b049200e47698b4a831704dc0198b51082608dc22783ff02f202945a285c507aa121c1384029826e00cc5a88149094a01ac02a8b470826063457b8151158e00a417b4151814a2d14205815080530a9c227802b158e37f429485a90fde062c2da808f0a2e11e42bf8409005238cc2e64137829202945a28b55026e000430085ad03ae2d441a88b3500aa2d1c11b8413091617b45a58487091a2cdc12c876d05cd04de0528b45006e2d5457b814907fe05e4136813716a20d4456385ad1b5e2cdc59a848d089e01547638b4682932bdc0eb8b5107fe02945a28a77029216bc2af81bb1b6209ac5aa803909d23be412e8b468403)) (q (ReplayFast.packedGroup 6 0xa036c06d10e600cc21c80930186015c43c845d06b611fc6cf866910da19e4265821b0dce000a036c093006600bc0368047018101b60498033008e2492019c0930536030c02b87dd10ea01b4490835b059e367c0018221006501b604987dd10ea021406180570aaa05d41cc806d079205040ac863f018a177c79689090996086c0d5805e81931edc0b783991bfe1904335847f08ba1f82061c00304420122060c2cf123902ee1128439020e067c3f040938126002404a80c1012e014413a85d7017503060498277012a024c094801904da0024360856b01362c7c00180c30a32061436f84c3048e068c2fb8a9d0d51024e04a80c101263ac470586b48127026c00180c10126030c04d80171639030e11082131215024e04d80e51c2607441c28371048628ec2fb85c1140e00c60188093035e068464f40c1812e026c13a8e1d01731ad458e409581ea025412f8f2c81631f74030882c81571f840308830814705d40b980448037006c489801d12320104487401b8faa00740b689150136001c48b80a3041e0b3c1ad891115b2015c6cf89070006084c00d40a3922a1f5439582cf1221026e42987bd1172031c04d80471161026e04d82d11169026e3de80c702ea155c4298395079218f46eb8003047a22ba00cc27301460024222826d0022001c35f829f09760fa422b809b1e160eac00c40a98e921dfa051c27300120144136826301461b5204ec421045207ca04bc26101b2027409a826b0d2a188c1af835b023e000c1668273163a089c04b87770eba127404c82170dba08bc465859910ad02763bb813504e6047c58e835f06b6040c0e383af0eba0a2204cc029176e351c6908c77041a142a04ac0f50391009e0ab802681232d9413a8d7880e712ac0de4071843e000a023c54f08ba011a02fc3431e4e0f6202dc2ff1aea0bf46a740538e7609a439f4043808631d401b8d4680170f5c1f084230016007a028c0630005013e0018bf50445011e1d181e50cde1a3c71f40458f6601143d8800704f501163d987a90f5a01062cc80028057001c25f80528037000c1e78383005600cc00d8045005e0102022c0030036259479a891880670f3c1c1802b02da015c0198961132625fc26584b1122a063c23985dd01c60384062812280670f3c1c1808507ca178401989a112d20aac26581ab02b2054c35e4033879e0e0c019404192d63cd448e402f842a162c37c402b82da001c0158995134602140178e5c8057001c0158991133e00ce0428215005f16146eb84248057017c0b680070a9e00ac4c089630ef2024423689170b2e28a405584710b9e174c6f385df128a19945ea807d04fe120a015c54f08ba0f94163401b89620352001c003000e14c4015802f05a20b3c00d88871282251c10a85890cde1be4464401b805e000c00384bf0a62006c001800717a212fc019839d005e117475d833503d6367c147802b032e04c40f582668067000c16782d1005e001c298802b003a24e40b686c906b622fc47d8ad91e6a015c6cf892c805f000c003802f1c3e220c001802b00820214019404180060f34003802f12b62f4425f853105722f3413b83391ba6252a019c2d1127900ae001800700561efc29887ed0fe21f3c118846f0fca1e5c28984f50fd100ae3df85310fda1f8c0b587ce801b08c474f8a730c7e18ec08a86791b59000e001800d10d5000e001802b07260034443402b801a1ee402880030aae05d471c8e4710a900360018395005601440b78dff0aae00cc72388c90056000c1ca80510066123c006816f0aae37fc723846f0c8219ac25b845b0c76379c20d8415029e3abc2c38b391c0614c4118863f0c4a010420a814f07ea00f40be85e9066a0d14022810b004208ec18b4041872a123c02b816f1bfe19042c38b39010219ac2ab8eaf0c76379c701844f00de05f4723846f0c7e18943238047018a033409d807701c20484352403380060e540068531005605bc0288dff0c7a198c6eb863b0bd2379c31f86290d5a1fc401987e5025e144c75187530c4e149c70881c30af60324068830b183a093c1bb87e3063e1efc0208a28808f0e541b48315047604b2015c047001a14c400187cf120a00ac4568061104a0d7c12780f311fd011e0238051000623ec34d8904808f1f3c0018051072a22b406582cd11f900ae028800302de0e546ff86410b0e1f3c31e8dd7115a00ac38c87150c7617a404e80a10102055447c81431c86171c06480e88057016c015400d800605bc02883951bfe1904335800d0f7e013c3e7400d800601441ca80710686011c006843509663cca038c43108d62dba023c00302de01441ca8dff012a0a6c04c863d0cc607ec45e400d800605bc02883951bfe025414d800d01321bd437883430c8219ac2c3863b0c6a185c0548f3300e202c4231865b1b7636f4023816f054a26fc34e8ea1039e3adc039836681630144166828480e3000c028855708d201c424040a9872a12a42758ac316de11a4306409980060d0c320866b00a210e43b382cb1e6611ac23484af095212cc3a6874b0c1901c622682a5008d0036001805102de0d0c04c8161087223240288003068605bc04c81610872139425f8071072a37fc31d8de70c320034262853b117603d4108818d083622b204cc4e5097e000c028816f0fe212bc0068017103a3ba43f440958006) (q (ReplayFast.packedGroup 6 0x4c0d781b10051005600a806300120072012c01501da1c7a00ac0250006005401386d1012a3a2a012c49904e2005200fcd9f0d69006600c8518802b005404b80b700263c845478e8b0c2602541f183db083e00141dd819b06a1005600a8009002600940948499152e1294002800700d6007c3714025802a126454b84a500261ddc002806b021e081c104816905b60132011c0130dbe37e43994015804600540128013142600ac2cf81ad015200b40738a6c804b004c0338157008606c400081ef176e29e40538cd2802b00541398e27002600b4130802500020c4c04c402d8d460c4c06b40258026389c0158025080a061c2da85770b3e00b42a4831300b6039c6bd402d8b3e04443c082fb017e30940738c2880570a4437280e7160d008e0018157006e172200ac2550a1605da009c013002a00860818010803b1d5438d4015800a004e001801300ae09d402481af03ba07a400a81570012022c60240158026000c02b8049035e0684034829d1b5e077407680091949004e6d1800300ae004c0f480488027000c37f8057009206bc0ee8157001208d415f8c04801b155c72c4005802a0034002802b0022003c1a280c7172e11bc0c18012802b00140158862801b21a4002c02b0da6001401587cd018e23c400688e308b622e2006c02b000a23c43e680c71c72191c46f812f0e1a1c440088b97053622e402e80770212123a002c02b000a00543e34005802200ac006800f0da600740478703172e031c46c86c7000a033450c4005811e11bc118854f00b200842e985ef0d1e00140e08693036d00862ce80af020a189a00ec02b025e2362006c0c70082003c74886410cd6161c31d8de70736153c23780a5091e2ce40478e031d5e07041fa84151df6170c2dc855f032a110410e84cb0692003200ac0410f85004e06387b50db61b5c02e4007800e09d42848365092a09c413a8507098a004c1c2803100de090c227800f00ae0c9c0598371005a02241058a3b0d0e3c740b6808f014217dc237854f0b0617040ad4013809609d41c34007963a0674003872100262a2c0058198802713fc2158f1a800f001c1668100802300e4017800f018e005404a80130f6a21a436d86d710ae00441138859099605d4237808f0aae08c428980b50266037c07c80750b06174421a84310be22ce402280a08023004c01c80c7005e00543da8175001e11bc4348183003a025442b855704620d7c12780e500320b34283885910aa004442f885d098a144c2f58327006621841c18022802700bc01c8095018e00542ab800f08de004c272835f003214242838003094a1314010845b0e720b3401d88df025e02b201dc0c702de166403d88d680431f3407780bd0f85004e0b780c70aae11bc11380470076031c237808f00260e6c748804114fe273c247863b08b2020401e80651bce15c455981be8027031c047817b02de155c23782310e22234c26581930322017c31d86411bce17a400985870cd606fc0a38b3901423abc21a802080bf031c3698e38807705bc063846f00be023c20d85cf0ba6379c2ef86430b12199474f8e911672028425b84ef09ce1c4438688d300fa0204102803b01d5017e063855708de011e3e680ef0f82132c023863b016a1f0a00ac00f012a1f1c0638863011e11bc00188cf018e23c42a787c702da236436386e9002a178c12788e8808f37fc0634045810e380a01cc02f0d4900ce237808f139e3c342478eab04961e4a017c02f0066011400780c7104619c44034033800e003c70f82cf0706031c11381d5000600cc43484cd08ba12c433a4033818e001c113855300060a6c01987cd0f0a12c408b40338006031c047816d0ce2021404f85851bae381c46f402f85a2083c0038227012a07c2007c00f0135006e01c80970001003e00d8033001e024c01787dd0d361eda017c00f012600cc00d8397052e21bc3ce8874803700cc0078093005e001c3ed801b124100be019800f012600bc49387df008e21da019c02f12561f840198007124900ce00780931252155c15a8878801f003c0558049001e01c4418400f8066003c003882b1012010441340338066018403880488037011c439400f806600bc493882f00c205c400789231256153c036845d0e260b3c48d400f805e24ac019802f124e20bc0b880610e621cbc00d800f03060f7c1cb845d086610dc29d846d08d21e3431f89bb039a07d42c88629010601fc0ac808d0226247c12b80730466024200dc033005e249c41780610036017c0e682cd1d01017e017839b10ed00ce01787df000e1f6c3f087b700821f4a017c0c30066017c162802f00db0b4400d405f8066030c055806d00c2017c1cd880880bf00cc061805f00db030c01980a3016202ec022405f81620184017801b087221341668828805f00cc061805f016210e401782c5001e02aa017c0c30066017c030802f059e20a2017c0c3006602c402f8061005e202202fc0c3006602c42a98439008a089402f82c50fc21174036847d0cd219e41a38f3700f21f643e8834d15b6098c6c7406d88da0b3c3eb405f814629a41a4863f1dda19e40f34033812600cc03684390182003c061855300ae21e404283990dee050429d80c51e5a243410d805e81830324049406d812600cc03687db0fc210e4061805706b60b3c6cf87d70fa211b4265821b08f6) (ReplayFast.packedGroup 4 0x38277000e00240008003000e025c00c826d151e068c01f814b00a6002c00283bb110a0c1c035400b800e09b407f80010006025c06281030d9600440358b1f0016069c0f08055004100060018007001a000400280510032019c54b81a7013a1b8c00981ed005d00060078231000e09b42178000801b001c00c8f2d0bae1d8c028400b803600a4183801c8003012400080250052008c0538026800f0054003800b1b46002c08180170006003c04a80111d620884109824312e61fcc4b8888b08ba05b44b182d112de0e6c006400b8016007c58e8004803f040c58e80108017001c06c8007012e007a003c015000e00d400b82750006013c00882210056204c00580d30469002e0058902805702540458eb1046a077c01581a90059001e0188005000e12fc018800500a21c8416682cf020100c608180951c3a02e4008401380262f5a017c01318a900b60098c668057004c6224029802631aa013c013172500960098c748047004c62b40218026310a00ec01318ed005600380208027008400e80250006005404b8023004e00740018015012e004c37083bb1109009e01280210006007400a8097004e008e009802300d60c1c176402584da0094072800700090096010801d04da000c25f80248043008400240278026007e705801e803b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19078 : (runProg 6 (evenMask 217) (s19078,get4 s19078 0) p19078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h84 h86 h88 h90 h94 h96 h100 h104 h106
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u86 Z1210 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1222 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1223 86) 88) 96)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u78 := (R u96 (R u94 (R u86 Z1540 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s19078 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4894 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1356,Z6136,Z1356,Z1356⟩,⟨(R u49 Z2549 49),Z7101,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3642⟩,⟨⟨Z258,(R (R Z5111 u78 78) u90 90),Z258,Z258⟩,⟨Z1893,Z6539,Z1893,Z1893⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7255 u82 82) u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3866⟩,⟨⟨Z562,(R (R Z5427 u87 87) u90 90),Z562,Z562⟩,⟨(R u42 Z2147 42),(R Z6731 u82 82),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R Z3118 u128 128),Z7620,(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R Z4232 u84 84)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5794,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2347,(R (R Z6889 u70 70) u92 92),Z2347,Z2347⟩,⟨Z3380,Z7814,Z3380,Z3380⟩,Z4632⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4934 u84 84) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1409,(R Z6203 u82 82),Z1409,Z1409⟩,⟨(R u113 Z2622 113),(R Z7135 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3699⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5171 u78 78) u126 126),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1931,Z6584,Z1931,Z1931⟩,⟨(R u113 Z2956 113),(R Z7320 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z3976 u72 72)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5503 u87 87) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z2217,(R Z6763 u82 82),Z2217,Z2217⟩,⟨Z3194,(R Z7651 u92 92),Z3194,Z3194⟩,(R Z4336 u87 87)⟩,⟨⟨Z972,(R (R Z5836 u120 120) u126 126),Z972,Z972⟩,⟨(R u42 Z2367 42),(R (R Z6920 u70 70) u92 92),(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3460,(R Z4720 u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5023,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6287 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2671 u36 36),(R Z7172 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3761⟩,⟨⟨(R u65 Z450 65),(R (R Z5227 u84 84) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z2002 u40 40),Z6659,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),(R Z7390 u118 118),(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩,(R Z4064 u87 87)⟩,⟨⟨Z693,(R (R Z5558 u90 90) u126 126),Z693,Z693⟩,⟨Z2252,Z6814,Z2252,Z2252⟩,⟨(R u63 Z3247 63),(R Z7684 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4408 u90 90)⟩,⟨⟨(R Z1154 u24 24),Z6015,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2454,(R Z7012 u70 70),Z2454,Z2454⟩,Z3517,(R (R Z4771 u72 72) u84 84)⟩⟩,⟨⟨⟨Z158,(R (R Z5068 u78 78) u84 84),Z158,Z158⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z6444 u118 118),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R Z2777 u22 22),(R Z7221 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3817⟩,⟨⟨Z512,(R Z5281 u84 84),Z512,Z512⟩,⟨Z2109,(R Z6695 u118 118),Z2109,Z2109⟩,⟨(R u127 Z3062 127),Z7591,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4132 u78 78) u87 87)⟩,⟨⟨(R u79 Z748 79),(R Z5622 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2291 u106 106),Z6847,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3322,Z7758,Z3322,Z3322⟩,Z4462⟩,⟨⟨Z1292,(R Z6087 u70 70),Z1292,Z1292⟩,⟨(R u113 Z2530 113),(R Z7048 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3578,(R (R (R Z4812 u72 72) u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4906 u78 78) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1382,Z6151,Z1382,Z1382⟩,⟨(R u113 Z2570 113),(R Z7109 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3649⟩,⟨⟨(R Z272 u22 22),(R Z5118 u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1899,Z6555,Z1899,Z1899⟩,⟨(R u49 Z2917 49),(R (R Z7270 u82 82) u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3875⟩,⟨⟨Z574,(R (R Z5440 u87 87) u120 120),Z574,Z574⟩,⟨(R u42 Z2151 42),Z6742,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7626,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,(R (R Z4244 u84 84) u120 120)⟩,⟨⟨Z888,Z5807,Z888,Z888⟩,⟨(R u42 Z2353 42),(R Z6898 u70 70),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3397,(R Z7838 u118 118),Z3397,Z3397⟩,Z4644⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4958 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1470 u30 30),(R Z6216 u82 82),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2634 113),Z7141,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3719⟩,⟨⟨(R u1 Z414 1),(R (R Z5187 u78 78) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1941,(R Z6595 u118 118),Z1941,Z1941⟩,⟨(R u42 Z2968 42),(R Z7333 u92 92),(R u42 Z2968 42),(R u42 Z2968 42)⟩,(R (R Z3992 u72 72) u87 87)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (R Z5507 u87 87) u120 120) u126 126),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z2231,Z6769,Z2231,Z2231⟩,⟨(R Z3202 u30 30),(R (R Z7665 u92 92) u118 118),(R Z3202 u30 30),(R Z3202 u30 30)⟩,(R Z4356 u87 87)⟩,⟨⟨Z979,(R Z5865 u126 126),Z979,Z979⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R Z6972 u70 70) u92 92),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,Z3465,(R (R Z4733 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5028 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1763 u106 106),(R Z6312 u85 85),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2700,(R Z7178 u82 82),Z2700,Z2700⟩,Z3765⟩,⟨⟨(R u42 Z466 42),(R (R (R Z5234 u84 84) u90 90) u126 126),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u104 Z2013 104),(R Z6667 u118 118),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3024 63),(R Z7413 u85 85),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4088⟩,⟨⟨(R Z697 u30 30),(R Z5573 u90 90),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2261,(R Z6821 u92 92),Z2261,Z2261⟩,⟨(R u127 Z3258 127),Z7733,(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R (R Z4412 u90 90) u120 120)⟩,⟨⟨Z1242,Z6027,Z1242,Z1242⟩,⟨(R Z2478 u40 40),(R Z7028 u70 70),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3525,(R (R (R Z4781 u72 72) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R (R Z5072 u78 78) u84 84) u126 126),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u100 Z1854 100),(R Z6456 u92 92),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2808 63),(R Z7226 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3828⟩,⟨⟨(R u15 Z519 15),(R Z5299 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z2134 u106 106),Z6707,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3085,Z7596,Z3085,Z3085⟩,(R Z4176 u78 78)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z5629 u120 120),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2319,(R Z6861 u118 118),Z2319,Z2319⟩,⟨Z3327,Z7762,Z3327,Z3327⟩,(R (R Z4504 u93 93) u120 120)⟩,⟨⟨Z1302,(R Z6099 u70 70),Z1302,Z1302⟩,⟨(R u113 Z2534 113),Z7055,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3589,(R (R Z4820 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4918 u78 78) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1392 u92 92) u95 95),Z6159,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u49 Z2596 49),(R Z7114 u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3665⟩,⟨⟨(R u15 Z309 15),(R Z5159 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1918,(R Z6563 u118 118),Z1918,Z1918⟩,⟨(R u49 Z2932 49),(R (R Z7285 u82 82) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3879⟩,⟨⟨Z585,(R Z5473 u87 87),Z585,Z585⟩,⟨(R u42 Z2155 42),(R Z6748 u82 82),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3127 63),(R Z7632 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4251 u84 84) u126 126)⟩,⟨⟨Z934,(R Z5814 u120 120),Z934,Z934⟩,⟨(R u42 Z2359 42),(R (R Z6904 u70 70) u82 82),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3434,Z7847,Z3434,Z3434⟩,(R Z4692 u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4965 u87 87) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6231 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2652,Z7159,Z2652,Z2652⟩,Z3729⟩,⟨⟨Z429,(R (R Z5213 u84 84) u87 87),Z429,Z429⟩,⟨(R u104 Z1951 104),Z6611,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2978,(R Z7340 u92 92),Z2978,Z2978⟩,(R Z4000 u72 72)⟩,⟨⟨(R u15 Z622 15),(R Z5519 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2240,Z6778,Z2240,Z2240⟩,⟨(R u63 Z3234 63),(R (R Z7676 u92 92) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4363 u87 87)⟩,⟨⟨Z986,(R Z5983 u92 92),Z986,Z986⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6978 u70 70) u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3491,(R Z4747 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5052,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1788 u36 36),(R (R Z6343 u85 85) u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),(R Z7185 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3774⟩,⟨⟨(R u42 Z477 42),(R (R Z5244 u84 84) u120 120),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6676,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u63 Z3037 63),(R (R Z7431 u85 85) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4112 u120 120)⟩,⟨⟨(R u15 Z730 15),(R Z5579 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2275,(R Z6826 u92 92),Z2275,Z2275⟩,⟨(R u63 Z3267 63),Z7742,(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4422 u93 93)⟩,⟨⟨Z1259,(R Z6051 u70 70),Z1259,Z1259⟩,⟨(R u49 Z2510 49),(R Z7033 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3540,(R (R Z4800 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5093 u78 78) u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u100 Z1858 100),(R Z6479 u92 92),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u63 Z2824 63),(R (R Z7234 u82 82) u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3832⟩,⟨⟨(R u79 Z539 79),(R (R Z5309 u84 84) u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u42 Z2139 42),(R Z6713 u70 70),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3092,Z7601,Z3092,Z3092⟩,(R (R Z4197 u84 84) u90 90)⟩,⟨⟨(R u15 Z763 15),(R Z5650 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2330,Z6874,Z2330,Z2330⟩,⟨Z3351,Z7767,Z3351,Z3351⟩,Z4604⟩,⟨⟨(R Z1311 u30 30),(R Z6112 u85 85),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u113 Z2540 113),Z7065,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3596,(R (R (R Z4825 u72 72) u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4925 u84 84) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1402,Z6168,Z1402,Z1402⟩,⟨(R u49 Z2608 49),Z7129,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3684⟩,⟨⟨Z354,(R (R Z5164 u78 78) u126 126),Z354,Z354⟩,⟨Z1923,Z6571,Z1923,Z1923⟩,⟨(R u113 Z2947 113),(R (R Z7290 u82 82) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3884⟩,⟨⟨Z591,(R (R Z5480 u87 87) u126 126),Z591,Z591⟩,⟨Z2189,(R Z6759 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R Z7647 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4315 u87 87) u90 90)⟩,⟨⟨(R (R Z965 u84 84) u87 87),Z5828,(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨Z2363,(R (R Z6912 u70 70) u82 82),Z2363,Z2363⟩,⟨Z3452,(R Z7852 u118 118),Z3452,Z3452⟩,Z4704⟩⟩,⟨⟨⟨Z88,(R Z4975 u90 90),Z88,Z88⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6272,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2665,Z7166,Z2665,Z2665⟩,Z3756⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5221 u84 84) u87 87) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1975 u70 70) u118 118),Z6619,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u42 Z2984 42),Z7359,(R u42 Z2984 42),(R u42 Z2984 42)⟩,(R Z4036 u72 72)⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z5551 u90 90),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R u42 Z2245 42),Z6808,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3239 63),(R (R Z7680 u92 92) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4372 u90 90)⟩,⟨⟨(R Z1046 u22 22),Z6007,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6993 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3500,(R (R (R Z4754 u72 72) u78 78) u90 90)⟩⟩,⟨⟨⟨Z146,(R (R (R Z5061 u78 78) u84 84) u93 93),Z146,Z146⟩,⟨(R u100 Z1799 100),Z6412,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2755,(R (R Z7199 u82 82) u85 85),Z2755,Z2755⟩,Z3799⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),(R (R Z5254 u84 84) u93 93),(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z508 u78 78) u90 90) u106 106)⟩,⟨(R u42 Z2087 42),(R Z6684 u118 118),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z3051 127),(R Z7575 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4122 u78 78) u84 84)⟩,⟨⟨(R u15 Z735 15),(R (R Z5584 u90 90) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z2285 100),Z6842,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3317,Z7747,Z3317,Z3317⟩,Z4452⟩,⟨⟨(R (R Z1286 u90 90) u93 93),(R Z6068 u70 70),(R (R Z1286 u90 90) u93 93),(R (R Z1286 u90 90) u93 93)⟩,⟨(R u113 Z2526 113),(R Z7040 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3563,(R (R Z4807 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z5101 u78 78) u87 87) u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u100 Z1864 100),(R Z6489 u92 92),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2870,(R Z7249 u82 82),Z2870,Z2870⟩,Z3860⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5419 u87 87) u90 90) u93 93),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u42 Z2143 42),(R Z6721 u70 70),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3096,Z7609,Z3096,Z3096⟩,(R Z4204 u84 84)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5790,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2342,(R Z6879 u118 118),Z2342,Z2342⟩,⟨Z3359,(R Z7789 u118 118),Z3359,Z3359⟩,Z4613⟩,⟨⟨Z1345,(R Z6121 u92 92),Z1345,Z1345⟩,⟨(R u49 Z2545 49),(R Z7095 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3633,(R Z4877 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4898 u72 72) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1364,Z6139,Z1364,Z1364⟩,⟨(R u49 Z2550 49),Z7102,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3644⟩,⟨⟨Z260,(R (R (R Z5112 u78 78) u90 90) u120 120),Z260,Z260⟩,⟨Z1894,Z6547,Z1894,Z1894⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7256 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3868⟩,⟨⟨Z565,(R (R Z5429 u87 87) u90 90),Z565,Z565⟩,⟨(R u42 Z2148 42),Z6735,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7622,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R Z4239 u84 84)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5795 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2348,(R Z6891 u70 70),Z2348,Z2348⟩,⟨Z3392,(R Z7817 u118 118),Z3392,Z3392⟩,Z4633⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4936 u84 84) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1410,(R Z6211 u82 82),Z1410,Z1410⟩,⟨(R u113 Z2624 113),Z7136,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3703⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5179 u78 78),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1932,Z6587,Z1932,Z1932⟩,⟨(R u113 Z2958 113),Z7322,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R Z613 u80 80),(R Z5504 u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z2218,(R Z6764 u85 85),Z2218,Z2218⟩,⟨Z3198,(R Z7655 u92 92),Z3198,Z3198⟩,(R Z4340 u87 87)⟩,⟨⟨Z973,(R Z5837 u126 126),Z973,Z973⟩,⟨Z2368,(R Z6929 u70 70),Z2368,Z2368⟩,Z3462,(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5025,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6288 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2681 100),(R (R Z7173 u82 82) u85 85),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3762⟩,⟨⟨(R u65 Z452 65),(R (R Z5231 u84 84) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u104 Z2004 104),Z6660,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),Z7391,(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩,(R Z4068 u90 90)⟩,⟨⟨(R Z694 u30 30),(R Z5562 u90 90),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u42 Z2254 42),Z6817,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3253 127),(R (R Z7685 u92 92) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4409 u90 90) u120 120)⟩,⟨⟨Z1235,Z6016,Z1235,Z1235⟩,⟨(R Z2475 u40 40),(R (R Z7014 u70 70) u118 118),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3519,(R (R (R Z4772 u72 72) u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5069 u78 78) u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6445,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2778 u22 22),(R Z7222 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3823⟩,⟨⟨(R u15 Z513 15),(R (R Z5284 u84 84) u126 126),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z2130 u106 106),(R Z6696 u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),Z7592,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4136 u78 78) u90 90)⟩,⟨⟨(R u79 Z750 79),Z5623,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2295,Z6851,Z2295,Z2295⟩,⟨Z3324,Z7759,Z3324,Z3324⟩,(R Z4466 u126 126)⟩,⟨⟨Z1296,(R Z6088 u70 70),Z1296,Z1296⟩,⟨(R u113 Z2531 113),(R Z7050 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3579,(R (R Z4813 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4907 u78 78) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1388 u92 92) u95 95),Z6152,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2575 113),(R Z7110 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3651⟩,⟨⟨Z300,(R Z5125 u78 78),Z300,Z300⟩,⟨Z1905,Z6556,Z1905,Z1905⟩,⟨(R u49 Z2920 49),(R Z7278 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3876⟩,⟨⟨Z579,(R Z5441 u87 87),Z579,Z579⟩,⟨(R u42 Z2152 42),Z6743,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3124,Z7627,Z3124,Z3124⟩,(R Z4248 u84 84)⟩,⟨⟨(R Z889 u22 22),(R Z5811 u120 120),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u42 Z2354 42),(R (R Z6899 u70 70) u118 118),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3399,Z7839,Z3399,Z3399⟩,Z4676⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4962 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1471 u30 30),(R Z6219 u82 82),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2635 113),Z7144,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3722⟩,⟨⟨(R u1 Z415 1),(R (R Z5189 u78 78) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1942,(R Z6596 u118 118),Z1942,Z1942⟩,⟨(R u42 Z2971 42),(R Z7334 u92 92),(R u42 Z2971 42),(R u42 Z2971 42)⟩,(R (R Z3994 u72 72) u90 90)⟩,⟨⟨Z618,(R (R Z5508 u87 87) u126 126),Z618,Z618⟩,⟨Z2236,Z6774,Z2236,Z2236⟩,⟨(R Z3203 u30 30),(R Z7673 u92 92),(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R (R Z4358 u87 87) u120 120)⟩,⟨⟨Z980,(R Z5955 u70 70),Z980,Z980⟩,⟨(R (R Z2398 u78 78) u126 126),(R (R Z6974 u70 70) u92 92),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,Z3467,(R (R Z4737 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5032,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1765,(R Z6316 u85 85),Z1765,Z1765⟩,⟨(R u49 Z2705 49),(R Z7179 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3767⟩,⟨⟨Z471,(R (R Z5235 u84 84) u93 93),Z471,Z471⟩,⟨Z2029,(R Z6668 u118 118),Z2029,Z2029⟩,⟨(R u63 Z3025 63),(R Z7418 u85 85),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4098⟩,⟨⟨(R u15 Z726 15),(R (R Z5574 u90 90) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2267 u36 36),(R Z6823 u92 92),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z7735,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,(R (R Z4417 u90 90) u126 126)⟩,⟨⟨Z1247,(R Z6031 u70 70),Z1247,Z1247⟩,⟨(R Z2479 u40 40),(R (R Z7029 u70 70) u118 118),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3536,(R (R Z4782 u72 72) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R Z5088 u78 78) u87 87) u90 90),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z6459 u92 92),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u63 Z2811 63),(R (R Z7228 u82 82) u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3829⟩,⟨⟨(R u15 Z524 15),(R (R Z5300 u84 84) u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z2135,Z6708,Z2135,Z2135⟩,⟨Z3086,Z7597,Z3086,Z3086⟩,(R (R Z4180 u78 78) u120 120)⟩,⟨⟨(R u15 Z759 15),(R Z5631 u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2326,Z6869,Z2326,Z2326⟩,⟨Z3328,(R Z7764 u118 118),Z3328,Z3328⟩,(R Z4508 u93 93)⟩,⟨⟨Z1303,(R Z6103 u82 82),Z1303,Z1303⟩,⟨(R u113 Z2535 113),(R Z7056 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3591,(R (R Z4822 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4919 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1396,Z6160,Z1396,Z1396⟩,⟨(R u49 Z2597 49),(R Z7115 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3668⟩,⟨⟨(R u15 Z320 15),(R Z5161 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1919,(R Z6564 u118 118),Z1919,Z1919⟩,⟨(R u113 Z2940 113),(R Z7286 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3880⟩,⟨⟨Z587,(R Z5477 u87 87),Z587,Z587⟩,⟨(R u42 Z2156 42),(R Z6751 u82 82),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3128 63),(R Z7643 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4252 u84 84) u126 126)⟩,⟨⟨Z935,(R (R Z5815 u120 120) u126 126),Z935,Z935⟩,⟨(R u42 Z2360 42),(R (R (R Z6905 u70 70) u82 82) u92 92),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3436,(R Z7848 u118 118),Z3436,Z3436⟩,Z4695⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4966 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1659,(R Z6248 u92 92),Z1659,Z1659⟩,⟨Z2654,Z7162,Z2654,Z2654⟩,Z3732⟩,⟨⟨(R u65 Z434 65),(R (R Z5214 u84 84) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u104 Z1952 104),Z6612,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u42 Z2979 42),(R (R Z7341 u92 92) u118 118),(R u42 Z2979 42),(R u42 Z2979 42)⟩,(R Z4016 u72 72)⟩,⟨⟨(R u15 Z630 15),(R (R Z5528 u90 90) u93 93),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2241,(R Z6780 u85 85),Z2241,Z2241⟩,⟨(R u63 Z3235 63),(R Z7677 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4364 u87 87)⟩,⟨⟨Z990,Z5991,Z990,Z990⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6979 u70 70) u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3493,(R (R Z4750 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5058 u78 78) u84 84) u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1789 u36 36),(R Z6348 u85 85),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2738 113),(R (R Z7186 u82 82) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3793⟩,⟨⟨(R u42 Z478 42),(R (R Z5246 u84 84) u126 126),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),Z6679,(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨(R u127 Z3045 127),(R (R Z7433 u85 85) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4116⟩,⟨⟨(R u15 Z731 15),(R (R Z5581 u90 90) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z2276 100),(R (R Z6827 u92 92) u118 118),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3269 63),Z7743,(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R Z4424 u93 93)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R (R Z6055 u70 70) u92 92),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u49 Z2514 49),(R Z7035 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3542,(R (R (R Z4801 u72 72) u87 87) u93 93)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5098 u78 78) u87 87),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z6480 u92 92),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u63 Z2826 63),(R (R Z7235 u82 82) u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3854⟩,⟨⟨(R u79 Z543 79),(R (R Z5310 u84 84) u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u42 Z2140 42),(R (R Z6714 u70 70) u82 82),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3093,Z7604,Z3093,Z3093⟩,(R (R Z4198 u84 84) u90 90)⟩,⟨⟨(R u15 Z765 15),(R Z5652 u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2338,Z6875,Z2338,Z2338⟩,⟨Z3352,(R Z7768 u118 118),Z3352,Z3352⟩,Z4606⟩,⟨⟨(R Z1313 u30 30),Z6117,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2541,Z7067,Z2541,Z2541⟩,Z3613,(R Z4836 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4928 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1403,(R Z6195 u82 82),Z1403,Z1403⟩,⟨(R u49 Z2609 49),Z7131,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3686⟩,⟨⟨Z364,(R Z5166 u78 78),Z364,Z364⟩,⟨Z1924,Z6579,Z1924,Z1924⟩,⟨(R u113 Z2952 113),(R (R Z7292 u82 82) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3885⟩,⟨⟨Z593,(R Z5486 u87 87),Z593,Z593⟩,⟨Z2191,(R Z6760 u82 82),Z2191,Z2191⟩,⟨(R u127 Z3162 127),(R Z7648 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4316 u87 87) u90 90)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5833,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2364,(R (R Z6914 u70 70) u82 82),Z2364,Z2364⟩,Z3455,(R Z4708 u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4976 u90 90) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6276,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2668 u36 36),Z7169,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3758⟩,⟨⟨(R u65 Z446 65),(R (R Z5222 u84 84) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1977,(R Z6623 u118 118),Z1977,Z1977⟩,⟨(R (R Z3012 u106 106) u126 126),Z7361,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨Z676,(R Z5555 u90 90),Z676,Z676⟩,⟨(R u42 Z2246 42),Z6810,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3241 63),(R Z7681 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R (R Z4374 u90 90) u93 93)⟩,⟨⟨(R Z1048 u22 22),Z6008,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6997 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3505,(R (R Z4759 u72 72) u78 78)⟩⟩,⟨⟨⟨Z147,(R (R Z5064 u78 78) u84 84),Z147,Z147⟩,⟨Z1817,Z6415,Z1817,Z1817⟩,⟨Z2765,(R (R Z7215 u82 82) u92 92),Z2765,Z2765⟩,Z3810⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R (R Z5255 u84 84) u93 93) u120 120),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u42 Z2089 42),Z6688,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3056 127),(R Z7577 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4123 u78 78) u84 84)⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5585 u90 90) u120 120) u126 126),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z2286 100),Z6843,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3318,Z7754,Z3318,Z3318⟩,Z4456⟩,⟨⟨(R Z1287 u93 93),(R Z6071 u70 70),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u113 Z2527 113),(R (R Z7041 u82 82) u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3566,(R (R Z4809 u72 72) u87 87)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R (R (R Z5103 u78 78) u90 90) u93 93),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u100 Z1868 100),(R Z6491 u92 92),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2880 u40 40),(R Z7251 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3861⟩,⟨⟨(R u79 Z555 79),(R (R Z5422 u87 87) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u42 Z2144 42),(R Z6723 u70 70),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3097,Z7611,Z3097,Z3097⟩,(R (R Z4206 u84 84) u93 93)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5791,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2343,Z6880,Z2343,Z2343⟩,⟨Z3372,Z7793,Z3372,Z3372⟩,Z4616⟩,⟨⟨Z1349,Z6131,Z1349,Z1349⟩,⟨(R u49 Z2546 49),Z7097,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3635,(R (R Z4880 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4900 u72 72) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1366,Z6147,Z1366,Z1366⟩,⟨(R u49 Z2551 49),Z7104,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3645⟩,⟨⟨Z262,(R (R Z5113 u78 78) u90 90),Z262,Z262⟩,⟨Z1896,Z6548,Z1896,Z1896⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7260 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3873⟩,⟨⟨Z567,(R (R (R Z5430 u87 87) u90 90) u126 126),Z567,Z567⟩,⟨(R u42 Z2149 42),(R Z6736 u92 92),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7623,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R Z4240 u84 84)⟩,⟨⟨Z878,Z5803,Z878,Z878⟩,⟨(R u42 Z2349 42),(R Z6893 u70 70),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3393,Z7833,Z3393,Z3393⟩,Z4636⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4952 u87 87) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1414,(R Z6212 u82 82),Z1414,Z1414⟩,⟨(R u113 Z2632 113),Z7139,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3710⟩,⟨⟨Z406,(R Z5183 u78 78),Z406,Z406⟩,⟨Z1933,Z6588,Z1933,Z1933⟩,⟨Z2965,Z7329,Z2965,Z2965⟩,(R (R Z3982 u72 72) u84 84)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z5505 u87 87) u126 126),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z2219,Z6766,Z2219,Z2219⟩,⟨(R Z3200 u30 30),(R Z7659 u92 92),(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R Z4348 u87 87)⟩,⟨⟨Z974,Z5853,Z974,Z974⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z6959 u70 70) u92 92),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3463,(R (R Z4728 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5026 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1712,(R (R Z6304 u85 85) u92 92),Z1712,Z1712⟩,⟨(R u100 Z2687 100),(R Z7175 u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3763⟩,⟨⟨Z459,(R (R (R Z5232 u84 84) u90 90) u120 120),Z459,Z459⟩,⟨(R u104 Z2006 104),Z6663,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3018,(R Z7395 u118 118),Z3018,Z3018⟩,Z4072⟩,⟨⟨(R Z695 u30 30),(R Z5564 u90 90),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u42 Z2255 42),(R Z6819 u92 92),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3254 127),(R Z7686 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R Z4410 u90 90) u120 120)⟩,⟨⟨Z1236,Z6019,Z1236,Z1236⟩,⟨(R Z2476 u40 40),(R Z7015 u70 70),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3521,(R (R Z4775 u72 72) u84 84)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z5070 u78 78) u84 84) u120 120),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6447,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2779 u22 22),(R Z7223 u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3826⟩,⟨⟨(R u15 Z517 15),(R Z5288 u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z2131 u106 106),Z6700,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,Z7593,Z3071,Z3071⟩,(R Z4138 u78 78)⟩,⟨⟨(R u79 Z751 79),(R Z5624 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2300,(R Z6854 u118 118),Z2300,Z2300⟩,⟨Z3325,Z7760,Z3325,Z3325⟩,(R Z4480 u93 93)⟩,⟨⟨Z1297,(R Z6091 u70 70),Z1297,Z1297⟩,⟨(R u113 Z2532 113),(R (R Z7051 u82 82) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3582,(R (R (R Z4814 u72 72) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4912 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1389 u92 92) u95 95),Z6155,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7112 u92 92),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3661⟩,⟨⟨(R u15 Z305 15),(R (R Z5129 u78 78) u93 93),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1911,Z6559,Z1911,Z1911⟩,⟨(R u49 Z2921 49),(R Z7282 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3877⟩,⟨⟨Z580,(R (R Z5442 u87 87) u126 126),Z580,Z580⟩,⟨(R u42 Z2153 42),Z6744,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u63 Z3125 63),Z7629,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4249 u84 84) u126 126)⟩,⟨⟨Z917,Z5812,Z917,Z917⟩,⟨(R u42 Z2355 42),(R Z6900 u70 70),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3403,Z7845,Z3403,Z3403⟩,Z4680⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4963 u87 87) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6220 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R Z7150 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3725⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5208 u84 84) u87 87) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1943,Z6599,Z1943,Z1943⟩,⟨Z2972,(R Z7337 u92 92),Z2972,Z2972⟩,(R (R Z3995 u72 72) u90 90)⟩,⟨⟨(R u15 Z619 15),(R Z5512 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z2237,Z6776,Z2237,Z2237⟩,⟨(R u63 Z3232 63),(R Z7674 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R Z4360 u87 87) u120 120)⟩,⟨⟨Z984,Z5959,Z984,Z984⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R Z6976 u70 70) u92 92),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,Z3488,(R (R Z4739 u72 72) u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5045,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1786 u36 36),(R Z6328 u85 85),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2706 49),(R Z7183 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3769⟩,⟨⟨(R u42 Z472 42),(R Z5238 u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6672,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u63 Z3030 63),(R (R Z7424 u85 85) u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z4100⟩,⟨⟨(R u15 Z727 15),(R Z5575 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z2273 100),(R Z6824 u92 92),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u63 Z3265 63),Z7736,(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R (R Z4419 u90 90) u126 126)⟩,⟨⟨Z1248,(R (R Z6035 u70 70) u82 82),Z1248,Z1248⟩,⟨(R u104 Z2491 104),(R Z7030 u70 70),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3538,(R (R (R Z4783 u72 72) u84 84) u126 126)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5089 u78 78) u87 87),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6460 u92 92),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u63 Z2814 63),(R (R Z7232 u82 82) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3830⟩,⟨⟨(R u15 Z525 15),(R (R Z5307 u84 84) u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u42 Z2137 42),(R Z6711 u118 118),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3087,Z7599,Z3087,Z3087⟩,(R Z4184 u78 78)⟩,⟨⟨(R u15 Z760 15),Z5643,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2327,Z6870,Z2327,Z2327⟩,⟨Z3335,Z7765,Z3335,Z3335⟩,(R (R Z4512 u93 93) u126 126)⟩,⟨⟨Z1304,(R Z6104 u82 82),Z1304,Z1304⟩,⟨(R u113 Z2537 113),Z7058,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3593,(R (R (R Z4823 u72 72) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4923 u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1397,(R Z6163 u118 118),Z1397,Z1397⟩,⟨(R u49 Z2598 49),(R (R Z7116 u92 92) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3670⟩,⟨⟨(R u79 Z341 79),(R (R Z5162 u78 78) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1920,Z6567,Z1920,Z1920⟩,⟨(R u113 Z2943 113),(R Z7287 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3881⟩,⟨⟨Z588,(R (R Z5478 u87 87) u120 120),Z588,Z588⟩,⟨(R u42 Z2158 42),(R (R Z6752 u82 82) u92 92),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u63 Z3136 63),(R Z7644 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R Z4313 u87 87) u90 90)⟩,⟨⟨Z941,(R Z5816 u126 126),Z941,Z941⟩,⟨(R u42 Z2361 42),(R (R Z6907 u70 70) u82 82),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3437,Z7850,Z3437,Z3437⟩,Z4696⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4967 u90 90) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6256,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2658,Z7164,Z2658,Z2658⟩,Z3733⟩,⟨⟨(R u65 Z437 65),(R (R Z5218 u84 84) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1955,Z6615,Z1955,Z1955⟩,⟨(R u42 Z2981 42),(R Z7342 u92 92),(R u42 Z2981 42),(R u42 Z2981 42)⟩,(R Z4028 u72 72)⟩,⟨⟨(R u15 Z631 15),(R (R (R Z5529 u90 90) u93 93) u120 120),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z2242,(R (R Z6781 u85 85) u92 92),Z2242,Z2242⟩,⟨(R u63 Z3237 63),(R Z7678 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R Z4366 u87 87) u126 126)⟩,⟨⟨(R Z995 u24 24),Z5995,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6980 u70 70) u92 92) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3495,(R (R (R Z4751 u72 72) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5059 u78 78) u84 84) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1791,Z6409,Z1791,Z1791⟩,⟨(R u113 Z2743 113),(R Z7187 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3794⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z5249 u84 84) u93 93),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z2083,Z6680,Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z7568 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4120 u126 126)⟩,⟨⟨(R u15 Z732 15),(R Z5582 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z2277 100),(R Z6828 u92 92),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u63 Z3270 63),Z7744,(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4436⟩,⟨⟨(R (R Z1283 u90 90) u93 93),(R Z6063 u70 70),(R (R Z1283 u90 90) u93 93),(R (R Z1283 u90 90) u93 93)⟩,⟨(R u49 Z2524 49),(R (R Z7036 u70 70) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3543,(R (R Z4804 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5099 u78 78) u87 87) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z6487 u92 92) u118 118),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R (R Z7236 u82 82) u92 92) u118 118),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3858⟩,⟨⟨(R u79 Z544 79),(R (R (R Z5311 u84 84) u120 120) u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u42 Z2141 42),(R Z6715 u70 70),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3094,Z7606,Z3094,Z3094⟩,(R (R Z4199 u84 84) u90 90)⟩,⟨⟨(R u15 Z767 15),(R (R Z5677 u93 93) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2339,(R Z6876 u118 118),Z2339,Z2339⟩,⟨Z3353,Z7786,Z3353,Z3353⟩,Z4608⟩,⟨⟨Z1343,Z6119,Z1343,Z1343⟩,⟨(R u49 Z2542 49),(R Z7069 u85 85),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3620,(R Z4872 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4931 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1404,(R Z6196 u82 82),Z1404,Z1404⟩,⟨(R u49 Z2610 49),Z7132,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3688⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5168 u78 78),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1929,Z6580,Z1929,Z1929⟩,⟨(R u113 Z2953 113),(R (R Z7295 u85 85) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3886⟩,⟨⟨Z595,(R (R Z5487 u87 87) u126 126),Z595,Z595⟩,⟨Z2212,(R Z6761 u82 82),Z2212,Z2212⟩,⟨(R u127 Z3164 127),(R Z7649 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4320 u87 87)⟩,⟨⟨(R Z967 u84 84),(R Z5834 u126 126),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2365 42),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3456,(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4977 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6280,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2669,(R Z7170 u118 118),Z2669,Z2669⟩,Z3759⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5223 u84 84) u90 90) u93 93),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1990,Z6655,Z1990,Z1990⟩,⟨(R (R Z3013 u90 90) u126 126),Z7385,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,(R Z4044 u72 72)⟩,⟨⟨Z682,(R (R Z5556 u90 90) u120 120),Z682,Z682⟩,⟨Z2248,Z6812,Z2248,Z2248⟩,⟨(R u63 Z3242 63),(R Z7682 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z4388 u90 90)⟩,⟨⟨Z1141,Z6011,Z1141,Z1141⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6999 u70 70) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3506,(R (R (R Z4769 u72 72) u84 84) u87 87)⟩⟩,⟨⟨⟨Z152,(R (R Z5065 u78 78) u84 84),Z152,Z152⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6436,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2767,(R Z7217 u82 82),Z2767,Z2767⟩,Z3813⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R (R Z5256 u84 84) u93 93),(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨(R u42 Z2093 42),Z6691,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u127 Z3057 127),Z7588,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4124 u78 78) u84 84)⟩,⟨⟨(R u15 Z741 15),(R (R Z5586 u90 90) u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2287,Z6844,Z2287,Z2287⟩,⟨Z3319,Z7755,Z3319,Z3319⟩,(R Z4458 u120 120)⟩,⟨⟨Z1290,(R Z6079 u70 70),Z1290,Z1290⟩,⟨(R u113 Z2528 113),(R Z7043 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3572,(R (R (R Z4810 u72 72) u87 87) u120 120)⟩⟩,⟨⟨⟨Z249,(R (R Z5106 u78 78) u90 90),Z249,Z249⟩,⟨Z1871,Z6535,Z1871,Z1871⟩,⟨(R Z2881 u24 24),(R Z7252 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3862⟩,⟨⟨(R u79 Z556 79),(R (R Z5423 u87 87) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u42 Z2145 42),(R Z6727 u70 70),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3099,Z7618,Z3099,Z3099⟩,(R (R Z4208 u84 84) u93 93)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5792,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2344,(R Z6883 u118 118),Z2344,Z2344⟩,⟨Z3375,(R Z7810 u118 118),Z3375,Z3375⟩,(R Z4620 u126 126)⟩,⟨⟨Z1350,Z6132,Z1350,Z1350⟩,⟨(R u49 Z2547 49),Z7098,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3639,(R (R Z4882 u72 72) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4904 u78 78) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1381,Z6148,Z1381,Z1381⟩,⟨(R u113 Z2569 113),(R Z7108 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3647⟩,⟨⟨(R Z270 u22 22),(R (R (R Z5114 u78 78) u90 90) u126 126),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1897,Z6551,Z1897,Z1897⟩,⟨Z2912,(R Z7267 u82 82),Z2912,Z2912⟩,Z3874⟩,⟨⟨Z569,(R Z5434 u87 87),Z569,Z569⟩,⟨(R u42 Z2150 42),Z6738,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R (R Z3122 u92 92) u128 128),Z7624,(R (R Z3122 u92 92) u128 128),(R (R Z3122 u92 92) u128 128)⟩,(R (R Z4242 u84 84) u120 120)⟩,⟨⟨(R Z887 u22 22),Z5805,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2350,(R Z6896 u70 70),Z2350,Z2350⟩,⟨Z3395,Z7836,Z3395,Z3395⟩,(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4954 u87 87) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1420 u32 32),(R Z6215 u82 82),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u113 Z2633 113),Z7140,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3718⟩,⟨⟨(R u1 Z408 1),(R (R Z5186 u78 78) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1934,Z6591,Z1934,Z1934⟩,⟨Z2966,Z7331,Z2966,Z2966⟩,(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z5506 u87 87) u120 120),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z2230,(R Z6767 u92 92),Z2230,Z2230⟩,⟨(R Z3201 u30 30),(R Z7662 u92 92),(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R Z4352 u87 87)⟩,⟨⟨Z978,Z5864,Z978,Z978⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6970 u70 70),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3464,(R Z4732 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5027,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1735 u36 36),(R Z6311 u85 85),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2695 u84 84) u120 120),(R (R Z7176 u82 82) u92 92),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3764⟩,⟨⟨Z465,(R (R Z5233 u84 84) u90 90),Z465,Z465⟩,⟨(R u104 Z2007 104),Z6664,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3019 63),(R Z7397 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4086⟩,⟨⟨(R Z696 u30 30),(R (R Z5565 u90 90) u126 126),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u42 Z2258 42),(R Z6820 u92 92),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3257 127),(R (R Z7687 u92 92) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R (R Z4411 u90 90) u120 120)⟩,⟨⟨Z1241,(R Z6023 u118 118),Z1241,Z1241⟩,⟨Z2477,(R Z7026 u70 70),Z2477,Z2477⟩,Z3524,(R (R Z4780 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z5071 u78 78) u84 84),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u100 Z1853 100),(R Z6455 u92 92),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2806,(R Z7224 u82 82),Z2806,Z2806⟩,Z3827⟩,⟨⟨(R u15 Z518 15),(R (R Z5289 u84 84) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z2133 u106 106),(R Z6703 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3079,Z7594,Z3079,Z3079⟩,(R Z4156 u78 78)⟩,⟨⟨(R u79 Z753 79),Z5628,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2318,Z6858,Z2318,Z2318⟩,⟨Z3326,(R Z7761 u118 118),Z3326,Z3326⟩,(R Z4500 u93 93)⟩,⟨⟨Z1298,(R (R Z6095 u70 70) u118 118),Z1298,Z1298⟩,⟨(R u113 Z2533 113),(R Z7052 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3585,(R (R Z4818 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4917 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1390 u92 92) u95 95),Z6156,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2594,(R Z7113 u92 92),Z2594,Z2594⟩,Z3663⟩,⟨⟨(R u15 Z308 15),(R Z5157 u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1912,Z6560,Z1912,Z1912⟩,⟨(R u49 Z2927 49),(R Z7284 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3878⟩,⟨⟨Z581,(R (R Z5445 u87 87) u93 93),Z581,Z581⟩,⟨(R u42 Z2154 42),Z6747,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3126 63),Z7631,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R Z4250 u84 84) u126 126)⟩,⟨⟨Z922,(R Z5813 u126 126),Z922,Z922⟩,⟨Z2358,(R (R Z6901 u70 70) u82 82),Z2358,Z2358⟩,⟨Z3432,(R Z7846 u118 118),Z3432,Z3432⟩,(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4964 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6227 u82 82) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,Z7158,Z2647,Z2647⟩,Z3727⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5210 u84 84) u87 87) u93 93),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1944,Z6608,Z1944,Z1944⟩,⟨(R u42 Z2977 42),(R Z7338 u92 92),(R u42 Z2977 42),(R u42 Z2977 42)⟩,(R Z3998 u72 72)⟩,⟨⟨(R u15 Z621 15),(R Z5517 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2238,(R Z6777 u118 118),Z2238,Z2238⟩,⟨(R u63 Z3233 63),(R Z7675 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4361 u87 87)⟩,⟨⟨Z985,(R Z5963 u82 82),Z985,Z985⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R Z6977 u70 70) u92 92),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,Z3489,(R Z4742 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5047,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1787 u36 36),(R Z6336 u85 85),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2707 49),(R Z7184 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3773⟩,⟨⟨(R u42 Z475 42),(R Z5243 u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6675,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z3036 63),(R (R Z7429 u85 85) u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4108⟩,⟨⟨(R u15 Z728 15),(R Z5577 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2274,(R Z6825 u92 92),Z2274,Z2274⟩,⟨(R u63 Z3266 63),Z7740,(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R (R Z4420 u90 90) u126 126)⟩,⟨⟨Z1254,(R Z6040 u70 70),Z1254,Z1254⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z7032 u70 70) u118 118),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3539,(R (R (R Z4799 u72 72) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5090 u78 78) u87 87) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6473 u92 92),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u63 Z2815 63),(R (R Z7233 u82 82) u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3831⟩,⟨⟨(R u15 Z531 15),(R Z5308 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u42 Z2138 42),(R Z6712 u118 118),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3091,Z7600,Z3091,Z3091⟩,(R (R Z4188 u78 78) u126 126)⟩,⟨⟨(R u15 Z762 15),Z5648,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2329,Z6873,Z2329,Z2329⟩,⟨Z3341,(R Z7766 u118 118),Z3341,Z3341⟩,Z4600⟩,⟨⟨Z1308,Z6108,Z1308,Z1308⟩,⟨(R u113 Z2538 113),Z7062,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3595,(R (R Z4824 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4924 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1398,(R Z6164 u118 118),Z1398,Z1398⟩,⟨(R u49 Z2606 49),(R Z7117 u92 92),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3680⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5163 u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1922,Z6568,Z1922,Z1922⟩,⟨(R u113 Z2946 113),(R Z7289 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3882⟩,⟨⟨Z590,(R Z5479 u87 87),Z590,Z590⟩,⟨(R u42 Z2161 42),(R Z6754 u82 82),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u63 Z3137 63),(R Z7646 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R Z4314 u87 87) u90 90)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z5824,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2362,(R (R Z6909 u70 70) u82 82),Z2362,Z2362⟩,⟨Z3451,(R Z7851 u118 118),Z3451,Z3451⟩,(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4970 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6260,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2660,(R Z7165 u118 118),Z2660,Z2660⟩,Z3735⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5219 u84 84) u87 87) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u104 Z1961 104),Z6616,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u42 Z2982 42),Z7356,(R u42 Z2982 42),(R u42 Z2982 42)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u15 Z634 15),(R (R Z5530 u90 90) u93 93),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u42 Z2243 42),(R Z6806 u92 92),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3238 63),(R Z7679 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4370 u90 90)⟩,⟨⟨Z1038,Z5999,Z1038,Z1038⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6981 u70 70) u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3496,(R (R (R Z4753 u72 72) u78 78) u87 87)⟩⟩,⟨⟨⟨Z141,(R (R Z5060 u78 78) u84 84),Z141,Z141⟩,⟨(R u100 Z1796 100),Z6411,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R (R Z7190 u82 82) u85 85) u92 92),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3795⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (R Z5250 u84 84) u93 93),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u42 Z2084 42),(R Z6683 u118 118),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3050 127),(R Z7573 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4121 u78 78) u84 84)⟩,⟨⟨(R u15 Z734 15),(R (R Z5583 u90 90) u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2278,Z6840,Z2278,Z2278⟩,⟨(R u63 Z3272 63),(R Z7746 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩,Z4440⟩,⟨⟨(R Z1285 u90 90),(R Z6067 u70 70),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2525 113),(R Z7037 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3553,(R (R Z4805 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5100 u78 78) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z6488 u92 92) u118 118),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2860,(R (R Z7237 u82 82) u92 92),Z2860,Z2860⟩,Z3859⟩,⟨⟨(R u79 Z545 79),(R (R Z5312 u84 84) u126 126),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u42 Z2142 42),(R (R Z6719 u70 70) u92 92),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3095,Z7607,Z3095,Z3095⟩,(R (R Z4200 u84 84) u90 90)⟩,⟨⟨Z811,(R Z5683 u93 93),Z811,Z811⟩,⟨Z2340,Z6878,Z2340,Z2340⟩,⟨Z3357,Z7788,Z3357,Z3357⟩,(R Z4612 u120 120)⟩,⟨⟨Z1344,Z6120,Z1344,Z1344⟩,⟨(R u49 Z2544 49),(R (R Z7070 u85 85) u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3632,(R (R Z4873 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4933 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1408,(R Z6199 u82 82),Z1408,Z1408⟩,⟨(R u113 Z2621 113),Z7134,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3697⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5169 u78 78) u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1930,Z6583,Z1930,Z1930⟩,⟨(R u113 Z2955 113),(R Z7304 u85 85),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3966⟩,⟨⟨Z606,(R Z5497 u87 87),Z606,Z606⟩,⟨Z2214,(R (R Z6762 u82 82) u118 118),Z2214,Z2214⟩,⟨Z3182,(R (R Z7650 u92 92) u118 118),Z3182,Z3182⟩,(R (R Z4322 u87 87) u93 93)⟩,⟨⟨(R Z969 u87 87),(R Z5835 u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u42 Z2366 42),(R (R Z6916 u70 70) u82 82),(R u42 Z2366 42),(R u42 Z2366 42)⟩,Z3458,Z4716⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4993 u93 93),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6283,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2670 u36 36),Z7171,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3760⟩,⟨⟨(R u65 Z449 65),(R (R Z5226 u84 84) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z2001 u40 40),Z6656,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),Z7387,(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩,(R Z4056 u84 84)⟩,⟨⟨Z689,(R Z5557 u90 90),Z689,Z689⟩,⟨Z2249,Z6813,Z2249,Z2249⟩,⟨(R u63 Z3245 63),(R (R Z7683 u92 92) u118 118),(R u63 Z3245 63),(R u63 Z3245 63)⟩,(R Z4400 u90 90)⟩,⟨⟨(R Z1153 u24 24),Z6012,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7000 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3508,(R (R (R Z4770 u72 72) u84 84) u90 90)⟩⟩,⟨⟨⟨Z153,(R (R Z5067 u78 78) u84 84),Z153,Z153⟩,⟨(R u100 Z1846 100),(R Z6443 u118 118),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2776 u22 22),(R Z7219 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3816⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z5257 u84 84) u93 93) u126 126),(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,⟨Z2099,Z6692,Z2099,Z2099⟩,⟨(R u127 Z3061 127),Z7589,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4130 u78 78) u87 87)⟩,⟨⟨(R u79 Z747 79),Z5621,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z2288 100),(R Z6846 u118 118),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3320,Z7756,Z3320,Z3320⟩,(R Z4460 u120 120)⟩,⟨⟨Z1291,(R Z6083 u70 70),Z1291,Z1291⟩,⟨(R u113 Z2529 113),(R Z7047 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3575,(R (R Z4811 u72 72) u87 87)⟩⟩,⟨⟨⟨Z251,(R (R Z5107 u78 78) u90 90),Z251,Z251⟩,⟨Z1892,Z6536,Z1892,Z1892⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7254 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3863⟩,⟨⟨(R u79 Z557 79),(R (R Z5425 u87 87) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u42 Z2146 42),(R (R Z6729 u70 70) u118 118),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3100,Z7619,Z3100,Z3100⟩,(R Z4220 u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5793 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2345,(R (R Z6884 u70 70) u82 82),Z2345,Z2345⟩,⟨Z3378,(R Z7813 u118 118),Z3378,Z3378⟩,Z4628⟩,⟨⟨Z1351,Z6135,Z1351,Z1351⟩,⟨(R u49 Z2548 49),Z7099,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3641,(R Z4890 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19078 ok19078)
