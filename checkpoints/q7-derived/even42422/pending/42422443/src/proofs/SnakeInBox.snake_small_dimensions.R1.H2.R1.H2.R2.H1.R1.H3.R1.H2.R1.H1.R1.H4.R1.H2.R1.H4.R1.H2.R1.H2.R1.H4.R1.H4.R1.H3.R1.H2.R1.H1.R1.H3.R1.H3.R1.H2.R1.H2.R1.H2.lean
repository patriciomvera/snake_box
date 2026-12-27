import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s34818 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 57349) (lf 57349)) (node (lf 1826971) (lf 138552290541646) (lf 1826971) (lf 1826971)) (node (lf 47834057990151) (lf 1098969576328912934) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250155) (lf 6125057704176870785044) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268778629) (lf 3293523) (lf 10268778629) (lf 10268778629)) (node (lf 127554490237064) (lf 123159932829786) (lf 127554490237064) (lf 127554490237064)) (node (lf 53331750412305) (lf 1004413780731969604) (lf 53331750412305) (lf 53331750412305)) (node (lf 7718199347) (lf 7674755343157132083220) (lf 7718199347) (lf 7718199347))) (node (node (lf 936836693155233932) (lf 7084234350616960499728) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16443138213) (lf 1098983321566609416) (lf 16443138213) (lf 16443138213)) (node (lf 14698569931) (lf 1098993770618060882) (lf 14698569931) (lf 14698569931)) (node (lf 2056315) (lf 9002893904764476096550) (lf 2056315) (lf 2056315))) (node (node (lf 10805780629) (lf 136349911810076) (lf 10805780629) (lf 10805780629)) (node (lf 33539064487963) (lf 909808494965243924) (lf 33539064487963) (lf 33539064487963)) (node (lf 7852564517) (lf 8707800026287440527368) (lf 7852564517) (lf 7852564517)) (node (lf 8658067569) (lf 8560226100085774745656) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409359877) (lf 3277107) (lf 1409359877) (lf 1409359877)) (node (lf 6509830161) (lf 8265006131814288850990) (lf 6509830161) (lf 6509830161)) (node (lf 5302214667) (lf 1098971775352168490) (lf 5302214667) (lf 5302214667)) (node (lf 7584211051) (lf 8707610881700160389140) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624270987) (lf 3440993) (lf 13624270987) (lf 13624270987)) (node (lf 102266259726474) (lf 9298239994716249522262) (lf 102266259726474) (lf 102266259726474)) (node (lf 131956429430928) (lf 1098986069003329604) (lf 131956429430928) (lf 131956429430928)) (node (lf 139104933028083) (lf 7231925407792333471780) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013756563) (lf 8265006115321614434320) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675118133396) (lf 860290892316508172) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 138553499271324) (lf 7453115184498247565320) (lf 138553499271324) (lf 138553499271324)) (node (lf 16846119099) (lf 7748515309948968140842) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 100067235512366) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 1098959680724262932) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274567) (lf 8559955859918876213260) (lf 7047274567) (lf 7047274567)) (node (lf 17248952545) (lf 9002920938456868274236) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074183301) (lf 3326269) (lf 11074183301) (lf 11074183301)) (node (lf 160535408844804) (lf 105565599039546) (lf 160535408844804) (lf 160535408844804)) (node (lf 7315480589) (lf 1099000916571226162) (lf 7315480589) (lf 7315480589)) (node (lf 1974385) (lf 8707664924895688933396) (lf 1974385) (lf 1974385))) (node (node (lf 85771571798148) (lf 3178861) (lf 85771571798148) (lf 85771571798148)) (node (lf 1071961176664260774) (lf 129755190755423) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852417045) (lf 1098987168514957382) (lf 7852417045) (lf 7852417045)) (node (lf 16577880279) (lf 8560136017098110894116) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910035) (lf 136349643374616) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651925158) (lf 1044912086343999500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450596896) (lf 6567779555349635563528) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304224719085) (lf 7453367409167124955186) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 86322065875085) (lf 119858981978166) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091067) (lf 936853736860024868) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642343) (lf 9002812825677532119052) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260681) (lf 8560226106682844512324) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208351879) (lf 3244363) (lf 11208351879) (lf 11208351879)) (node (lf 15503646887) (lf 7896134310629814681664) (lf 15503646887) (lf 15503646887)) (node (lf 131405666967751) (lf 1099000916973879352) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419347153) (lf 8560136008302017871892) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1140973577) (lf 3506553) (lf 1140973577) (lf 1140973577)) (node (lf 12550856883) (lf 882780300131205128) (lf 12550856883) (lf 12550856883)) (node (lf 15101255833) (lf 945870277333106768) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710125199416) (lf 8707800041680603316260) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 7896026202252887867526) (lf 7896134288639582126104) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719513) (lf 860285395295158292) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892581) (lf 8707691939896383438856) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 9003056040948131495986) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 119859653066816) (lf 270359) (lf 270359)) (node (lf 1581121) (lf 860288695038050342) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 8707745985290935238668) (lf 7449976939) (lf 7449976939)) (node (lf 3490073) (lf 8707800062571324244042) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155655) (lf 3162411) (lf 155655) (lf 155655)) (node (lf 1564815) (lf 123159932829786) (lf 1564815) (lf 1564815)) (node (lf 1468229559387742214) (lf 882810541734133802) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7584194667) (lf 7231862348601457147924) (lf 7584194667) (lf 7584194667))) (node (node (lf 1006739467) (lf 3359063) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 131956428636256) (lf 1400875) (lf 1400875)) (node (lf 7583965201) (lf 945863686705791044) (lf 7583965201) (lf 7583965201)) (node (lf 16443662515) (lf 8560226080294565445652) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 85771570872336) (lf 1543675923) (lf 1543675923)) (node (lf 16443220153) (lf 666609717040283660) (lf 16443220153) (lf 16443220153)) (node (lf 14698504347) (lf 1062977062656868447) (lf 14698504347) (lf 14698504347)) (node (lf 8389615675) (lf 8707800042780114944038) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805780617) (lf 102265050841116) (lf 10805780617) (lf 10805780617)) (node (lf 32439015923739) (lf 1004417076045676564) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638241477) (lf 9003056017858387312648) (lf 15638241477) (lf 15638241477)) (node (lf 8658034785) (lf 8707908139066776682552) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 12953329821) (lf 9297996782744185028662) (lf 12953329821) (lf 12953329821)) (node (lf 120410416439435) (lf 1004410480989077554) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449927727) (lf 7231889370199221420052) (lf 7449927727) (lf 7449927727))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053944579064422538) (lf 105012756471820) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7718264915) (lf 1004413780866187334) (lf 7718264915) (lf 7718264915)) (node (lf 16980582645) (lf 8707664933691781955620) (lf 16980582645) (lf 16980582645))) (node (node (lf 1220629) (lf 131951059927056) (lf 1220629) (lf 1220629)) (node (lf 65424767508531) (lf 1004410478438940684) (lf 65424767508531) (lf 65424767508531)) (node (lf 794719) (lf 6051198663690790535176) (lf 794719) (lf 794719)) (node (lf 68727732084797) (lf 8560181056392919564330) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14698111115) (lf 113261375242286) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 860280998322323492) (lf 35738222026781) (lf 35738222026781)) (node (lf 6912794663) (lf 6936714439023520940044) (lf 6912794663) (lf 6912794663)) (node (lf 3162371) (lf 9002956967253887303740) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1006706695) (lf 1006706695)) (node (lf 1876133) (lf 9150449853951027707962) (lf 1876133) (lf 1876133)) (node (lf 7315431437) (lf 891817741928415288) (lf 7315431437) (lf 7315431437)) (node (lf 7584194665) (lf 7305739396888977145876) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301985295) (lf 3441009) (lf 5301985295) (lf 5301985295)) (node (lf 7583834159) (lf 860268901815189512) (lf 7583834159) (lf 7583834159)) (node (lf 1761367) (lf 945866978798223434) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 7748515306650433257508) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691175955) (lf 6863008534118911098904) (lf 3691175955) (lf 3691175955)) (node (lf 1515577) (lf 1062972117002059788) (lf 1515577) (lf 1515577)) (node (lf 1843361) (lf 9002749773083725561864) (lf 1843361) (lf 1843361)) (node (lf 16980549869) (lf 8707746006181656166450) (lf 16980549869) (lf 16980549869))) (node (node (lf 10537361549) (lf 138550679928886) (lf 10537361549) (lf 10537361549)) (node (lf 139101174472861) (lf 1004418176631062564) (lf 139101174472861) (lf 139101174472861)) (node (lf 1621357445551800420) (lf 7674674273965792755724) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178765) (lf 8707809066472044118084) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 13356032135) (lf 13356032135)) (node (lf 12416508069) (lf 9298239982621621616704) (lf 12416508069) (lf 12416508069)) (node (lf 131405532717199) (lf 891817742196850748) (lf 131405532717199) (lf 131405532717199)) (node (lf 1085498367919587536) (lf 7453367392674450538516) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214731785) (lf 3375485) (lf 2214731785) (lf 2214731785)) (node (lf 16308986035) (lf 909832137216704520) (lf 16308986035) (lf 16308986035)) (node (lf 15034138776) (lf 1062963874087403600) (lf 15034138776) (lf 15034138776)) (node (lf 16712130793) (lf 8707908128071660404772) (lf 16712130793) (lf 16712130793))) (node (node (lf 18143619751945) (lf 8855401009271242670104) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614297241) (lf 828743701672427540) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990887) (lf 7453367386077380771848) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 9002857885863061717048) (lf 2056439) (lf 2056439))) (node (node (lf 778267) (lf 138551351017536) (lf 778267) (lf 778267)) (node (lf 1153027620231151800) (lf 1004410480183771174) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449960523) (lf 7674755338759085572108) (lf 7449960523) (lf 7449960523)) (node (lf 3522845) (lf 9003056054142271029322) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 1138821) (lf 1138821)) (node (lf 2214830105) (lf 136354475212896) (lf 2214830105) (lf 2214830105)) (node (lf 126458200178887) (lf 909832139498405930) (lf 126458200178887) (lf 126458200178887)) (node (lf 139104396091621) (lf 7748371182666264117268) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885902347) (lf 3490135) (lf 2885902347) (lf 2885902347)) (node (lf 1342104577880973322) (lf 8265105228598277226574) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 123709085573265) (lf 1044942878508122180) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846315699) (lf 8707809040083765051412) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422740499) (lf 105562780467216) (lf 3422740499) (lf 3422740499)) (node (lf 12684927125) (lf 1004392886252634124) (lf 12684927125) (lf 12684927125)) (node (lf 9224371956382669815962) (lf 1099005867393450088) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 9002812842170206535722) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 117658213859356) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 1044940126843371540) (lf 103916399648939) (lf 103916399648939)) (node (lf 15906676901) (lf 6567707499954620760076) (lf 15906676901) (lf 15906676901)) (node (lf 8657838145) (lf 7453367414664683094076) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630814725) (lf 3277113) (lf 4630814725) (lf 4630814725)) (node (lf 15100813465) (lf 113261912113206) (lf 15100813465) (lf 15100813465)) (node (lf 128656686538890) (lf 936846585403932722) (lf 128656686538890) (lf 128656686538890)) (node (lf 16175194319) (lf 9002776801278559600660) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887580933094851559428) (lf 3260771) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449468971) (lf 105015306608690) (lf 7449468971) (lf 7449468971)) (node (lf 133605092909203) (lf 945864786217418822) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 7453313358275015016484) (lf 2023543) (lf 2023543))) (node (node (lf 10268876947) (lf 102264782405656) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 909832137485139980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 7305577260705321746440) (lf 1843423) (lf 1843423)) (node (lf 14020102025499227619388) (lf 8560226092389193351210) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 18143888187405) (lf 131953073193006) (lf 18143888187405) (lf 18143888187405)) (node (lf 1423172670715281436) (lf 860290893927120932) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 15638257831) (lf 8707601870102859120652) (lf 15638257831) (lf 15638257831)) (node (lf 3227907) (lf 8560181070686570725444) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 4764852231) (lf 4764852231)) (node (lf 1324087980348203014) (lf 8265123232001670463546) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 44535523139655) (lf 936849883938816056) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584161873) (lf 8560117993903508357140) (lf 7584161873) (lf 7584161873))) (node (node (lf 13892722831) (lf 3195253) (lf 13892722831) (lf 13892722831)) (node (lf 167133284139054) (lf 738665112055087112) (lf 167133284139054) (lf 167133284139054)) (node (lf 16577650899) (lf 1044957722653294666) (lf 16577650899) (lf 16577650899)) (node (lf 66528440393785) (lf 8560181053094384680996) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10268893319) (lf 7600923333064909127704) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023577) (lf 860277698713649172) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101206689) (lf 8707628889501600137224) (lf 15101206689) (lf 15101206689)) (node (lf 9445872513900345131196) (lf 9002902918560800620594) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805813397) (lf 119859250413626) (lf 10805813397) (lf 10805813397)) (node (lf 532543) (lf 1062954526426628132) (lf 532543) (lf 532543)) (node (lf 16175145191) (lf 8560136003903971360780) (lf 16175145191) (lf 16175145191)) (node (lf 3490065) (lf 8560199086184591867974) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9739988966106397196292) (lf 3539279) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880999) (lf 131955220676686) (lf 15637880999) (lf 15637880999)) (node (lf 8781650092566125297806) (lf 1044940129527726140) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 8707745989688981749780) (lf 1990771) (lf 1990771))) (node (node (lf 114908697059469) (lf 3539325) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685090995) (lf 945860934235734024) (lf 12685090995) (lf 12685090995)) (node (lf 16644833432) (lf 1098992666073096272) (lf 16644833432) (lf 16644833432)) (node (lf 141303956283577) (lf 9002812839971183280166) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330428900450345598996) (lf 100066027552796) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515673) (lf 882810540257738772) (lf 1515673) (lf 1515673)) (node (lf 7315726437) (lf 8707745983091911983112) (lf 7315726437) (lf 7315726437)) (node (lf 2023663) (lf 8560172056890246201400) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 1835104) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 936853736994242598) (lf 1613893) (lf 1613893)) (node (lf 109412288176133265261412394) (lf 8560226075896518934540) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3522847) (lf 9003074071839315427408) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3244337) (lf 1204363) (lf 1204363)) (node (lf 2214797329) (lf 138555109113976) (lf 2214797329) (lf 2214797329)) (node (lf 1035945575865442438) (lf 1044940128319766570) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 138554573168874) (lf 6789149498030877360148) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10403029131) (lf 3490139) (lf 10403029131) (lf 10403029131)) (node (lf 102816082649227) (lf 9298276019115222040654) (lf 102816082649227) (lf 102816082649227)) (node (lf 123159329751184) (lf 1062957277017636932) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121131123) (lf 9003074038853966594068) (lf 8121131123) (lf 8121131123))) (node (node (lf 12013707411) (lf 131951059927056) (lf 12013707411) (lf 12013707411)) (node (lf 846777896962130068) (lf 765688908842614796) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 16980385949) (lf 5460866824533992112136) (lf 16980385949) (lf 16980385949)) (node (lf 16846315739) (lf 7231970447087142141994) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 7896134290838605381660) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 1062954525352886292) (lf 102816351084699) (lf 102816351084699)) (node (lf 9003074085041038983332) (lf 7305577262904345001996) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249050817) (lf 8707746011679214305340) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 13221568645) (lf 13221568645)) (node (lf 8265006124671490523280) (lf 131953610063926) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7315529803) (lf 1062954527366152242) (lf 7315529803) (lf 7315529803)) (node (lf 16040911055) (lf 7453286327881157722132) (lf 16040911055) (lf 16040911055))) (node (node (lf 702640716170477700) (lf 3211625) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971431) (lf 108864469721158) (lf 131403384971431) (lf 131403384971431)) (node (lf 133055538421906) (lf 1062958376529264710) (lf 133055538421906) (lf 133055538421906)) (node (lf 16712130803) (lf 9002839860469435924516) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268876933) (lf 117657945423896) (lf 10268876933) (lf 10268876933)) (node (lf 100617327796375) (lf 945860934504169484) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 8559955857719852957704) (lf 1843297) (lf 1843297)) (node (lf 16980599029) (lf 9002839868166017318962) (lf 16980599029) (lf 16980599029))) (node (node (lf 10478020867438799962132) (lf 105565330604086) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12953559227) (lf 891817740586237988) (lf 12953559227) (lf 12953559227)) (node (lf 16577781927) (lf 7231889365801174908940) (lf 16577781927) (lf 16577781927)) (node (lf 3326211) (lf 8560199085085080240196) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 9597689991) (lf 9597689991)) (node (lf 12282355879) (lf 123158187999296) (lf 12282355879) (lf 12282355879)) (node (lf 100949364644900102929432590) (lf 1044936275599810616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192107217) (lf 7305757411287486660628) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13892706439) (lf 3375481) (lf 13892706439) (lf 13892706439)) (node (lf 1378133375436873746) (lf 801715506838388744) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 16577650839) (lf 1098989372571549770) (lf 16577650839) (lf 16577650839)) (node (lf 113643749955258445950943288) (lf 8560199067492894195748) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642899) (lf 113259898847256) (lf 14429642899) (lf 14429642899)) (node (lf 1515703) (lf 747678908379611156) (lf 1515703) (lf 1515703)) (node (lf 876647) (lf 9002812823478508863496) (lf 876647) (lf 876647)) (node (lf 1007711) (lf 7748569357542543196210) (lf 1007711) (lf 1007711))) (node (node (lf 10537312397) (lf 138550948364346) (lf 10537312397) (lf 10537312397)) (node (lf 1581247) (lf 1098968476817285156) (lf 1581247) (lf 1581247)) (node (lf 16712016101) (lf 7453367388276404027404) (lf 16712016101) (lf 16712016101)) (node (lf 3293461) (lf 8707800060372300988486) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1188963496839159812) (lf 3342673) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 15637717129) (lf 123159664394326) (lf 15637717129) (lf 15637717129)) (node (lf 6510223439) (lf 891820484734795844) (lf 6510223439) (lf 6510223439)) (node (lf 7986896979) (lf 7748524305053594992660) (lf 7986896979) (lf 7986896979))) (node (node (lf 114909770817673) (lf 3441023) (lf 114909770817673) (lf 114909770817673)) (node (lf 12685041829) (lf 1044909887320743944) (lf 12685041829) (lf 12685041829)) (node (lf 67626072629275) (lf 1044957723190165586) (lf 67626072629275) (lf 67626072629275)) (node (lf 17249018089) (lf 7453367402570055188518) (lf 17249018089) (lf 17249018089))) (node (node (lf 101715094462601) (lf 113260167282716) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711688377) (lf 891794096455729172) (lf 16711688377) (lf 16711688377)) (node (lf 7852630117) (lf 8560199052099731406856) (lf 7852630117) (lf 7852630117)) (node (lf 1958079) (lf 7674755362948341383224) (lf 1958079) (lf 1958079))) (node (node (lf 1826977) (lf 117661569302606) (lf 1826977) (lf 1826977)) (node (lf 15302434948) (lf 1044940128051331110) (lf 15302434948) (lf 15302434948)) (node (lf 15906726059) (lf 9002956940865608237068) (lf 15906726059) (lf 15906726059)) (lf 3260709))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 90117) (lf 90117)) (node (lf 1237135) (lf 123159664394326) (lf 1237135) (lf 1237135)) (node (lf 1468229559387799623) (lf 1099000915765919782) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 15772246187) (lf 6567779561946705330196) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268844169) (lf 3342675) (lf 10268844169) (lf 10268844169)) (node (lf 1044936279761125512) (lf 131956025983066) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 62127843434513) (lf 936856487451033668) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 8560199058696801173524) (lf 16577896691) (lf 16577896691))) (node (node (lf 936836693155233928) (lf 7895891089861657165840) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16443138197) (lf 1098953083654496264) (lf 16443138197) (lf 16443138197)) (node (lf 16846119123) (lf 1098993765584724050) (lf 16846119123) (lf 16846119123)) (node (lf 8389615731) (lf 7674737338654227218470) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268876937) (lf 138548935098396) (lf 10268876937) (lf 10268876937)) (node (lf 67624059232307) (lf 1004413777510744084) (lf 67624059232307) (lf 67624059232307)) (node (lf 6778560549) (lf 9002947931467330224136) (lf 6778560549) (lf 6778560549)) (node (lf 8658067553) (lf 8707800052675719594040) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483101701) (lf 3309875) (lf 2483101701) (lf 2483101701)) (node (lf 6510092321) (lf 138550143057966) (lf 6510092321) (lf 6510092321)) (node (lf 58829174300683) (lf 860288695843356722) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584211023) (lf 9002758786880050085908) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 3473761) (lf 11476885643) (lf 11476885643)) (node (lf 128655344124075) (lf 8855446081551400173658) (lf 128655344124075) (lf 128655344124075)) (node (lf 1728595) (lf 1099000917779185732) (lf 1728595) (lf 1728595)) (node (lf 16712114419) (lf 7453286336677250744356) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161240211) (lf 113259361976336) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675520786580) (lf 846753702135431180) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 16913219740) (lf 8559919828922833928200) (lf 16913219740) (lf 16913219740)) (node (lf 9298289549712696230074) (lf 8560172049193664806954) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 102266258800686) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 1099000914557960212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274535) (lf 8707529812508821061644) (lf 7047274535) (lf 7047274535)) (node (lf 17248952513) (lf 8560226102284798001212) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 160535408844804) (lf 7600923351756606799930) (lf 160535408844804) (lf 160535408844804)) (node (lf 7315529797) (lf 860290895269298232) (lf 7315529797) (lf 7315529797)) (node (lf 62129856946281) (lf 9002812830075578630164) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 3195245) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 860264503768612872) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852302357) (lf 1099000917913403462) (lf 7852302357) (lf 7852302357)) (node (lf 16577880247) (lf 8707709969688055742500) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910023) (lf 138548666662936) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651925142) (lf 1044957718492545036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450596896) (lf 7674584199774221926408) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050869) (lf 7674728338052042227762) (lf 17249050869) (lf 17249050869))) (node (node (lf 103914386186389) (lf 123157516910646) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 936838888822538276) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642341) (lf 6936804511016068513804) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293449) (lf 8707800059272789360708) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 13355835527) (lf 13355835527)) (node (lf 15503515783) (lf 9298086860234290741312) (lf 15503515783) (lf 15503515783)) (node (lf 114912858267791) (lf 882810542942093372) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419314385) (lf 8707709960891962720276) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1140957193) (lf 3539321) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 1004410478170505224) (lf 12282388627) (lf 12282388627)) (node (lf 16711868569) (lf 1004418179583852624) (lf 16711868569) (lf 16711868569)) (node (lf 136905775554793) (lf 9002947946860493013028) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1253401) (lf 9150512885654113337368) (lf 1253401) (lf 1253401)) (node (lf 136902151184567) (lf 801722103908155412) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925349) (lf 7231970428395444469768) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 9003074055346641010738) (lf 2105583) (lf 2105583))) (node (node (lf 778273) (lf 123158187999296) (lf 778273) (lf 778273)) (node (lf 4362575929) (lf 860290894061338662) (lf 4362575929) (lf 4362575929)) (node (lf 8255283307) (lf 9002893890470824935436) (lf 8255283307) (lf 8255283307)) (node (lf 3375389) (lf 9002947967751213940810) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155659) (lf 3195179) (lf 155659) (lf 155659)) (node (lf 1826959) (lf 131956025983066) (lf 1826959) (lf 1826959)) (node (lf 12027736550504854511622) (lf 882798991828877354) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8389533805) (lf 7305649324896429572116) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812045835) (lf 3408215) (lf 1812045835) (lf 1812045835)) (node (lf 32438747488267) (lf 138553498501216) (lf 32438747488267) (lf 32438747488267)) (node (lf 62128917192721) (lf 945863680263340100) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 8707800032884510294036) (lf 16577880275) (lf 16577880275))) (node (node (lf 1812111379) (lf 95667175669776) (lf 1812111379) (lf 1812111379)) (node (lf 12416491669) (lf 1004384090159480844) (lf 12416491669) (lf 12416491669)) (node (lf 16846119067) (lf 1062977070374420584) (lf 16846119067) (lf 16846119067)) (node (lf 8255266907) (lf 9002956955159259398182) (lf 8255266907) (lf 8255266907))) (node (node (lf 12416458905) (lf 105563585773596) (lf 12416458905) (lf 12416458905)) (node (lf 67623924949035) (lf 945860935041040404) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638241445) (lf 9003074032256896827400) (lf 15638241445) (lf 15638241445)) (node (lf 8658034753) (lf 9003056044246666379320) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 4630618117) (lf 4630618117)) (node (lf 15100813469) (lf 105565330604086) (lf 15100813469) (lf 15100813469)) (node (lf 129206509461643) (lf 891817741525762098) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449731119) (lf 7453250299084138692628) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 3162467) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 105013293342740) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 936857586962661446) (lf 6107586579) (lf 6107586579)) (node (lf 16712114405) (lf 9002812838871671652388) (lf 16712114405) (lf 16712114405))) (node (node (lf 1946361877) (lf 85772107743256) (lf 1946361877) (lf 1946361877)) (node (lf 30239992635415) (lf 891817738975625228) (lf 30239992635415) (lf 30239992635415)) (node (lf 778331) (lf 6789068426640514777096) (lf 778331) (lf 778331)) (node (lf 68727732019261) (lf 8707755008982864412714) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698373275) (lf 117659421818926) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 860285396368900132) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040927463) (lf 7231862344203410636812) (lf 16040927463) (lf 16040927463)) (node (lf 3187075) (lf 8707908141265799938108) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 119859250413626) (lf 1368103) (lf 1368103)) (node (lf 1495254455284219916) (lf 909832140437930040) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 8657969261) (lf 7453313349478921994260) (lf 8657969261) (lf 8657969261))) (node (node (lf 9731956875) (lf 3457393) (lf 9731956875) (lf 9731956875)) (node (lf 7583686673) (lf 666607518017028104) (lf 7583686673) (lf 7583686673)) (node (lf 12618104422856248672278) (lf 1004418179181199434) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 8560172045895129923620) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659603) (lf 7600878297068635340824) (lf 5838659603) (lf 5838659603)) (node (lf 35737953558553) (lf 1098983321835044876) (lf 35737953558553) (lf 35737953558553)) (node (lf 17248821457) (lf 8707610875103090622472) (lf 17248821457) (lf 17248821457)) (node (lf 139104664527037) (lf 9002893911361545863218) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12684861595) (lf 105565599039546) (lf 12684861595) (lf 12684861595)) (node (lf 16980091037) (lf 1044925280483270692) (lf 16980091037) (lf 16980091037)) (node (lf 1621361843598311524) (lf 8560117989505461846028) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3244301) (lf 8707908145663846449220) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3440975) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11208532105) (lf 117661569302606) (lf 11208532105) (lf 11208532105)) (node (lf 131405532684431) (lf 909832140706365500) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731837136) (lf 7674728321559367811092) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5435957257) (lf 3391869) (lf 5435957257) (lf 5435957257)) (node (lf 16308920467) (lf 909801897895477256) (lf 16308920467) (lf 16308920467)) (node (lf 136354475983000) (lf 1062963868517261392) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712130745) (lf 9003056033251550101540) (lf 16712130745) (lf 16712130745))) (node (node (lf 31337759285257) (lf 9298122867041077215256) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581241) (lf 1004403881905946644) (lf 1581241) (lf 1581241)) (node (lf 1990891) (lf 7674728314962298044424) (lf 1990891) (lf 1990891)) (node (lf 2056431) (lf 7453367412465659838520) (lf 2056431) (lf 2056431))) (node (node (lf 188431) (lf 1687630) (lf 188431) (lf 188431)) (node (lf 9445602264933595545760) (lf 891817740720455718) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8255266891) (lf 8560199054298754662412) (lf 8255266891) (lf 8255266891)) (node (lf 3359007) (lf 9003074068540780544074) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 1204357) (lf 1204357)) (node (lf 2214830097) (lf 138553498501216) (lf 2214830097) (lf 2214830097)) (node (lf 117661570228358) (lf 936853737262678058) (lf 117661570228358) (lf 117661570228358)) (node (lf 1135039063399416036) (lf 8560027921910960783380) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5033517067) (lf 3539287) (lf 5033517067) (lf 5033517067)) (node (lf 1342130966965370923) (lf 9150548944137946316878) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 132505178595473) (lf 1044942872669577284) (lf 132505178595473) (lf 132505178595473)) (node (lf 16309182643) (lf 9002956945263654748180) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 1179664) (lf 5570453523) (lf 5570453523)) (node (lf 16443220133) (lf 860278797688422412) (lf 16443220133) (lf 16443220133)) (node (lf 16980386011) (lf 1099008064269221996) (lf 16980386011) (lf 16980386011)) (node (lf 16980599019) (lf 7674674290458467172394) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 119857237147676) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648923) (lf 1044916484390510612) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443547845) (lf 6789068428839538032652) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 7674728343549600366652) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9463472261) (lf 3326265) (lf 9463472261) (lf 9463472261)) (node (lf 12953329809) (lf 117659958689846) (lf 12953329809) (lf 12953329809)) (node (lf 128657491845258) (lf 945860937054306354) (lf 128657491845258) (lf 128657491845258)) (node (lf 16175194287) (lf 6936777493816350752788) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720907) (lf 3309923) (lf 86321394720907) (lf 86321394720907)) (node (lf 25841409253391) (lf 105015709261880) (lf 25841409253391) (lf 25841409253391)) (node (lf 133055538446547) (lf 945864779774967878) (lf 133055538446547) (lf 133055538446547)) (node (lf 8121147479) (lf 7674674287159932289060) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 105563317338136) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 909804096918732812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 7453151213295266594824) (lf 1827035) (lf 1827035)) (node (lf 14020102025499227553852) (lf 9002947950159027896362) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 33537319477269) (lf 136351119769646) (lf 33537319477269) (lf 33537319477269)) (node (lf 1423205656265465914) (lf 882810541331480612) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16040911047) (lf 9002749775282748817420) (lf 16040911047) (lf 16040911047)) (node (lf 3260675) (lf 8707755023276515573828) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617434119) (lf 3211591) (lf 2617434119) (lf 2617434119)) (node (lf 1324114369164197927) (lf 113262583201856) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 44535523106831) (lf 945860937456959544) (lf 44535523106831) (lf 44535523106831)) (node (lf 8657969233) (lf 8707691946493453205524) (lf 8657969233) (lf 8657969233))) (node (node (lf 11745222795) (lf 3277173) (lf 11745222795) (lf 11745222795)) (node (lf 167133283991568) (lf 860278797419986952) (lf 167133283991568) (lf 167133283991568)) (node (lf 14430134423) (lf 1062960575552520266) (lf 14430134423) (lf 14430134423)) (node (lf 70926621122665) (lf 8707755005684329529380) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282175639) (lf 7896071238244798824472) (lf 12282175639) (lf 12282175639)) (node (lf 1405158271937331224) (lf 738671709124853780) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 843877) (lf 7231925392399170682888) (lf 843877) (lf 843877)) (node (lf 1056887) (lf 7748542335944778924082) (lf 1056887) (lf 1056887))) (node (node (lf 10805813389) (lf 123157785346106) (lf 10805813389) (lf 10805813389)) (node (lf 516155) (lf 1062939679261450276) (lf 516155) (lf 516155)) (node (lf 16712016103) (lf 8707709956493916209164) (lf 16712016103) (lf 16712016103)) (node (lf 3178773) (lf 8707773038774536716358) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1188959098322862084) (lf 3211601) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637733513) (lf 136353267253326) (lf 15637733513) (lf 15637733513)) (node (lf 8781650092566125265038) (lf 1062954528037240892) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255348851) (lf 9002893894868871446548) (lf 8255348851) (lf 8255348851))) (node (node (lf 88520417976457) (lf 3359103) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416606373) (lf 945830694914506760) (lf 12416606373) (lf 12416606373)) (node (lf 1794139) (lf 1099000918584492112) (lf 1794139) (lf 1794139)) (node (lf 16712114409) (lf 7674674288259443916838) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330428900450345598984) (lf 102265050841116) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2039993) (lf 882786897200971796) (lf 2039993) (lf 2039993)) (node (lf 7852597349) (lf 9002893888271801679880) (lf 7852597349) (lf 7852597349)) (node (lf 2023647) (lf 8707746009480191049784) (lf 2023647) (lf 2023647))) (node (node (lf 1319063) (lf 1966192) (lf 1319063) (lf 1319063)) (node (lf 1867973) (lf 936839988334166054) (lf 1867973) (lf 1867973)) (node (lf 16040960235) (lf 8707800028486463782924) (lf 16040960235) (lf 16040960235)) (node (lf 3178789) (lf 9003056058540317540434) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 80273610948740) (lf 3162419) (lf 80273610948740) (lf 80273610948740)) (node (lf 4362346521) (lf 6863008546213539004462) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 1062954526829281322) (lf 1663051) (lf 1663051)) (node (lf 138554371817700) (lf 6936723450620822208532) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 129205167055019) (lf 8855419057754612645974) (lf 129205167055019) (lf 129205167055019)) (node (lf 131955422773392) (lf 1062957271447494724) (lf 131955422773392) (lf 131955422773392)) (node (lf 68727597867109) (lf 8560036937906308562980) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161191059) (lf 136349106503696) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675520901284) (lf 860285394758287372) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 16913268954) (lf 6051162634893771505672) (lf 16913268954) (lf 16913268954)) (node (lf 16846315707) (lf 9002857878166480322602) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 8043744272225569259548) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109995) (lf 1062930883168428052) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892455) (lf 7453151215494289850380) (lf 1892455) (lf 1892455)) (node (lf 17249018097) (lf 9002893916859104002108) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000375941) (lf 3178813) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 7896134305132256542774) (lf 1351717) (lf 1351717)) (node (lf 5436432397) (lf 1098976173398417458) (lf 5436432397) (lf 5436432397)) (node (lf 16040911023) (lf 7674647256766074994708) (lf 16040911023) (lf 16040911023))) (node (node (lf 79174300680324) (lf 3309929) (lf 79174300680324) (lf 79174300680324)) (node (lf 131403384971407) (lf 111063492976714) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089990970954113170) (lf 1062958370959122502) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130791) (lf 7231970443788607258660) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 119856968712216) (lf 10537312389) (lf 10537312389)) (node (lf 135801968418983) (lf 945832893937762316) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922192) (lf 8707529810309797806088) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 16980599021) (lf 7231970451485188653106) (lf 16980599021) (lf 16980599021))) (node (node (lf 10478020867438799962124) (lf 1490998) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 106115557187741) (lf 1004411579561197604) (lf 106115557187741) (lf 106115557187741)) (node (lf 15503777959) (lf 9002776796880513089548) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 8707773037675025088580) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 10134560903) (lf 10134560903)) (node (lf 11745419399) (lf 131954281152576) (lf 11745419399) (lf 11745419399)) (node (lf 114912858300615) (lf 1062954527768805432) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192074449) (lf 7453331363877431509012) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13892968591) (lf 3408249) (lf 13892968591) (lf 13892968591)) (node (lf 1378164162030911539) (lf 860288693024784392) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 135804116164807) (lf 1098989367538212938) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515448) (lf 8707773020082839044132) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159239) (lf 117657945423896) (lf 12282159239) (lf 12282159239)) (node (lf 12416639129) (lf 1004393986301149204) (lf 12416639129) (lf 12416639129)) (node (lf 942183) (lf 7231952413996934955016) (lf 942183) (lf 942183)) (node (lf 974943) (lf 9002947954557074407474) (lf 974943) (lf 974943))) (node (node (lf 12684861589) (lf 1572928) (lf 12684861589) (lf 12684861589)) (node (lf 1564859) (lf 1099000915631702052) (lf 1564859) (lf 1564859)) (node (lf 16712081641) (lf 7674728317161321299980) (lf 16712081641) (lf 16712081641)) (node (lf 3375385) (lf 9003056051943247773766) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9731907719) (lf 3162451) (lf 9731907719) (lf 9731907719)) (node (lf 15637880969) (lf 131955757547606) (lf 15637880969) (lf 15637880969)) (node (lf 7583965263) (lf 1004411581708681284) (lf 7583965263) (lf 7583965263)) (node (lf 7986896947) (lf 8560181044298291658772) (lf 7986896947) (lf 7986896947))) (node (node (lf 720655664502898824) (lf 3506559) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12685041813) (lf 1062954524547579912) (lf 12685041813) (lf 12685041813)) (node (lf 12765570287405265141786) (lf 1062964973599031378) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018041) (lf 7748515307749944885286) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268893321) (lf 119857237147676) (lf 10268893321) (lf 10268893321)) (node (lf 136902151184537) (lf 1004411578487455764) (lf 136902151184537) (lf 136902151184537)) (node (lf 7315693637) (lf 8707773004689676255240) (lf 7315693637) (lf 7315693637)) (node (lf 9445859000902036996286) (lf 8560199078488010473528) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269911) (lf 119860592590926) (lf 1269911) (lf 1269911)) (node (lf 15302434948) (lf 1044926379995160614) (lf 15302434948) (lf 15302434948)) (node (lf 16040943819) (lf 8707908114877520871436) (lf 16040943819) (lf 16040943819)) (lf 3309861))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (node (lf 1564823) (lf 131955757547606) (lf 1564823) (lf 1564823)) (node (lf 1468220762757849094) (lf 860288695306485802) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 9224444023324234301610) (lf 6789140490831622602772) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 684626317392527492) (lf 3375445) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127555698213000) (lf 136354072559706) (lf 127555698213000) (lf 127555698213000)) (node (lf 7584096337) (lf 936856481008582724) (lf 7584096337) (lf 7584096337)) (node (lf 16846332147) (lf 8707773011286746021908) (lf 16846332147) (lf 16846332147))) (node (node (lf 936836693155217544) (lf 8264825971336519286800) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12685090981) (lf 1099000913752653832) (lf 12685090981) (lf 12685090981)) (node (lf 14698569883) (lf 1099000918718709842) (lf 14698569883) (lf 14698569883)) (node (lf 8389615723) (lf 8560199068592405823526) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416393365) (lf 6863008536317934354460) (lf 12416393365) (lf 12416393365)) (node (lf 33539064422427) (lf 936853735786283028) (lf 33539064422427) (lf 33539064422427)) (node (lf 15906709733) (lf 9002956938666584981512) (lf 15906709733) (lf 15906709733)) (node (lf 8658067521) (lf 9002947957855609290808) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630585349) (lf 3326259) (lf 4630585349) (lf 4630585349)) (node (lf 10805813401) (lf 7084387493895012302902) (lf 10805813401) (lf 10805813401)) (node (lf 12175328519692063694858) (lf 882810542271004722) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7584210991) (lf 6789167512429386874900) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 3490145) (lf 13624369291) (lf 13624369291)) (node (lf 128654538793098) (lf 9150593986731289870426) (lf 128654538793098) (lf 128654538793098)) (node (lf 6107619411) (lf 909835989198389318) (lf 6107619411) (lf 6107619411)) (node (lf 16980549875) (lf 7748434241857140441124) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161436819) (lf 119856431841296) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 882810539720867852) (lf 1499191) (lf 1499191)) (node (lf 16913268892) (lf 8707493781512778776584) (lf 16913268892) (lf 16913268892)) (node (lf 2072701) (lf 8707746001783609655338) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 105564793733166) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 860278799299035172) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449927751) (lf 9002677717688710758412) (lf 7449927751) (lf 7449927751)) (node (lf 17248821441) (lf 8707800054874742849596) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 13221798021) (lf 13221798021)) (node (lf 160535408844804) (lf 7896071256936496496698) (lf 160535408844804) (lf 160535408844804)) (node (lf 5436383245) (lf 882810542673657912) (lf 5436383245) (lf 5436383245)) (node (lf 70926084186217) (lf 6936804515414115024916) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3154255887) (lf 3244397) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664227982) (lf 630578720997998600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 186924762021956) (lf 936859785985917002) (lf 186924762021956) (lf 186924762021956)) (node (lf 16577781975) (lf 9002857874867945439268) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 7084333434206809341976) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 1062954524816015372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843409) (lf 8560027915313891016712) (lf 1843409) (lf 1843409)) (node (lf 17249050861) (lf 7748515314347014651954) (lf 17249050861) (lf 17249050861))) (node (node (lf 10537361557) (lf 131953610063926) (lf 10537361557) (lf 10537361557)) (node (lf 12953559197) (lf 945860936114782244) (lf 12953559197) (lf 12953559197)) (node (lf 13282196226605860044900) (lf 7231952416195958210572) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326217) (lf 9002947964452679057476) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 8043744292016778559552) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 882808887433527356) (lf 131405532717255) (lf 131405532717255)) (node (lf 9445818464107210014928) (lf 9002857866071852417044) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 44531361882121) (lf 3187075) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308953267) (lf 891817738707189768) (lf 16308953267) (lf 16308953267)) (node (lf 16711950489) (lf 1044949475577888848) (lf 16711950489) (lf 16711950489)) (node (lf 16712130805) (lf 8707809048879858073636) (lf 16712130805) (lf 16712130805))) (node (node (lf 13745439023113) (lf 9298086838244058185752) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 1004400583371014164) (lf 12416639129) (lf 12416639129)) (node (lf 1990885) (lf 8707709954294892953608) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 7231970454783723536440) (lf 2105567) (lf 2105567))) (node (node (lf 221207) (lf 131954281152576) (lf 221207) (lf 221207)) (node (lf 96718788228421268288241696) (lf 882810541465698342) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 8560181039900245147660) (lf 7315742795) (lf 7315742795)) (node (lf 3391773) (lf 8560235117180634153034) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1161938600137375748) (lf 3244331) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8191210140627507527822) (lf 136354072559706) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 1004410480452206634) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314408036) (lf 7453223277486374420500) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885787659) (lf 3424599) (lf 2885787659) (lf 2885787659)) (node (lf 58827831894059) (lf 136355548954736) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396716473473078771728) (lf 1004418178778546244) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577880243) (lf 9002947938064399990804) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 100065222246416) (lf 3422724115) (lf 3422724115)) (node (lf 16443187365) (lf 860277698176778252) (lf 16443187365) (lf 16443187365)) (node (lf 138003407855819) (lf 1099005865245966440) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255266875) (lf 9003074048749571244070) (lf 8255266875) (lf 8255266875))) (node (node (lf 12416393353) (lf 7600923335263932383260) (lf 12416393353) (lf 12416393353)) (node (lf 94905178124558541550665754) (lf 945837291984273428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443613413) (lf 6051198665889813790732) (lf 16443613413) (lf 16443613413)) (node (lf 8657969249) (lf 9003074058645175894072) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 2483200005) (lf 2483200005)) (node (lf 10805780625) (lf 8043645207327418089526) (lf 10805780625) (lf 10805780625)) (node (lf 128657491869899) (lf 909832140035276850) (lf 128657491869899) (lf 128657491869899)) (node (lf 16175194347) (lf 7748398204264028389396) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140957195) (lf 3195235) (lf 1140957195) (lf 1140957195)) (node (lf 3154468903) (lf 105014367084580) (lf 3154468903) (lf 3154468903)) (node (lf 12470512453668972421138) (lf 936857580520210502) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16980549861) (lf 6936804524210208047140) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182728842672787832836) (lf 95667712540696) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 891789698409218060) (lf 65424633258023) (lf 65424633258023)) (node (lf 778327) (lf 6936642379230459625480) (lf 778327) (lf 778327)) (node (lf 68727329366077) (lf 8560199070791429079082) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 119858445107246) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 801730900001177636) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577798375) (lf 7453223273088327909388) (lf 16577798375) (lf 16577798375)) (node (lf 3195139) (lf 9003056046445689634876) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (node (lf 56628540203047) (lf 131953878499386) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495254455284170764) (lf 909828286174543928) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 7584194641) (lf 7674674278363839266836) (lf 7584194641) (lf 7584194641))) (node (node (lf 9731956871) (lf 3482023) (lf 9731956871) (lf 9731956871)) (node (lf 7583834129) (lf 1004384089891045384) (lf 7583834129) (lf 7583834129)) (node (lf 12618104422856248573974) (lf 1044946177043005514) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 8707745998485074772004) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 8043600154838469885976) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023607) (lf 1098955282677751820) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101206689) (lf 7231889363602151653384) (lf 15101206689) (lf 15101206689)) (node (lf 16980549821) (lf 7453376416366379712562) (lf 16980549821) (lf 16980549821))) (node (node (lf 88521223348365) (lf 1523770) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135012671898730652) (lf 1044940127917113380) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1621361844068098148) (lf 8707691942095406694412) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3293453) (lf 9003056050843736145988) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3457359) (lf 1122313) (lf 1122313)) (node (lf 15637733541) (lf 119860592590926) (lf 15637733541) (lf 15637733541)) (node (lf 8781650092566125297862) (lf 936853738470637628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731804368) (lf 7748515297854340235284) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 82209907356971112272592904) (lf 3416479) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 133603213598867) (lf 936853734980976648) (lf 133603213598867) (lf 133603213598867)) (node (lf 16644751512) (lf 1062972121565462608) (lf 16644751512) (lf 16644751512)) (node (lf 141303956283625) (lf 9003074047650059616292) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31338296188937) (lf 9298239960631389061144) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526425) (lf 860290892853379092) (lf 12953526425) (lf 12953526425)) (node (lf 133056612319460) (lf 7748515291257270468616) (lf 133056612319460) (lf 133056612319460)) (node (lf 2056415) (lf 7674728341350577111096) (lf 2056415) (lf 2056415))) (node (node (lf 778263) (lf 1753174) (lf 778263) (lf 778263)) (node (lf 1153027620231151776) (lf 1004411579695415334) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8255266859) (lf 8707773006888699510796) (lf 8255266859) (lf 8255266859)) (node (lf 3440927) (lf 8707908152260916215888) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 1138823) (lf 1138823)) (node (lf 4362346525) (lf 136355548954736) (lf 4362346525) (lf 4362346525)) (node (lf 126457663250566) (lf 945860936517435434) (lf 126457663250566) (lf 126457663250566)) (node (lf 1135039063399416036) (lf 8707601874500905631764) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 80396297311661228071944203) (lf 3359067) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1342130966160039946) (lf 9298122896727891165262) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 132506252353681) (lf 1044957722250641476) (lf 132506252353681) (lf 132506252353681)) (node (lf 9224480056519836713138) (lf 8707908119275567382548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 113259361976336) (lf 10134659219) (lf 10134659219)) (node (lf 16443220117) (lf 1004393985764278284) (lf 16443220117) (lf 16443220117)) (node (lf 15101288605) (lf 1099008059235991647) (lf 15101288605) (lf 15101288605)) (node (lf 16980599003) (lf 8560118005998136262698) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 131951865233436) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 1044957719029415956) (lf 103916399583387) (lf 103916399583387)) (node (lf 16443547813) (lf 6936642381429482881036) (lf 16443547813) (lf 16443547813)) (node (lf 17249050865) (lf 7748515319844572790844) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 10000343173) (lf 10000343173)) (node (lf 15100813457) (lf 119858981978166) (lf 15100813457) (lf 15100813457)) (node (lf 1053962173398212746) (lf 1044940128856637490) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943823) (lf 7231925398996240449556) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720901) (lf 3342691) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049810471) (lf 105015977697340) (lf 61026049810471) (lf 61026049810471)) (node (lf 119861130453138) (lf 1004418178912763974) (lf 119861130453138) (lf 119861130453138)) (node (lf 8121147447) (lf 8560118002699601379364) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657349) (lf 1245208) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957927) (lf 1004413776973873164) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 7674512142180183867400) (lf 1827031) (lf 1827031)) (node (lf 14020102025498824900668) (lf 9003074050948594499626) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 33537050976269) (lf 138550143057966) (lf 33537050976269) (lf 33537050976269)) (node (lf 1423205656064114716) (lf 882795693293994020) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16040911015) (lf 7231871351402665394188) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 9002902928456405270596) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764917767) (lf 3227975) (lf 4764917767) (lf 4764917767)) (node (lf 1324114368627269638) (lf 117660629778496) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 100949364644900102929465414) (lf 1004418177973239864) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225898279995991999184976) (lf 9002839851673342902292) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13892706443) (lf 3342709) (lf 13892706443) (lf 13892706443)) (node (lf 167133284139024) (lf 860280996443275272) (lf 167133284139024) (lf 167133284139024)) (node (lf 16577650887) (lf 1062960569982378058) (lf 16577650887) (lf 16577650887)) (node (lf 70926621122617) (lf 9002902910864219226148) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14429659287) (lf 8043645190834743672856) (lf 14429659287) (lf 14429659287)) (node (lf 1405189058732695606) (lf 1004392886789505044) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 876645) (lf 7453286321284087955464) (lf 876645) (lf 876645)) (node (lf 1056863) (lf 8560199075189475590194) (lf 1056863) (lf 1056863))) (node (node (lf 12684894365) (lf 131953878499386) (lf 12684894365) (lf 12684894365)) (node (lf 516151) (lf 1062972118612672548) (lf 516151) (lf 516151)) (node (lf 136905372803301) (lf 9002857861673805905932) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227925) (lf 9002920943954426413126) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1188963496369373188) (lf 3244369) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416491657) (lf 138552290541646) (lf 12416491657) (lf 12416491657)) (node (lf 8781650092016033906830) (lf 1098983325056270396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 7453376399873705295892) (lf 7852679251) (lf 7852679251))) (node (node (lf 114908697043081) (lf 3383707) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416606357) (lf 1004418174752014344) (lf 12416606357) (lf 12416606357)) (node (lf 67626072694859) (lf 1044950575089516626) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905641238713) (lf 7231970444888118886438) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 84122774184073) (lf 105563585773596) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 1004410478975811604) (lf 16711622809) (lf 16711622809)) (node (lf 7047258181) (lf 9002902895471056437256) (lf 7047258181) (lf 7047258181)) (node (lf 2023615) (lf 9002893914660080746552) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 2031736) (lf 1319055) (lf 1319055)) (node (lf 1613956) (lf 945860936248999974) (lf 1613956) (lf 1613956)) (node (lf 16846266603) (lf 9002947933666353479692) (lf 16846266603) (lf 16846266603)) (node (lf 3195173) (lf 9003074085033454960744) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1089541) (lf 3195187) (lf 1089541) (lf 1089541)) (node (lf 6509830169) (lf 7084369475098456277038) (lf 6509830169) (lf 6509830169)) (node (lf 6107553867) (lf 1062942977796333610) (lf 6107553867) (lf 6107553867)) (node (lf 138554573168868) (lf 7231871355800711905300) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13624254603) (lf 3375457) (lf 13624254603) (lf 13624254603)) (node (lf 129204361715851) (lf 9150566962934502342742) (lf 129204361715851) (lf 129204361715851)) (node (lf 1080987069898670224) (lf 1062972120760156228) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8389599349) (lf 8707610890496253411364) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013723795) (lf 138548129792016) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675520901268) (lf 801717705861644300) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 15034171548) (lf 6789032397843495747592) (lf 15034171548) (lf 15034171548)) (node (lf 16846250203) (lf 7305793452179133595690) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 8855401011470265925660) (lf 10537361547) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 1062972117538930708) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7449944167) (lf 7674512144379207122956) (lf 7449944167) (lf 7449944167)) (node (lf 17249018081) (lf 8707755018878469062716) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074117765) (lf 3244349) (lf 11074117765) (lf 11074117765)) (node (lf 19596091396) (lf 8855364996966898057270) (lf 19596091396) (lf 19596091396)) (node (lf 7315480645) (lf 1098983324385181746) (lf 7315480645) (lf 7315480645)) (node (lf 16040714415) (lf 7748434233061047418900) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771571798154) (lf 3342697) (lf 85771571798154) (lf 85771571798154)) (node (lf 131403384938639) (lf 115461539487826) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852417093) (lf 1062972120894373958) (lf 7852417093) (lf 7852417093)) (node (lf 16712130775) (lf 7453331372673524531236) (lf 16712130775) (lf 16712130775))) (node (node (lf 702645114753925252) (lf 123155503644696) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135801968320663) (lf 1004418175020449804) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457250336) (lf 9002677715489687502856) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 139105067180221) (lf 9002857882564526833714) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10478020865789331144716) (lf 113261912113206) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 139101174472891) (lf 909832139095752740) (lf 139101174472891) (lf 139101174472891)) (node (lf 9076870068535266164902) (lf 7231925394598193938444) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178761) (lf 9002920942854914785348) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3162443) (lf 11208302727) (lf 11208302727)) (node (lf 15503581351) (lf 136352327729216) (lf 15503581351) (lf 15503581351)) (node (lf 131405666967755) (lf 1062950674377728056) (lf 131405666967755) (lf 131405666967755)) (node (lf 141303419347177) (lf 7674692292762348781588) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7600842263877932630150) (lf 3424633) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1378164161762451474) (lf 860290892048072712) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 9076798001593970114710) (lf 1099000918181838922) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 9002920925262728740900) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429642887) (lf 119856968712216) (lf 14429642887) (lf 14429642887)) (node (lf 16711622839) (lf 860280997248581652) (lf 16711622839) (lf 16711622839)) (node (lf 942187) (lf 7453313342881852227592) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 8560235103986494619698) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12684861581) (lf 113262583201856) (lf 12684861581) (lf 12684861581)) (node (lf 1564855) (lf 860280998456541222) (lf 1564855) (lf 1564855)) (node (lf 1117024664621465828) (lf 7748515293456293724172) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408153) (lf 9003074066341757288518) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10268778631) (lf 3195219) (lf 10268778631) (lf 10268778631)) (node (lf 101166211170440) (lf 136353804124246) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465169) (lf 909834889686761540) (lf 5436465169) (lf 5436465169)) (node (lf 8255332435) (lf 8707754996888236507156) (lf 8255332435) (lf 8255332435))) (node (node (lf 7674566190327676371080) (lf 3539327) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16443220147) (lf 1062924286098661384) (lf 16443220147) (lf 16443220147)) (node (lf 12765696389844703002650) (lf 1062964968028889170) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16712016057) (lf 8560172046994641551398) (lf 16712016057) (lf 16712016057))) (node (node (lf 12416393367) (lf 123155772080156) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 909808493555867668) (lf 1531963) (lf 1531963)) (node (lf 7315693605) (lf 9002920909869565952008) (lf 7315693605) (lf 7315693605)) (node (lf 2105473) (lf 8707773031077955321912) (lf 2105473) (lf 2105473))) (node (node (lf 1269903) (lf 123159127523406) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 1062954526560845862) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 9003056020057410568204) (lf 16040943787) (lf 16040943787)) (lf 3326245))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 90119) (lf 90119)) (node (lf 1826967) (lf 136353804124246) (lf 1826967) (lf 1826967)) (node (lf 1468229558850871302) (lf 860290894329774122) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1941613) (lf 6936714443421567451156) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3391829) (lf 1138699) (lf 1138699)) (node (lf 127555698196616) (lf 138553095848026) (lf 127555698196616) (lf 127555698196616)) (node (lf 6510223377) (lf 1004417079266902084) (lf 6510223377) (lf 6510223377)) (node (lf 16443662547) (lf 9002920916466635718676) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 9297843639466133225488) (lf 1204243) (lf 1204243)) (node (lf 12685090965) (lf 860268902083624972) (lf 12685090965) (lf 12685090965)) (node (lf 16846119115) (lf 1062977068226936936) (lf 16846119115) (lf 16846119115)) (node (lf 8389615707) (lf 8560226090190170095654) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715631349897) (lf 9150404801462079504412) (lf 101715631349897) (lf 101715631349897)) (node (lf 67624059232299) (lf 936830092729516052) (lf 67624059232299) (lf 67624059232299)) (node (lf 16443580645) (lf 8707908112678497615880) (lf 16443580645) (lf 16443580645)) (node (lf 8658034801) (lf 9002956965054864048184) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 10805813393) (lf 9150422830154240180278) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 882803389875388466) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960527) (lf 6936741465019331723284) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624500363) (lf 3514795) (lf 13624500363) (lf 13624500363)) (node (lf 128655344099466) (lf 9298276025712291807322) (lf 128655344099466) (lf 128655344099466)) (node (lf 7718232147) (lf 909835982755938374) (lf 7718232147) (lf 7718232147)) (node (lf 139104933028069) (lf 8560090981101837107236) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7748434236364146507923) (lf 123154966773776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 882782499154460684) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 9002641686692668473352) (lf 1826911) (lf 1826911)) (node (lf 68727732084845) (lf 9002893906963499352106) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627467) (lf 1425454) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 1004393987374891044) (lf 1548349) (lf 1548349)) (node (lf 7449927719) (lf 6789140486433576091660) (lf 7449927719) (lf 7449927719)) (node (lf 9482761497348356702400) (lf 9002947960054632546364) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 1351813) (lf 8855301948771138011194) (lf 1351813) (lf 1351813)) (node (lf 7315529741) (lf 1004410481391730744) (lf 7315529741) (lf 7315529741)) (node (lf 62129722695761) (lf 7231952420594004721684) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301739535) (lf 3285391) (lf 5301739535) (lf 5301739535)) (node (lf 4362461201) (lf 1004379691844468744) (lf 4362461201) (lf 4362461201)) (node (lf 186924762021908) (lf 936859779543466058) (lf 186924762021908) (lf 186924762021908)) (node (lf 16577781943) (lf 7674728330355460833316) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 9297942723055982067736) (lf 5838675991) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 1062926485121916940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2105569) (lf 8707601867903835865096) (lf 2105569) (lf 2105569)) (node (lf 17249050813) (lf 8560172053591711318066) (lf 17249050813) (lf 17249050813))) (node (node (lf 103914386186381) (lf 136351656640566) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980123837) (lf 945846088077295652) (lf 16980123837) (lf 16980123837)) (node (lf 13282196226605860044900) (lf 7453313345080875483148) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522827) (lf 8560235113882099269700) (lf 3522827) (lf 3522827)))) (node (node (node (lf 13355901063) (lf 3490125) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981531652230) (lf 8855446067257749012544) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113813078204559) (lf 1004410481660166204) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837160) (lf 7305793440084505690132) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5435957261) (lf 3219847) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 891787499385962504) (lf 12550824083) (lf 12550824083)) (node (lf 16644833494) (lf 1044949469739343952) (lf 16644833494) (lf 16644833494)) (node (lf 136905775554745) (lf 9002956954059747770404) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31337759301641) (lf 8043744270026546003992) (lf 31337759301641) (lf 31337759301641)) (node (lf 16711622839) (lf 860288693830090772) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 9002857859474782650376) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 7748479288848530505784) (lf 2105535) (lf 2105535))) (node (node (lf 221199) (lf 136352327729216) (lf 221199) (lf 221199)) (node (lf 869299194305118368) (lf 882796792805621798) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315742763) (lf 9002902897670079692812) (lf 7315742763) (lf 7315742763)) (node (lf 3490077) (lf 8707908148962381332554) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 131956428636256) (lf 1318945) (lf 1318945)) (node (lf 118211393151111) (lf 891817740988891178) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091627) (lf 7674584206371291693076) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033271307) (lf 3473751) (lf 5033271307) (lf 5033271307)) (node (lf 58827831861259) (lf 138554572243056) (lf 58827831861259) (lf 58827831861259)) (node (lf 132506252353743) (lf 1044942872669356095) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846315731) (lf 8560235087493820203028) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 102264245534736) (lf 5570207763) (lf 5570207763)) (node (lf 16443187349) (lf 738667311078342668) (lf 16443187349) (lf 16443187349)) (node (lf 138003407855771) (lf 1099005860212703327) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 7231925411090868355114) (lf 8255135803) (lf 8255135803))) (node (node (lf 6789122479188201341064) (lf 113260167282716) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 94905178124558541550600218) (lf 1004418175557320724) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906676933) (lf 6272559594774731063308) (lf 15906676933) (lf 15906676933)) (node (lf 8657969217) (lf 7305793462074738245692) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630683653) (lf 3211577) (lf 4630683653) (lf 4630683653)) (node (lf 12953329817) (lf 9150449851752004452406) (lf 12953329817) (lf 12953329817)) (node (lf 119860593516682) (lf 936853737799548978) (lf 119860593516682) (lf 119860593516682)) (node (lf 16175194343) (lf 8707628896098669903892) (lf 16175194343) (lf 16175194343))) (node (node (lf 1946296333) (lf 3228003) (lf 1946296333) (lf 1946296333)) (node (lf 3154468879) (lf 105014501302310) (lf 3154468879) (lf 3154468879)) (node (lf 133605361377491) (lf 1004417079401119814) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863588) (lf 7231952429390097743908) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86321931657363) (lf 100065759117336) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855654) (lf 1004411577950584844) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778319) (lf 7231790284410349322248) (lf 778319) (lf 778319)) (node (lf 14020102025499227619436) (lf 9002920928561263624234) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 15944730714125) (lf 123156980039726) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311901) (lf 860288694903832612) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257863) (lf 8560027917512914272268) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 9003074060844199149628) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (node (lf 56628003266567) (lf 8043744288718243676218) (lf 56628003266567) (lf 56628003266567)) (node (lf 1695823) (lf 936853738202202168) (lf 1695823) (lf 1695823)) (node (lf 8657969257) (lf 7748461254658811691028) (lf 8657969257) (lf 8657969257))) (node (node (lf 11745239183) (lf 3178869) (lf 11745239183) (lf 11745239183)) (node (lf 167130062766096) (lf 860277697908342792) (lf 167130062766096) (lf 167130062766096)) (node (lf 14430134471) (lf 1044946171204460618) (lf 14430134471) (lf 14430134471)) (node (lf 66528440393833) (lf 9002893903664964468772) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268893331) (lf 105563317338136) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136281) (lf 1099000914021089292) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248821457) (lf 8560054936911655288840) (lf 17248821457) (lf 17248821457)) (node (lf 16980484285) (lf 7748524321546269409330) (lf 16980484285) (lf 16980484285))) (node (node (lf 103914654638229) (lf 113262180548666) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564735) (lf 1044925280483532836) (lf 1564735) (lf 1564735)) (node (lf 136905372803303) (lf 7231970430594467725324) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457297) (lf 9003074065242245660740) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271623) (lf 3490127) (lf 13745036271623) (lf 13745036271623)) (node (lf 12416508041) (lf 123159127523406) (lf 12416508041) (lf 12416508041)) (node (lf 8191291231262545068174) (lf 945860937725395004) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011597586640) (lf 8560172037099036901396) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 79724190736521) (lf 3506557) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089973376620322962) (lf 936823495659749384) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 136354475983000) (lf 1098992671106433104) (lf 136354475983000) (lf 136354475983000)) (node (lf 17249018101) (lf 7231925408891845099558) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330320810210796666888) (lf 95667980976156) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16711688377) (lf 1004406080929234964) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 8560172030501967134728) (lf 1876069) (lf 1876069)) (node (lf 2056383) (lf 7748515317645549535288) (lf 2056383) (lf 2056383))) (node (node (lf 86441664369572614215221262) (lf 1785946) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231119008) (lf 909832139229970470) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181262891) (lf 9002920912068589207564) (lf 7181262891) (lf 7181262891)) (node (lf 3490079) (lf 9003056057440805912656) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 1204359) (lf 1204359)) (node (lf 6509830173) (lf 138554572243056) (lf 6509830173) (lf 6509830173)) (node (lf 126458200121478) (lf 945849386612178986) (lf 126458200121478) (lf 126458200121478)) (node (lf 131957302051044) (lf 9002749779680795328532) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9597722763) (lf 3391835) (lf 9597722763) (lf 9597722763)) (node (lf 1342130966965346314) (lf 8855446074954330406990) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 131956429430990) (lf 1062957271447273535) (lf 131956429430990) (lf 131956429430990)) (node (lf 2007157) (lf 9003056024455457079316) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 123154966773776) (lf 10403094675) (lf 10403094675)) (node (lf 16443023509) (lf 860280996711710732) (lf 16443023509) (lf 16443023509)) (node (lf 16980336797) (lf 1099008066416705644) (lf 16980336797) (lf 16980336797)) (node (lf 16980598971) (lf 8707691958588081111082) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959644179) (lf 138548935098396) (lf 3959644179) (lf 3959644179)) (node (lf 138001394393259) (lf 1062930883168165908) (lf 138001394393259) (lf 138001394393259)) (node (lf 15369543845) (lf 7231790286609372577804) (lf 15369543845) (lf 15369543845)) (node (lf 17249050849) (lf 8560172059089269456956) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 11074084997) (lf 11074084997)) (node (lf 15101075617) (lf 123157516910646) (lf 15101075617) (lf 15101075617)) (node (lf 5436432453) (lf 1044932977064927282) (lf 5436432453) (lf 5436432453)) (node (lf 16040943791) (lf 7305712375291212873748) (lf 16040943791) (lf 16040943791))) (node (node (lf 702640716170477700) (lf 3178857) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 96218744414351) (lf 107764958093380) (lf 96218744414351) (lf 96218744414351)) (node (lf 133055269986450) (lf 1044943978019749958) (lf 133055269986450) (lf 133055269986450)) (node (lf 7986667575) (lf 8707691955289546227748) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537345173) (lf 113259898847256) (lf 10537345173) (lf 10537345173)) (node (lf 135802102669463) (lf 936825694683004940) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827023) (lf 7748299118475156291592) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 7231952437086679138354) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10477894764999764770828) (lf 102266795671606) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1423205656265465884) (lf 1004410480049553444) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16577781959) (lf 8560036924712169029644) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 7674755369545411149892) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 4765048839) (lf 4765048839)) (node (lf 1324114369164140550) (lf 119859653066816) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 100949364644900102929465358) (lf 1044940129259290680) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107241) (lf 7231970434992514236436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222791) (lf 3252619) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 860285394489851912) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 1062972121162809418) (lf 14430036119) (lf 14430036119)) (node (lf 66528306077753) (lf 7674755351953225105444) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 8265006119719660945432) (lf 12282159251) (lf 12282159251)) (node (lf 1405189058262908952) (lf 860278798225293332) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 942181) (lf 7748434226463977652232) (lf 942181) (lf 942181)) (node (lf 1007735) (lf 9002920932959310135346) (lf 1007735) (lf 1007735))) (node (node (lf 103914386137229) (lf 136351925076026) (lf 103914386137229) (lf 103914386137229)) (node (lf 516143) (lf 1098983323445657636) (lf 516143) (lf 516143)) (node (lf 16175145189) (lf 7305793435686459179020) (lf 16175145189) (lf 16175145189)) (node (lf 3277077) (lf 8560226107782356140102) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188963496839159814) (lf 3293521) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15637880997) (lf 119861129461846) (lf 15637880997) (lf 15637880997)) (node (lf 1712209) (lf 891820491177246788) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 7674737328758622568468) (lf 7852679219) (lf 7852679219))) (node (node (lf 114909770817677) (lf 3408255) (lf 114909770817677) (lf 114909770817677)) (node (lf 16443187379) (lf 1044940126038065160) (lf 16443187379) (lf 16443187379)) (node (lf 50033349713947) (lf 1044950569250971730) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712114361) (lf 9002857875967457067046) (lf 16712114361) (lf 16712114361))) (node (node (lf 10268893333) (lf 1277980) (lf 10268893333) (lf 10268893333)) (node (lf 12953526425) (lf 891817739512496148) (lf 12953526425) (lf 12953526425)) (node (lf 7047258149) (lf 7674755336560062316552) (lf 7047258149) (lf 7047258149)) (node (lf 1958111) (lf 7674737348549831868472) (lf 1958111) (lf 1958111))) (node (node (lf 1564833) (lf 2064508) (lf 1564833) (lf 1564833)) (node (lf 15302434948) (lf 1004418176765280294) (lf 15302434948) (lf 15302434948)) (node (lf 15906726091) (lf 8560235083095773691916) (lf 15906726091) (lf 15906726091)) (lf 3227941)))) (node (node (node (node (lf 872488965) (lf 3227955) (lf 872488965) (lf 872488965)) (node (lf 4362346513) (lf 9150404811357684154414) (lf 4362346513) (lf 4362346513)) (node (lf 7181295691) (lf 1098983323848310826) (lf 7181295691) (lf 7181295691)) (node (lf 1957999) (lf 7748380189865518874644) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3408225) (lf 11476787339) (lf 11476787339)) (node (lf 129205167022219) (lf 9298140915524447191126) (lf 129205167022219) (lf 129205167022219)) (node (lf 1080987069898670224) (lf 1098986074036666436) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13724936103172250681444) (lf 8707628904894762926116) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161207443) (lf 105562780467216) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476094877844) (lf 860288693293219852) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 138553499271324) (lf 7231754255613330292744) (lf 138553499271324) (lf 138553499271324)) (node (lf 16846250171) (lf 7453367404769078444074) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 9298122869240100470812) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 1098983322371915796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7986815079) (lf 7748299120674179547148) (lf 7986815079) (lf 7986815079)) (node (lf 17249018049) (lf 8560199080687033729084) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221601413) (lf 3277117) (lf 13221601413) (lf 13221601413)) (node (lf 19596607525) (lf 8043744286519220420662) (lf 19596607525) (lf 19596607525)) (node (lf 5033730061) (lf 1098976173398679602) (lf 5033730061) (lf 5033730061)) (node (lf 8855513644349823500462) (lf 8560090972305744085012) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85771370446980) (lf 3539307) (lf 85771370446980) (lf 85771370446980)) (node (lf 855780147877691534) (lf 127556167467103) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5570600981) (lf 1098987173548294214) (lf 5570600981) (lf 5570600981)) (node (lf 16712130743) (lf 7674692301558441803812) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 131951596797976) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1044940126306500620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585337444088922144) (lf 6125057697579801018376) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16980598973) (lf 7305793456577180106802) (lf 16980598973) (lf 16980598973))) (node (node (lf 10478020867438799912972) (lf 117659958689846) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12685107357) (lf 909817291058266148) (lf 12685107357) (lf 12685107357)) (node (lf 1908841) (lf 8560090967907697573900) (lf 1908841) (lf 1908841)) (node (lf 3211529) (lf 7748569367438147846212) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3195211) (lf 13355786375) (lf 13355786375)) (node (lf 12282290311) (lf 138551351017536) (lf 12282290311) (lf 12282290311)) (node (lf 114912858300559) (lf 1098983324787834936) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057856721) (lf 7748479269057321205780) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 1378164162030886930) (lf 882810539452432392) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 16711950551) (lf 945870283775557712) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259417144) (lf 8560226089090658467876) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429905047) (lf 131951596797976) (lf 14429905047) (lf 14429905047)) (node (lf 12953526455) (lf 765693306889125908) (lf 12953526455) (lf 12953526455)) (node (lf 1594336947366314084) (lf 7674674271766769500168) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 2105595) (lf 9002956961756329164850) (lf 2105595) (lf 2105595))) (node (node (lf 6936696433977169445004) (lf 117660629778496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564847) (lf 860285396503117862) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 8560172032700990390284) (lf 1925227) (lf 1925227)) (node (lf 3424537) (lf 8560226109981379395658) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9731907717) (lf 3277139) (lf 9731907717) (lf 9731907717)) (node (lf 127555698213028) (lf 138552827412566) (lf 127555698213028) (lf 127555698213028)) (node (lf 62128917192783) (lf 909834883244310596) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255332403) (lf 9002902902068126203924) (lf 8255332403) (lf 8255332403))) (node (node (lf 936828446616682632) (lf 83572547584016) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12013838485) (lf 1098953083654234120) (lf 12013838485) (lf 12013838485)) (node (lf 12765696389844702937114) (lf 1062972121699680338) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445854497302812360888) (lf 8707745999584586399782) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88520954912905) (lf 131951865233436) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064487979) (lf 909832138022010900) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564549) (lf 8560226073697495678984) (lf 7852564549) (lf 7852564549)) (node (lf 8658067577) (lf 7748569360841078079544) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564827) (lf 136353267253326) (lf 1564827) (lf 1564827)) (node (lf 56630687948871) (lf 1098983323579875366) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250187) (lf 9003074034455920082956) (lf 16846250187) (lf 16846250187)) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p34818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x157a0f7c7ef03dd1fae3f881ee8f8f1fb40f747b98fd607ba04ac7c7012900363dc800c8f6f1edc00647b38f6600323d8c7b100191eb63d6800c8f531ea4006438d87a60e321c7c3d3071d13f629584fc899714b426544cd8a5a133222ac52f08a911662978458a25b14a429f453b8a5214ea29ec5290a793bee1118efaa20b0f6c88250df87b2437a1f7c23707dd43861ed90e0a1af0db486b454184421502860c5ef2181428e34990a2a25715f482f506380be418a824c3df209140f61ed903ca05f165c817512980860fd2160c3df058111d629b847488df14dc237446d8a6e11b2239c53708e50d061ee8340868b0f741a2434787ba0d1a1d2c3db07490e7e1ed839e873b0f6c1ce44dd8a6a137219fc3dd067d0d0e1ee834287770f6c1dd43e987b20fa21f5c3d907d50f9e1ec83e68a2314cc28843c984520f220bfc3dd02fd449e01f9020a24b010c81151238c6619b2890c171223f22843efc8df0fbd224645388909053237c414511d8c66199a780c22d0205387670e8f00a23708a41f651198b7216c437f43fb8b1e0fea88bc60f0c2215b288ac0690b761062388c7170e220bba889c0d701a6006a77dc5290f2214fa70fc791025643ec84d910e9c3b387470f84c31df5387626084bd1c3944461ef80cf2091443e10a83a9032606e2886c4c309823f1a885c1a9019608323f4c84f0fd144260cc870f094a13f2883c22d031d441638b839e8a8714a42a1510380720fe2880c5350a62139a87fc62f0c5a15b287ec8a111bb237c46e50fb8a52085c29f50f9887a11246f74fa98d2643e2785d0f513013c067118f0b097e3c02732ce651f5212fc7cd50f9824a12da87bc6030ad943d64f383a913ad0e861ed83a0a1e707c40fd818e9027210c40950f183f2081c0c750ef808a0fea876c11b097143ae29a853109d543a6177801b0532069c1d150e78a6614d425945b58b7216d43bd50e5844a063a871c11b096d438638b83a0a10f1e5484350df8f320faa86ec5a1009e172c03a90db91761f0e44d87c2a1b316bc20a50d787b208bc1e383ea87470f6c1d150d587b61c5c1d150d38c06029c15350d18a321282162c3df0589433e1ec822907cd43362ba85caa197023414850c98582431e31d86370ad94316046829687df1e941f750c381ce03ac68e50c181260a5a3ecc89b0fb142fe2c285b1213111c6298849101a211c285ec3d90f4a08dc1f550bb8f4a08dc1f650b9819e04021e4c3c9216f1e641f650b58f0a0f922a0c5290f1a122c2a050b384660fb2858c57d0bce023482f829510121fca857d0990f261dea856c5370a6a1062855c235018142a604982949037239440d41058c16284a07fc10503ea03fa853d0a70b0215f47e750a79d9a15e476750a58ada1a8430950a3824a12ea198c3d50661428604e842ea13f14d430e801b0336083284ec5290a8206dc84dc89f0fcb23b43f250998e264256388856c8183033c08140bd817a00440604fe1813a10c27dbc3d90f3e0d8c1f74de99bd23f0c84a8fb69bd337a421f843d1be537a67f084491bd135de2ff842d0e3215b26b5cd6b1b0210f46bb509787b20fba84ac441087a376a81cc53701b640e2849c09d086542462c2908f8bee185a846c84b114b229c452508b807640ec00d508987b61c7c843c62d0ef5421629983db0e421dea841c04307ed420611b83eea0ff15dc121507d8b52015c204507b8346006a83cc24120ef01cc83ac7f50f7f239c3df50738c6619aa838c0f5017141be0b18074a0db1fcc121506b8e2e1dea834c1dd017d419e3a78618a0cb1d3c1e650638ac21052830c55f11822394455505f8052091282ec1db0a45231646b88c4a0b703cc05b417f8d92057c1a1417582fe05d410650598cba195c3bd50578b02091282ac7f90faf231c3eb5053828e1acc0b986df20a31f8445388e0a09f18c4335504d83ea07cc16287710689412e2fc856ca09318cc162504787aa051435a83330dbe209c47a88d8a08b1774821c6e90cdf1be43bd46698cd21d8c33750418c06029c218503f86260be4721503d8e3e0e7a81dc117022a0832817c5890b1e3ba23ffd02f0ffd40e631e8470a06f0f7c31e82c485870f7c16150358a6e18f423a50338cee0b72403c53708e11eee3dd880690bb201442cc89b10b12146472885c8f571eac4285029800a40a2818c851205f239445b480991ca2022816c85310bd40ae0aa820c90671eec419487f8bce179478f47b58f6a21fa45cc5a1080d1ebe3d788b8a0530dfc33b82de90431ed441048538f5e214a813c59707ed200640088e7103940964738800a047164c1fc50218b120fda15fc3df057d407e40088e7101540663c386da9b5740646d585891b5d407647287fe903f207c406c8d71019406e2d185caa033162c2cb8ddea02f228c3e7c8cd0f9d18760ac815d0035186630e85630c3140560ad81570035053e0a8814f00350fb61ec83eca02719ac2c2866c87770eec11483eca02320d447a88e8a01f01ec03f801aa01b19443268f88a01706740d08432a01340247be84491ed54026220843f1ee5401e2248f90a00b1d9c3af819f0741400e32686511f5540067fe8fff9512121c4944ffd890a11ec5374ffb80c201941064ff9807e0fea68dcd1b1ff2007c0118d8c9ff3346c69480291a31346e0108027005a346a7fbc22307c9) (ReplayFast.packedGroup 6 0x1fda91fc09b054148f68cf8ad2a47713242678beb247316840278408a46f16848665235899e438a919c4cf246316bc20b522f8b26440a916c4c324570fcc5f2522986fe2f72913c589220548961e98709115d488e4138844a44315a420a84b109b9487e3d1915a8d231e6c2ed86668d1b1a44346521d8e121cca90dc5450931486617581270d0e0c7a90bc02d047948562c98ff8a42717e430952118ec21dc433351c78442031c8e38542a41f08bc1f3520d80461604905c075241341d412152078196033400d438d83261c241c652058d6e05341995203846647ea8efc3ad13a90e3e11980cf071e477a900c1470d66132a8ffc7fd0fdd47f616b8697064147ee1b7879f212d47e62a191f523ef20b445451f3a02a006c1718342a1370ee48b3508b8136422a41ac09b017d04160828a0e871f08cc1b5909707ce0f648fb87a3078a033c3b182c504ba0ee41c787650ebe026c1538563017e00f4822828687df00f4143438fa3ee026c119836b07ce0ee406790970ec60b1412d83c5074e1d943af877d07b20fbc14480ab23ba00cc80791e723e627c44bb821721362a1c896889d106a0e3a84dc217032a426c89651f784660f641b5909707de1e7c8fb51e1869e47828fbc0cf22a613c28fac34f028a1ad419951f3a1a6144405191f1834a006a1c7c9ef12ee27343838195071d47be0af84dca3db08740b951eb8d661b6a8f4c145028e26fa8f0c14523c1479e091811f041947964a1860b127d478e23a8496a3c31e248b5c21d22d5477e161876306d6425a8eec3c7216d476e0078015017d476606f80bca3af0f6c0cf820ca3ab067c1d1519d854a18d48ce51bd829a46f28e9c09b23a317e41525185854a027c04d810087870f0c8c2492388f2121c49151cf806602da8e6c04d04ad46fe31e91bea397180415351c982e61f8441551c788ae21b445151c5843a44b48528730a3870cc4416875ca28f1e0c8a351c1a2260b128dfc0db058946f635b8330a37740e4869910890e31fac43851b9834a08328dbc35f212e46be3b08763235d415e02685a320ad46d63f48730a3670f4c41a87b9071a04fc16b8342a3631ebc45551ad84b20b0415f8771235946be12c82c5235b080c1a2510981b644228d5c06d049646a62df8284a34f029c15251a5807e0fea8c0c3db2301468e852912ca34307f4081519f80720fd28cec603100d466e03384d70b6e105a8ccc209100d465e0d583a0a32b1f9c4254889911222742a150b38f4642ca8c9c19b033a403a8c8c0b3231f02d484f518d90421eca8bbc19322ed462e0368172a313066c0ce801aa30f092c1425177875a45da85bc233216d46160cf90d4a3071b043bd51818e360e84346c68d0ef545fe11487a307d945f63d787f4a2f71c7c1d15155842645e41d69154a2f31e0c2a151778e120e3a8bac5f9054545ce11187910a8540ae29a902aa2e31e8c3364847918e211a8b7c135025e006a8b6c7a522b545ae2a1911f02e542a63c690a90a8145a601f83f4a2cf0afc1628637054d4596041822d22a6458e101818ea2c31c3c20e84fea2bf0f948988172a2bb1c84288515b845e45661bb9096a2af04ac0b851558326085c44f87e5015e06ea8a9c083045a03ea8a8c1530685453e01d80b885db1c6c176514d819a040a176c1a305da0e928a5c4311bd11e063058781032a1c1c20e8733227e13fa3f4c7e911e145260a98344a28f42a42a141bf8b1e0fca0b7c1bf0fba05ba8a2c5bb082d450e0fe80fca2831c1c27f513f908623ba89ec12b037144ee06782c2a137426c0dd510b819e442a89cd08d0a8544de0199135813a02fa899c1bb2136150a3eec7e50fb944c63f0884aa25f05ec10644fd832a1c1c25284fca21718cc16151098c7a0b0a864c58907e542d646388b4a1531ccc852c8c7113d42761ec83eea10f204c3f750818452425a83cc05900b6083282bc7b70fd941361179096a08f07bc459503f8c6219927fbc783225923f669484c11a9123ee06982be91f318cc1604839907222a247bc57f20d923d62c690a491e70f7c86448ed842e4272475c02320f114fe3c4853e91cf0d3c82348e58a66442a46fc52b22111c4e389908691af0f4485a48d38bde42a2466c1f72099229e3d09080913700b482b4899862240fa199c3d506650cbe1ea832e909f0f447fb43e587a20f9227dc52b09f513fe29584fe88af14bc22b47eb909e1faa04ac84f01292136427884c9073213c41c482d909e20b20f7c8a703dd1f9e45387e690cf229c433486f914e21ba421c8a711311f4645387d08fc3229c3f0400d90860032420c84310811ff642187fc8f8b210c3e24825908620923dbc89b0f6d21de44d88768f9b226c3e6488191362202465c8cd119521b6466886c911b237c44648c791da23aa44bc8ed112d221e476888690cb23b443248af91ea22ba3dcc8f50f71225647a8894911323d4444486991ea21a241ac8f51069209e47a8826917f231c469483f918e20fa418c8c7106121d646b887490c3235c430483d91ae20f240cc8d710311f2e46b87ca90e7239c439482f91ce20ba40bc8e7102d1fc647287f08f5323943d4487b91ca21ea3aec8fd0eb922d647b875c916723ec3ae48b191f21d72457c8f30eb917c645f85f08abf22c42af48ad915e157a455c8ad0abd1fc6455855e8fdf22d42af47ed9166)) (q (ReplayFast.packedGroup 6 0x1eac557811b0a8a2ff45f7850121da12d42b584c9099e10b45f5844f245b16842014bfd943a2d5c454843d087e2ff4589803b03b204f429281850e9e1d2418d4ad3943a2d5c4548ba50aee1de4104856521c643b42808bef22522f9401882450fe61eac91a923b08ea2b4c90d80f5149310fc5894a1d943a2ffc26184c117ca2fd452487f30f56491c5fc922d0aca0fd48cf801315a648ec25b523d8a02424a916ca1d245a2ffa915c0e500e5287650e926111522e9401681bd14921fcc3fd881b0fb204b491e922b06120bdc37b8be317be0ea416f867124ee1aba91ed261143a22a45d2802d14921fec3ec812d035a1ab42c9858d17ca2ff4221923ca4d7133c922c05f082d48ae52487f50f5e04a44548ba507e62f942c184bf17ea1a1c55783190e9a49c43578bf90d9a48dc5f584cf096e005c20b859b0b9547fe2c983f2943b22a45d2927b02c61bdc90b87f7118a28745fc926b0e4a1d245fe857d248a1834326832917e128760b1927b0dee22a45d2830917c6485c3f987ab143a2b4c941881b05ee2f7c930928517ea1a0416f922b097e0dfc5fe8be523fe2f72915c7ab250248aa942c68724761abc275851309654a0e2c385930b1a2fe45f28bfd250312fc2218bf517e248ec526c54509d528764548ba506122f8c90b87f7118a1bdc0de83db0ef21d9c13d922f17f22f942bb84bf17ea1a1c50e86af0b1a2ff433392450c9218341d58a4c943b22a45d285770e4a1d2450e527f8c92183293dc12911522f840b58ad3245e2f9425f8bf524f62abc18c527b837a0d4493088a9174a29243a687f30fea49ac40d87af17f249ec2bb855b0b9549f62a284e8a4f706f418482fd17c22f7c1a582dca4f319c416f522983ba0f32524c8a9242e2e920dec1bd149245a45f24a4994922ffc2619228949329245f181bd24e707741ed83d924b71d341e641bd837a49cc0df8be4837b0f645248be3037a49e49148bfd24e62f94589925b17fe13045fa844708822fc45f785450a02146a91ec5250a8a2fc20ded27317ca2c4c91488a9174a06f45fc8577005a09143fd87c3025602bc03c923ca4b729245f183090b26440c92d5273962629245f1922908922ff421f8bef0e9e17dc30d858d09862ffa524c3d9245204a40fb81ff074e29240ef8b13036a25d28ffc3db07be17e41fd8011055129268ff8a4917bd47fe8ff8bff037a22a4925c2f704fd47fe1d388a9245204a434b91ff064148a60de8b5724e60c1c18782f517c62f7c914924aa4eb20ac3f08170943b2ff432492450c1925161ee83df07b228741a78944a4e706f4454827ea4b706f44548282837b22a45d281bd0b062f942b783f2837b22a45d281bd005a0f6412287f9107e496c5ff858724ea49cc93b83b717c649e61e58974a4ef06b43a68be3036a2c4c3a48ff917fa2f9421e84bf08862fbc5fa8bf10a02151428e52758e4a49ce0de925b24d62ffa938c587097e2fd4937c6f324db1a1c357526b8b0e1bcc357868717ea12fc9155261821e04345fa8aaf17bd496e0de9247898643245f251ff955e13045fa4aaf87b60f743f1c1250d260bba314c5f70c250ca62a284f0837b2d5c92d8bfd248e2d5c01d8b5724b62ff4922926105f62f7c18a8bff0cee22a45d28581060e2f841d38aaf07b60f3c1ee83df07b202ac0eb925d079a2f7439289a5139626e44ba838b07120ca40de87e30c521a7c46a87fd204209140188be48c53160436a88af047e18a48ff525ba4b6498417d8bdf062a2ffc33b88a9174a160412287f9117e49ac34f872524c20f6c1ec81db079949ae930831517fe0f6434e874f13d14986930926917bd496e4548ba5003a00c492d8be4a4d30f6c1ee811905de1a4c5fa830317fe12f45f2926780864082922c5e7248a2f72932c8c50c1949865f18a4924c22ff4923d247162549869148be2a4b716141fb40058006001414b881f05bd48a61ed83d913964934914524788922f942c49246a4ab124c0814a4987b60f644e5925d245122a61ed83d924aa49745ee8a4904f222a49308b5705fe0c445ef8be324af0dfc4e548a9949222a45f083e324ae2f8a524d25524ba2f744548be107b61d9c1ee877507b22fe492d8b57062e0bfc1888bff0dfe2f7c5f186d71e160dfc513813714920d2c4a0525b91522f84932925b06260f8c5f1526587b2276a931c3d91265498609488a917c208140fb83d915a6063c92fc16b126549761ed83df247d495692a831116ae0c4c92dcbff09862f9492cc045204d495e1888b5706262ffc2c584c321de2f9292acb1311522f841ed81f703fe0f741ec8be324aa0c5c5ab81df036a25c44b98975069a0eac78586a9130549565898be311522f840fb81ff07b249545ab81df036a0f8c4ba525597fe22a45f087670eea49545fc86ff0dae494a92acb1311522f8410481f707b209e456980fb07c6038c488525387b60f647859251026e2502928c3dd07b2493e4f3834b138d22a61798bdf060a2f8c18683db041207dc1ee83df07b20dc41b9827504ee492c9268bdd06fe26dc4d1893113ae272c16382c9043647d448789d5105a1e2c0818495115211dc2a189d2a49b0f6c1ef9174a4972fe45ff8be30ede1de43b3866717fa1d4432492498e5a285a923c44921062f92922c3db07be177c2f282a9014e2fba921c37f2483179c86247cb8f96) (ReplayFast.packedGroup 6 0xf8c0c1894f069e28aa955c5f71fc14a665e6928716a222dc94c8bd725271634949529997be2ee42d087ab097a2f145578bab0cee4a643f852a983064a8e0ec813ca5332f7c5dc83dd07be4a64133856921c643b426485010806107c5de52998bbe011c00a8407089e107c2188bbca5270f741ef830f0e921abc2b4928d84ce01741435287897e130c5e28bd70d0e1c362c686278e921aba04ac3730d9a2f7c5dc8bcd0c0e1d9c1ee877507be2ebc37f858d0d521a8c04a8acf0be30174133828f8ace186a04ac5a1004a013c86e923702d622dc45d8b510f56206c3e18303062a101c204807317562ec406384c921c62f1434081130fe20b7c3d48627051e108c3868381015a02542f8527b8a0212ca5abc03116ae090a674c04f00e9339658086d715b5334e36685c6995700b40b5920a951b038c03948f799d22f7c47b8c7719222ecc64c85a1151a2b7c0119280951b2f7c63b85a104de311432486d7047e45f42e348f799d22f7c93d8ce511ee2ee465c8cab17be4a6465c48f799ca23dc5e88031151a2bec1378c5b04861b5c5abc7f50f5e48da546c5a10cee013c94387ab0fe2101c25e844f083e33ec669850116ad23de672867711ee2a3456785a1087a2ef49428ba90bce1fb49469292951b1a5c3bc87670eea09bc3338baf0dfe192436b8a8c99cb0b5c672527b99d249ec61a8aaf097a33d293dcbdf24f630ac55784bd196149ee9558aaf24f612f467d527b955e23dc25e8bc491ef00c42d0824311ee1fd43d792370b921a64304c6090fe133a65ef83db07ba33a495192ab24f6005c02e82ef0d12327c65f8b0117ae344c945c025251549ee95583dd07be099c2cd92a91766326493d823ea55f013c0b58074a5530f6c1ee83df04ce15a41778119155e2f7c95792a9196212fc5bb52af99f612fc5cc52a987b60f741ef82670ad20bbc08c8aaf25522f14956c4bf16a14aae5ef8c2518562eac61c92a980624a2a953c3e313c94a8e6488d0d186a2abc1818cf5097e2e42674c2d719d23244672cce525462bda952c09b05514a8e5ef8cb7009e2f340188d0707ba0f7c12087f30ff61eac3e1807301be038c21e8b3f199a02749508267001e02ea950c5670b363f84227840699cb341c1ee83df040a07fc02e82670ace110c224843d19ca2cfc6668033013a03d4849801b017214040ec8126a53b03d4947c545094133a61ee83df19d24a3c94a92a1193e2b7c64c805d04ce19242b085670ad208fc3fb87f5118a1ebc2e386cd19321abc392929d0c1a179c60452a197be0f6c1ee83df00624a6457d8d131972017413385610ace15a483f87f50f5e48dc36686af253a306c3a68c73253f0dfc4e6529d87b60f7c151529b8a0210ca94cc031252a4a0294bc44f11714a565ef83dd07be166c2d0826700ba2b92947cce917be0f741ef8bb3159e2ee45e8805d0b42099c32485690b9222dc9479291887a2ef2947d2851752179c94787f099d32f7c6748c77177232e4655ccab087a3292655c03117be09043fd87f70fea1f0c46287af088632ac3248bdf250a303c2f3820507ba1dd41ef85c90b9a18342cd86cd0e4a099c023807502c61514275851b0a021372674cce917662f4421e8bbd25224a4e2218bc0a52316849428ba90bce4a343f68671251f1a045e283dd07be11245868501013a12e421980170ace099a946d2851752179c01285a1009e21643e188b9081201d422784c902c62d5c2808545178a13ac34086cd0fe222dc91b4ce9804633a4945d07f2513168493d4ce98046168402792870f5622e420484c920fe1fec3fa87c30f5e01d403985cb02c611f43668a4d19d14a1e01187f320fd4a161ed83df2507180c05382a8a503090493dc7f50f5e49de32485c8a4e31ff483f5269896e3402930c02320fd491e0de83f307be0f742b08267001e0fd25ffc7f3047d2ff68be85c897f3004c1fc4bf58ace10c25f8c3190e9a1aba5f7c44f0bbe107c7f08ae897d72f341348c5697cb14bc06481ee97c7214c3d6488191021fea5f0c92314de11f44934bdf87ba0f7c5d2c5bb00d2099a5abc3dd07be10b42178b138ace00541334ad38bee424a50ec0851153005405c41bd91522f940de8bf1143a2d5c222843716262fbc524c03b03b244d2454ca1d22522d5a0dec1bd17f228745ab8a490a8a49a44548a1d16ae06f45fc926717ca29242a28ba524d22b4a5d2c2050eea2fd426e84bd09ce1bcc5ff4ad3943a2d5c08d90ed17fa14045f748a9943a2d5c9338be511522e940188583048a1fe445f876f0eea19c45698bff0d2a046c5fe8bef0a02146c28e8725026e1a7c36684f095a708143ba86870de613742734a49943a2d5c52481bd17f222a45d2926717ca00c42c182450ff222fc2a29235099e19c434384e709d22ffc36681370d3e1c942924a49837a2fe43b781ff15a6436422d8bef0a222922569ca1d16ae1dbc10481f703fe003c00a805f15a6144422d921b01f62f760ec80be95a729245f7845b085d292650e8b570a8a44a428e8be503b229220deca1d16ae06f44548ba50ede07fc2bb8ad317ea15148948be5006209143f987f510361ebc25e8bff061e0c541818be117c62f7c089868105be0b741bf834d17ba48dc5f5923b0a22146c28e86a9026e13c291dc45b20812b4e4548ba50aee28745ab8ad321062f9401882450fe6))) (q (q (ReplayFast.packedGroup 6 0x4942572c3db0ece1dd41ec8ce902d62ee437f8301062e2d845ae831315ca2db25dcc3dd07b24ae49284b57960e4abc5954af798922c7c0278a8c88432ae41358ad507b60f6456d842106022b5c1898add15cb0f8c92b442184d62b6c3b387750dfe2c04672826b09862b24188925315b90a363e288bd04d60a34012802f252a2b24185831719ca4332146c7c5117a2ae41358bdf049209a41468ae5189210842d085c90c822cfa572c2690f8a22f4135820503ee2b942d092370b920c4c18b818f0c82192457b8c73167f1d2430c4af787ba0f641f189b9069e498a572c26904d62f7c3a5cae5040a07dc1ec8313062e31a43a58b76851b1f141ed87670eea0f6437f828d15ee2cfc65f86d709862ddc18881d91e1631a259fc7c515ee22f43de87ab0b4248dc2e486d719ca190460f804f0c92102459f84c916ae185c2f780930ad61fc43d484a7020e49a257bc8bd18be312421085a1246e172434c86410fde177c30b428d917a0f6c10481f707be03ec57b8c5f15b631246028b1f0b4248dc0718699121e242c14687ee95ef08240fb80fb15ee112421f8b3f16ae32fc57286d701c6246a5abc5a1246e172436b8641211e336259fcd13256232e257bcb2b25622d2a210cc5b1892168493b441f949a32441358af7004a107c135826904762fac59f8bdf196e2bdc027807301be108405e441f84d609a411d8beb16ae2cfc5ef8cb715ee013c01283dd07be1ef420f8267002a02fc210caf7040a07dc0ec81dd1722063c638816b07c6498a20fc7ab0ad2166c95084070812333420f842109921fc43d484a7020e12dc67a4b3f95ee081410481f707ba0f6459f80fb01c6244448683e3069631c447f8311031d2d5e57b8205041207dc020803d1722063c59f80fb162705ac07188fe95730f6c1ee83df05462c4c1504a4d949a32442bf857b1a1a341c1868ab9249a306255cca4d192215fc6868bdf196e09ac57b80250aae315c57b830106260c5c61a8c7117220dfc0b5810d05be208c3e18ce8949b15d42b988f784d62b7c64f820503ee0f641348c4506260c5c6318b710e97063c2f8c3e324bd025692380950297052c2bb85751765052e64885831799025692381bd17be23dc04a814b192232dc01885f104de2bdc02782430ff61f0c03a807307b20dcc4ed83dd07be0b1c4d989a10f16239a2f8c28707ba0f7c02e82670ac2159c2b48c5707b2186c2f8874b18e225161f189da8be31d3c946414b837a491c04a88f70ece1dd40a586cd06e61bfc2c686a90be200c41218b570fea1ebc4a2806d050d25165ef83dd07be4a5457285c700ba1904133888f8ace184a436c3730dfd18863d790cc829706f4923809511ee052c5dc803104861fcc3fd87f50f56206c3e187af128a130c25e8a4d17de43342e486cf0da61a643f886211572013c6748407081201cc23d841f018e480422b886d111d2ae61a481bd17be0f3c55c924d16ee303c17a83070bda30ac634875d06fe20b416f82db02220cca5f7cbdf07ba0f7c2cd85a104ce2ddc1b8800f008e005c09e807301c607645954a4d80621a5c5ef83dd07be29342cd85a104ce2ddc658800f008e005c9068aaf02c60c6c0ed813c949b43342e486d71892013c67484070812058c23d84c9149a313a4a2c8f7012a00c412187f50f5e0f741ef929517de017413385610ace25142e44befa52a00c412187f50f5e1fcc3d5869717be08240fb8ae516ae172434c8ce5098619043f88ac9256613242018651089e2fbc57680fb2527151424e4bb9847e06f45ef924718ee16843fa87af0b921fd43d781bd17be491c63b85a11772172a946c323257a0c6a5dcc7fb0f8606f45ef8c7707be0f6436b8c4504de2b7c011804f00e60b2c16689a4928b190430b45f1837a2f7c9238c770b4217c43fa87af0b92190430c45f187ba0f7c12180230be22b7a0a5c1bd248e02540a588bd0c4f1ff411f414b837a491c5ef814b18ee16842e481bd248e23dc64f86410e9207ae2c686af0ad6184a0a5c1bd248e23dc5ef814b197e07ac9498b7683d7163425f8cb10d0e189a0a5c1bd248e025401888f704861fec3f987ab07ba0f7c2d08b570b9219044a284bf17720d24137814b008e013c1338b010ac24b0a0a5c787080e1024311847b0d6647ac470889110de132c0f5814b08ae10843db4bb98c8206f492388f707ba0f7c960928c928b19040de924711ee02545ab85a10062090c3fd87c30fe61eac1ee83df128a2ee45648b9f00ba163413392c38ace1d243094bb98c820f741ef8bb900ba099c960c561257f159c30b52bd87b60f7495dc11905dd4ad607a9299806a060c0424bb9a5262c024a2c787009e33a4039840902c608641658a2106a22512510c14723d6253e8288170812b23dc5ef83dd07b22ecc5e68bb9012a4a6495a885b0f8a21049438b5114422f5c1878315175e2ec44a78acf004a48dc67492b9869e4ade1a88a2a94432d445ef8bb90b420f7c1ec92370b921b5c3698baf04de0bd41838acf17562ec4012804f00e6194407182cd05961a745e083b3076e15141c088ed14414ad647b8bb3012a2f3494c8bdf1772168495a8bd70b1a1d24357856b0c2619042e452b591ee2ecc04a8bcd25322f7c5dc85a125622ebc1378acf009e1024264837109d94ace0c284eca5631b5c91b494f97be2ee41ee83d9246e) (ReplayFast.packedGroup 6 0x3d43798cdf0d5e0bf43a48c6f19f60f8c6445029803202fa683c56b0aca1d3c30d4ce5955e12fc59c4cb98a8a040265bcc7717de2abc65b8cb909860bdc55784bf1a0132e625f8c5297731d245dc4cb796ce2abc5c58cb185ee329625e8b9e8e9716143a54c7798ee2c92644c64d05a9320e026816b00e131de04a83df24ba302462bc2ad134d2fbe95e856b05ea0bec5f78b2518ae3112638c2ad07c60b3a62bcc2b1812318c611c09507be0f645f8c2ad07c626925f7c303155e2fc46118bee98930ab41684c2b87b60f7c9524c23823230aa5f7c2f5012a092c11d827c85072abc04a85a317de00c41418303023241fc3f987fb0fea40743e187af17e230ac611804d00e62fac12a4c2b80764aa2611caf1097a2c025f8cb39097a2d2a141cbef006208ec5578bf117162c1c25e8b9f05ee41fc3fa87af05062b2404a85a30b92190494e865117090a0e04a85bf049601b41414bf197de130c04a85bf0476092c5f8924b16952fc6018809520fe2abc25f8d0105ee314c5f88af1009a32aa5f8c7f50f5e02542d185c90c824a743288cde97df08fc59287f30fee1fd4404901d10321ebc5f88adf1846326432480950b4616fc11d824b0b8e2fbc9258c9e984700cc04a85a3180a302461185c7012a168c156825505a60b44129804701be0d3404283711889308e6028c09012a168c3208651055a320c12a88d301ea015c63e8c7708b6126a5f8c7f3203a2c9404a85a3009a09545f88c99180a30661568c08980b0f6c1ef85f925492fc604a85a300da1fd43d78a5d0b7e08ec04a824b17de327c17b828297df2abc64486d7188a0bd42608b7097d70b2c2e44bdd8b42013c2e480730906101a5dec01905dd2d5e2d08afb8c8e1722574c5a115ad2b7603990db0b912b5e32885c895872c5c9428b3094bb19242e34a4d8b4217223f6c05d25310ec634384b6851b161c1fc41bd8cd6177204ac1bd248e02541368273051a1fb45618b570762247e0188025159d0ec6139826d07622f5c18a8bb1123e0f741ef85b104ce00540078bdc923f0f8c567820903ee0f6407d8a4d123d0ec62c183b1048528ae0eb80be87631fe441f87fb0f860f741ef85b104ce011c1d8807507ba0f7c2d88267002a09cc580830315ae0c5456e83e315ba0f6c1ec8a2b24ae2b52515c3db07be4a141548ae90bf210f457d43b184e6058c5158b01062a0f741ef827306062b5c2d88267002e003c56e83e315ba04f40d683b106fe2ae456a4a2b82c60f741ef85b104ce005c023800f145601cc07192a3169528ae1ee83df0b62099c023807314560f741ef834b058e0d443798a1e94570f741ec86f314560d3c52e4bb98de61aba5abcac30fda0a341ee83df0b62099c00b8015001e09cc1368bdf07b631dc5d98adf193e008c2c38303184a08f43fd87f90f8620fc67481630de604f40d6831518c60f8c1d883b706fe1c9460486af15db15ac1544ac38fda0a341ee83df0b62099c023827304da2b0c5d98adf16e2008c0b580750f7f1efc3fa823c95cb1bcc2ee4ac387ba0f7c13982710b62099c00b8015008e003c1368bdf1586160c0188ae51592090c3fd87c300e6037c07180bb16ad2b9625f8af715da05ac5724af787b60f7455782ef0d123402576c0310b06090c3fd87c3097e01d4572caf115b70c6418f85870e9a49ba561c27104da2d445eb8587097e2f143798aaf0d0e2fc23f6c28d07ba0f7c2d88267002a011c007827104e609b43f68ac315b6130c5a84adb8d2e2b9456d816b097a2e2c557831e95cb15fc01882430ff61f0c03a8adb89862b22561cbb315be2dc42c0802302d6090c3fd87c300e2037c07180bb16491fb61ee83df0b62099c00a8047001e09cc13687ed17662b7c2c0802304861fec3e1807301be038c59281d901712a36046808f18124a1463e4a4d81c62c3247bc5850cbe185a3f6c3dd07be16c41338017002a011c007827104e609b42bf8697097a2f743f681db149a00c412187fb0f862a3447b8af0951b0c6c5578a8d167129365e288f7955e0c6a3f6c697027a058c47b8bc5161a2abc18d8449088a10fc5e88bc10fda2ef247bc697241a2bc45618aaf0892111421f831b15f62bb457487ed8b0a197c3a78628851b0f741ef85b104ce0054023800f04e209cc1368bdf175e311456d8583006209043fd87c300e62bdc06f80b9051a317c26181d916cd0a36138827315b609b45d7803117be160c12087fb0f862bdc0ec828c8e97197c2ee428d87ba0f7c138827315b609b45d780310b0616c41338047040a07dc0c7828d0ff6090a146c7c300e603ac62786f30651025692381bd051a0252210c8590fd9107e2f7908721810a3620f8a4d04d62f7c55c8269051a31dc56f8421116e22ec40d87c318123114572802116e20c5c64f82ff062230948148c6288432f7c63b85a104d2311452685cb0dae23da146c26915722f7c1ed83dd07be0a342108025048e1d2c6248c0515ee1684027807301be02ec05e8087002a006404e8267189615842b385690bde0bbc611843d18b6186c30b83cb0c82310c2e4837f116e202414b474b97be09ac14682690842091c0128ab907b60f741ef8ae5181e2ee403a8079008e037c0718267165615a42cd80bb0e96006404e8cbf05de329436b8c2b0bde433433b91b097731d9c3ba816b16ee0c5c37f8cbf0dae)) (q (ReplayFast.packedGroup 6 0x160c01880950ef208240ee82430fe6206c33d8d0d1a020c7c13d8b01009a1ea40498cd90a0248f4850851d0ad6151425984cf08e519ee04a824b0e9a0c2413f84c3097e043404a858715b6421c62986af064e19c416e45a7a4e62e7c25e8b8b0b0600c404a82430cf61fcc2ac859b0b5221445bb84cf0822105c2278017096a13cc2808b7f012610921e7c0950b46169c0ee83cf16ce19ec1848b9e8cf7160c0188677097a090c5c587f30fe2177c2f7923d16fd0f3e04a85a30b0600c419382430fe6407440d825700120b7433b83ce8b4f130c0ee83cf8b0600c412187f7118a0f6c1ec83cd0e9a0f641ed83cd0e4a1d3c68985e724fd0d4e92e83db07b22d742618c1f056b077492d42918b06093e0188244836700140d98c6316422db42618c75097e31bc343824f18e600c42c182430fe61eac14842b3855a234a148c095087a31ac221850118da4284259845b099241f4634424f96da00c42c182430fe630146038809012a0ab44698c6b0bee12fc91e8c6e836700140a581b3164a2c6c58380310b06043412287f310360c64190824f05be19c41488b450dee1c32148c809056610f4561424f86fe2b0c25f8b390d0e1bdc386843d168906ce002814b049e2dc40168c25012a0c6419081b3052232642be82430fe61fd440487af0566302461585630ad61abc36686f51922168c52e42b3812a0dfc2f38352852330142c68c0906fe043490b87f306e6206c93c86ae83672dc439286ad0d5206cc3a48c98836700b455b857d04861fcc3fc87f71012206c41f88c50366302461585df0ace183432486410bba32420d9c10d012a0f3c1bf85e705260a5c16f83b3076a0b6430682b50566024433d867f0f1e06cc1959046849f0c64190824f16c212fc61986870dee0a4435787491872110c617854505b50a462b1858d247a30b421e8c38849f00c42c182430fe6206c404824f19060dfc1c48293052215741c5c00b05bd0e26156809486ab17dc30d424f8062160c12187f31036202404a810d049e0dfc16f855d06a70ab4149424f8062160c12187f7118a1fcc3d5925d049d0b6e1b884f0849f12fc2c18095182a1a1c37b824f0d5e1c943a48c1b05b6183421e84430c823044609929d0a022b5485084b3009a113c22d84c9080a303a16dc5df0bca48f4608424f8ac6163491e8c1b087a3042088c84d11c500160a58bb3161a0014088824f16a22ebc1878bd7007612f45e2811b030a4a8a127cbb1175e2eac094810d005e0c8412781ad05b6058c1ba812d0faa0d4c41e872524ba2ea41bf83b485b71bdc16d872506a725241aa8bd10af6043404a837f0bce0d4c35785630b0e2f342d183570d022f1491e929086af0b7c41287ee86ab163435783538d0e12fc5e242db821a0b6c5e88c050b1a1d245d486af06fe19c41da82df062b206c41d42db88860ca45e0424f97622ebc1ed925d17520dfc4b9812b06e224c2088c14b176600145d7830706122d442618bd6800b2c34002811107b60f649144005800a2eac04a832706920f6c1ee83d917620c641278bc502360b6c57b8ba885b700ec1a480950496026c00d81d9027a01f413e424f812a0c9c340811305ba207441783e306a904460028bab012a0c9c1a483db07ba0f640888bb106320c6c3548a27145e0ea40ec898682231c940888bc50796093c18a8bee849f00145d58095064e0d245eb831f0afe19dc34f803b0236235409e883302c60d5a088c4bd0e9a2f5a002cbab012a0c9c55786cd17de00ec5dc8bd10af62eac04a8327155a00145eb8677097a1b543688bc50236076409e8183159e247c026925d1752179c08891d900e1044604a83270f7a1f0480e881b0fe220c412882dd0b4e0d4c08882db012a0acc1e783dd07120e2c4598971042a07ba002cbd118ee2f14340811305ba208c41081d90f86001418a8bb1049e0dfc4a4cba91856157e2b1856b0d5d093e1ed83dd07b2289451483af130900162bd809507b60f741ef874d176249745d485e706fe157c4a48a1b000a093c0c18075159d31de343811b09722f44280929097df2d4425f8bef1789317e3a6831897df02541a4824b15b609fa5dcc6cd17724a1c5a84bb986922eac1ed83d917720764832831a977330145d48095064e0f6c1ee83d9062a2ec457bc37f07c62892557c3dd07b24ada141c2530ab60b720a5caaf02960a0c5d98bc515ee2f5c18192ac95ef052c5578283178a12f45d9428385fe0bcc57b8bb9050631125dccaf705f20bfc5dc8b2518c649746118c089773130c5838b6d24ba308c5ae4af785e60be41808b4b18ea317c92e8c23183d2bc680e82548507130c5b3414b84760a0c2b7814b0b0616042be8c9f19321a245dc4283955e0a0c5f78c7715e22bdc59c84bf160d2bde57b8ca4a10f12fc3798d0095ef12fc2618af719f7006400980ba99eb00cc0428ce5802a02ea50ec033143932c60098019017132965578b91171632946588b66996f01349054ca584760d2464483230062090c3fc883f07b60f7434482ef002600643798b6d07c6161c05c81ad076e1c943574c8983ba02f2578cc7717de2abc65b8af117162c1c652809501be00c417e824316da1fdc40c8c7119072d749428c0516fe10f45cc4af1812a32dc06f8c7700620a0c55782430ff61fdc3e188191906339426184bf19ea340457885870d12) (q (ReplayFast.packedGroup 6 0x3fc4072807900e6001c03745cd811e043c00e82410fe61fec3d487c30f9a01bc071807880df04ac03780b0866b003c0088013003a012c26081490ade09043f987fb0fee1eac43d87d90f861f3440c88c50669167e32084a089ef1834322864311650cd626085630ade158427b8431089e20740718563086210cc19a80ff0cd2167a19ac0e30a66043c2b785a708be117465f86490a8a141c2e684a101f608b411384e90956132419a45cd8cce062c3ca81630a4a06b409644f789ee03fc33480e30b3f192449444f7876e038c2a284411faa105420b846109921354324844119b2337416982ab066a06b4058808d054a3cba19ac5250a3a1c942cf855d0c1905267fa8eeb1bfa362489587fb0f86038c0a4833508823fa219ac5451a1a34442b1801d002210cc21885070b4e11747ed804f00e2058c0b584f109563e2c37d877a829337f437a8ff48097158c0258e951d2e384c69c8da122561fcc3fd87c30f9a110474184330862141c2798da108823a0c43d867517222e542238e890a8a169c22e81491cf6013c0c5816301c601c20c5c4f109561e6c3bd414997222e542a284a10b4e117406f8e7b009e01c40b184e9095613243bd84ad00160cd2025c04b1a7634a469e8d190cea44ac3f987f50f5e0524220818b1a6505262b184411a6610cc21885090291062e2b786471a6a169c69885a10c1105265668ac90ade111c69a85a708be151469885a10b8e1b3436b84f11a5602b60c5817d0419012e2b285630ade1584419804b029202b470b8e870862090422787f30f56207473f845b088e3a32056c5630ade15840568e0d0862113c27b844f116e1eac40e8e0b08b6111c70744f78ade111c70785a70a8a382c027881d0fde216c36687c520de13c2056c2410fe61fec3fb87f50f8623143d780ad09ee111c74044f790f61eac2a283b71cea105420b846108c6132426b84d501c6192427b459f89e61c54256877b0016002419a44ff8a36068429244f796fe2e0c25184f70ef61df427f860d0e4a167628d85250a17068428844ff96fe2e0c5c08b7d0cea15642f085e30b8e1b3436b84fe89ef2dfc5c18b8116fa19d438084f70c1a15642f085c70d9a1b5c36984ff8d9e13c472588b302c6062c4218071041a00240c884ff095913de5bf8b830e4a1cb428d85251cb6142c0ea820c876f013c40e8073089e037c90d40ad84821fd43d787f9117e1fec3e687f310f61eac33a8433086213cc227881d015a001c0048447095a132420b8e770a8a139c36683b70a4a06b405880df094219042e643b78d9a1c9434f40ad84821fcc3d5844f103a13cc3fd87c310f619d41db87a9095a132420b80ad245639da056c2410ff61f0c2a284e902c602b403843b784821fcc3d5844f103a14cc3fd87cd0f86002c22383b716ee39dc283845d0a8a038c038833502c61dec255c4f10d7a13a21dbc2410ff61f3422385330f86105c22d846708ca2e14284850709ae1354106877b0a92038c19ac0b100e206b40b185250f2613c20a4ce991c2a3a1433a9261086610c43f987fb09e6113c3d5887b0f86207473e841708b6132474584ad01ca0024039404b811e110474c8e150cea49843f9881b009615642f485eb0bde38bc0a48e4102260b7c1be82a682933a6470a92610fea1ebc3fc88bf0fe6407433a8b9b172e0b5c19a804d10061ea4192814905de0e4419183490b961b4c36791c2866b3a6471083b70b96388416b8b9b172e1b5c36986cf0d3a394c3ae8335105a0cbc4e443b79d321c9434f86cd0dae394c19a871105e20dc43a8879709e1012e93087f9107e22fc3fd87cd0fe6214433a8b9b172e023c3f8859f0b3a168473e8415089e109427984ab09ee13d421d87a91d16012c02485450a36147439281ad1042398c1db869f0162087c3c590469067158c2b785611b4636346d2907f0fe61fec3fc87f70fea1f0c45f88c50f5e20cc9448d98906721ec33a8b0b160e105420b84c909ae20cc6cd84330a12116c23384f3041a367425685490c8e00242e680750d9a20f60b184f09067113c43d88510cea17943f884391b3a20cc2798425001612b2419c5450a361c9430688318b821a7a417c5a3009a0952410c51b0796147240ec5a1009e101a401c5a323991fbe2d085ca8fab124420a428b851609023e0d0250f591bd62238fee8dab151428d46d18d5a1d4233fc0a5014e0e8a33dc6c923dd169e2b1856108b610541e7c01508610e26016837f021a0a5c407880910421fcc16f855704890d4e12a82d305b32064401428ba04a1fd2141c50121d906ce1f281110db50016002814b012a06cc1458c25164a2dc492e802d021a302416c82ad05061fcc12185570aa60b7440082528507407440d828285b32c940a58c2505b202541938c4503ba0f7c4b7812b06e224b216cc095164a497460c42b587123022145c1b3000a052c04a80310b060ad458d8b07021a0a2c58b82d9163e0c9c12187f3203a206c16e855b0ce21a0412b8b39008e015c59583db07be133c20b84b70ace006415442d989860c245a5428b821a160c01884bf09862ce45a5868705160c2458f428b812a0c9c12187f3203a206c42882dd05b215742ad825304ae0a2c02380571656133c20984b3089e13cc280842516610ad61ed83d906a62d8426182b518790d4e1a983cf0b4e130c25f810d06a6) (ReplayFast.packedGroup 6 0x1b4c851832091a323f45d188d10a3e2c2c3b68b9d117e18845aa857716ae2e245538b750b1e2d9445587af15af15dc56b4b658eda2e743bb87650bbe19b430b4aa78a662b4c4c2c43717051db628f8b0b0a6614dc4c28439171223f43b64985a1422e0a310cb43117e26143108b65173a48545ba85330a6e2a9a5b2d21516ea15d44108b8f0b2a2d5c3a483010c32186c5b286410bbe1a045b7d1b10b9118863108b6786e20dcc8754aa7a14210f45c148d18a6a14cc33a86770d3f2e3c8518b648c4322fc5a189850eca1dcc37f8ba316d61b5c29885330a6e42845c186210d3e077428e476d887a2dd234fcb9d17461db43b285330a6e2dbc3a8872d15321074553462197462dac36b803d0a6214cc5b381dd063a247c5c786750a3615cc5ab87250d3e4694468862116e92d9e3b687650a6207e410085330a4202fc3a7809b16de0fac1d18f0a96872614512c1d916cd286e3338496930b147c5858317169e1fe459e8041097a409c594480382261a041ab451f8a3e1c0428f8803143626142248b74943722fc401851f130a1fe42b889870a6214cc29b8449181a2d44646808d0bce286c22387c91182321c59c851b0a3a2b8c39281ad003e18345a180b09007147c5ce880317aa289467f8985193a12f45d44b95855a0d4a5b6c04d11d5286e2f387f10d0219d461483031945200e28f87010a3e1ddc3b28667117e2cbc3fb88c50ff61f3401485770a6214cc29b842f0a3a146c2168087035a1c942ef80b101be039c24e927f19d9147e5b68bb10a3e335c5dc876d0eca286c3a8880317292ee62988533172d147e220851f15b52ec652e8ada975f1d3c2904bab88a22c5a5d4c3171a2d2e9e0d6851c972f076c28e451f8a3e200c2248c80972b10fc64e4b8b8d020c9c16e451f83b614c4299851e96ff17e41534b7d974e44545dd4b71830a43aa58dc5310a662c6c4014b6d970602ac0fc820116ce077c369844117392d9e29885330a392d5e29a85370b4616845ad911516f521c6438845696a314d429b85a30b422d2e5f4911518f52d1629a8537180644546614b4381be190424e4adb8eca1dcc56d8b0c967314c429a8b31830613a2561d22f15862c32597c57720bd2cae299853721412c8646e88b09007485429881f9040214cc892880296371d3428d4b1780ae16a42034b1581ea126247ec7770eca14c429b849911fa125a586c5310a6a13a2583c6ff09dd2bfe10e8789225a2bee87e86de8f8f22343e348d580be42b245fc8d50c0e22fa57bc76d0eca14c4299851b0a3a07743a84adb830a2b5637f9100959f12d48738acd8aca2fe2561d0f1155f1bdc8804aad8a6a14dc3674a278cda184a147c561051d235668588d519f21fe44108b95144e344246ac8d51686342c5568d11234a12f464a4aad9a1629763a48a1a91ab23546854a2f8b1e420a514c53103f20804299851d0da6077a513c5350a66130c2608c9519f20fec00984b491ab2354668843f037e3252512c5350a6614dc217842d003215ac25d4a1b8a6214cc28d49878a6614dc05386030869147e3a6851e917f14c4299851b0a3a342c3b68765117e32544c28cd108822d0c0ee92150ea126162998537085e10b4008856307f122fe45f843d19a1252646e86de92531b34277491f8a6a14cc85148fd8cce082c0fc858f22063fe407d48d58a6614dc216842f117e158c00883f7192922fe299853721421c045a184491a1520ce06f849e905b0ab412a47f98a6a14cc3fc48218d0e439a401c1df0a391fe608d84b48ebb2cbc88a8b148e0314cc29b86f58bee10b2369c5310a661d3c28d46cf80be104a33ec72103560e8a33cc6db21fa44b21bdc22f06f6425a322c0692289190e294869d0a7e43f436d4609878243822f4c79520d517861b283448abb07c48a144f780ae0952254c2df103e49021dbc74f06690e6602583f2866b17e430d41b18bf2185a0d7c6c50ad905262fb843080ab180c2194051a2fa0902025c03f00720114021801d0026004400785610ade158c2c9858f0b12012c260810f029201bc6c588fd16062c146938aff160244ac3f987fb0fee1eac3ec87cd118a0cd42ae855b0cf2129c33e84471b0615142208d7d086610c4283845b08ba113c6ba840b000e01540288399035a06c40d7852503de1c9427b4399825a02c40b180df0316128219ad12b0fea1ebc3f9887b021e0cd46c184391afa10cc27984ad0992105c5ab8d74866b44ac3fa87af0fe621ec0878545088235f4219843108b613cc6ba84ad0b42132427386cd0b9501be00780110026007402584c1029201bc6ff84a3098215bc6d9856304821fcc3d587fb0f861fd43d783351bce158420b84d7082a21441db855d0ab612a43408dc115f637d42278b4f1696158c2d3854508c637bc21280931b760a9c1c8839b07321444106851d044a0c8c2e6c37309e10ede12087f30f561fec3e187f50f5e0cd46f3841709921fdc462887b021e12b427984331bde179421c8df50a8a146c392927e866b2f741db8df480df003c0088013003a012c260814900de3bb42b184411dba10c4227856f066a169c2a28ed50b42013c40e885b0f561f1445b80730b92037c2cf4335888e3b8a072c545092d01be00780110026007402584c10292158c2b783350b9a3fac218844f04821fcc3fd87ab0f861f3440e8fdd08b6))))) (q (q (q (ReplayFast.packedGroup 6 0x251475b467f8cfe1ec247dc0cf044e040a33fc6490ac6092433f859317fa1ab460d47c9889210f46d6467f97de16fc2b1876b0ec61d442cc8a1711f61cb433f8c691dba11046d9803f18e6301c04d8c6b050119fe3b58ee30872111c76e8db30cfe00fc7f087c918e52fbe2b1876317de164c5fe86ad17d12ff675d8449087a110c6d48ebd18a63afa5f7c76b0ec61d4450b8be911f730cc76247c98c7a11a48ce47b18f621f22406c09b01751ec612485931d9a1a5c76185bf0ed60dcc1ac8371061e1ab417b8e1518363aa4328864f1dc21ec41d081ab033e148a3d8c10d005e158c5f78e9d050223ec60a8edb1da6015c3d8843f1b611ec66358aaf010e3a7c3d8880d05652fbe1a4824b17de3a7c1bf89d7126226dc8fa86b5104e2ff23e4c2490b7e1f2414085bf17f3467c2cc4bf7802a02123e4c2490b7e16641378d47194a3b8476185630ac20d6464a837d17ee0bd470a802118d23b6c6038db101c606d404780b10f92202460c90c104ce2fe474f4c078ed600fc6038c72994b19444f94c959dda16fc2cc8565192a0bbc17a81251c2a13047724c95a2520c82641c1f103fa03ea63bcfcf1fd610fc6ff48fb8ac6158422e90d30c7e23ec2184c73874647540d380be96ab0094026882f16aa01ca637c19f18db0bdc1d04c6b81ea00cc05d4c698ed6117433f843098ab089c0ef4c5388ba3f8261cc05f082930ce34e8373142930be40d82de985b19dc08682de985740744174c1b8ed61d8c5f48a1706d60bdc4f283a1075e067c4bf4c1985560ae44698e9e982b11848314c1385e60e82608c22701f5303e0869032980f0ae447e4c05915e2ff646c86da97d3285c4ea8be90756446c4f24bf9802a0a925fbc76b073e0e8415c80a305492fbe15c82a297db242448783ad12392fa64bf91df142d2c560118b148c871dfc3214be58ae249da240c481238d2f763c191c496eb16ac5ba45e987b617a25edc3d717c906660cc91608a7f14a429f4b4b8f12239a0adc15b169517860a985e0871b0eb41c64bd7842e45e2453c3d9114d213e3c8884e97ab1e6486b4bd186d60f325e6c1f103fa04025e4c03f22692f160ec81dd06452f0604685e705292eee8b382a0977316ac2d6877a97631ad41984ba98136025c1614b9d8032004c07b81d301712df600b815924412dd62f985850ad92dc62d9841496cb018c1064b4b84be0d125a2c227019a0832598c2cd13b52c862d18254962b48240384b118a6e03441064b05843605c257bc603014e145c2194ae38c6a15b256dc0c70906188c22c4ac78d121aba561c0a50a1210ca557c09b054d289629991b886f71e7c1bd4889846a125408047f9844a459404180b50166053c0c7475d8f12087444492008c430e9c0ef45cb8c421d742e58b448edb14c429b8b148b9718843ae8a25176e172c55785bf0da62ce44688ae28ebb1d740948ac28ebb16fc3b646218b7e18843fc875d0aea16fc2e5851f14ba2b6c5888b4925162b1a56dc5bf0a6214d459886d2958f16fc56d8ac695eb2c848f54adb8b96147a512c5bf0c43172c31047f98b7e172c51286d28b971fe401685770a6214d41218adb0fea1ebc2bb8aaf0b95235629885350dee063427547f98ff216fc57a88d5176e130c5ed48d591aa2bdc261826918052bde1348be891ab04a457b88d517d12bde09484c31806235613588d495eb2c143fc875d104232345e48bf70aea00bc186826b18aa04a457a90f115ed2c163fc875d097e13045db8be9194609ac1868b050ae22d1652e8c9c960b2b8c010812921e2311c57bd0eb02d61b3486e47f98eba2c142cb856521ce164c2c78af7233e1fe2582d1030eba14d429990ef1ff22d143fcc7f915ea130458d8b048ff304a468d87f9179213045618bda8ff315dc3fc920919d11fe62bb8aaf02c6090c3fa87af0ff2172a5a2cbf909692c1e42c87fa959b008495748d58eca14c429a877321e22c1a3aec5bf0eba2b343109259173a235256dc6cd09cd2b3e1ba84e8959b14d429b8b7c8ff31b34875475d8eba2d143fc8b650b7e2b6c26086d291a3008c2bb92808ebb1d742df8acd0da608ec4688286959b1fe45b28129097e2b0c46a47f98ff220845a247f98a6a14cc3fc84c3096a439c56688d48ff316fc3fc86d291ab14d429b8b4a8ebb2ab45678caf11aa159c2b085330a6e2dc407a875d085a440c654843f18f52dc65568acf195e14c429b8498959f2ab45f68acf0ca22abc2bb8bfd047d2d46016805083af075c8a74b43805a090a567c26b1775235646a8b43159e31ea5a1c8d516861d7421f844919521c0465e4b4391aa14c42998537214232a421b8b15195d2b56019809b20e12b3e56785bf15a901462bb805115ad2b3e46a8b70955f16fc5a18aaf0da6234456d4aaf8b42168c5578b4516ea2d4429a853309822b3c5b24aaf955e2d0a5bac5a10b462dd45cec4c3097e2d144108b6496eb16842d18b430b7e1b4c3fc88d116ca12f45a24b7184de2fb25b2c5350a6e2fdc88a8cb495ab1d943b9922f15a92d5e2cb8ff896872d0c5868b570ee616843b285bf21e22ab488086ff104248bc65a84bf16a12d0e2df812916862c340c182868ebb14d429b875c96ab40743de4aa78ad6159430d48fd81360a92468c6f716e11db689286d38eda2e7452e876d173a18844688b75174614cc29a84bd171e) (ReplayFast.packedGroup 6 0x306a5b7c5a316dd0e560fe8395057d36a603384d7082d369e6d48da69b5b18f424b4da98ca2193474a4da79d1619247444d99819e18f41138d8d892e040a6c4c235092d35d6830860c9a931e2410e85429153003c4544d4786920dcc1ac8371142a271449f878b0d6a086c1f28849105223748fa824b050216fc36f4089811227ca6a2c4791a51350e0a2916a95f723fc48b821d15f5350638388ae9a7f407c12a4d3584aa0b6616c82ce8117022c49a4d33865218f424d4cf988c201a420a4c6d8132071c05f41e19662244a044c7630112078484e9097045e05042784bf793420b2c4864bcb80222fda464c63d065331b448942bb91fe24c44a1893d0e1242a20f0c08904920aec194880103c109461f6808312660b2449641e185760e9c1248089028209440f0827d0f9327d44ed82c9069a23244d341e18b123adc757864d1d661f2432585891d5e09f44fa81e10c9a3acc2b185611795078612585bf11921ad436f81e113b50ca61288141074e0ca40a08bf993ea0d444ed43298b123adc757864d1d660ca43e4cbf90ac6158431f83ed08ba03d43e44bf99d6e1934759863d17f203d42248da697f33adc32692931d650ca675b864d1d6616fc13e824b06522fe260dd1f524460f92194c64b11ce0ca25fcc27d0c9a3acc2c48eaf0ac615844648bcb8c7e117421e8eb0919309644dd432993ce086c69a4251850e0504128832910032cc449a808312250ca60b188010c9a19241948ede9003058c464865106523b82393c9e705920d2c4d98259138d1b661a6892e865b32f4041894084a32fe41434143859226ca0a0c7630ee21aac2ec86fe81130dac044408b93ea239c4dd408985760c1c184834904920e9c2b1861f1a6602242c486fd04f609c41ac83710116193432581411282342c499892f07a20b2435a892d0c7a306449b852f02860f9457d8849108a24f446e88af046a1b646578727155e0f044a141438ac6083c10a8caf12560efc5574141874e0d24184830705e202242c4808b0c96094470b8e031c0219dc4ed82c904360f9442487df160a05040a14251874e0d24184830705e202242c486fd0116192c326832d1a92350469f810d0cee2f2c164821b07ca21243ef8173028705140a182dd100209425e5cd4313ce26e48f0854513c50cb6325864d074e022437e8d330692158c0b489db05920b341f28ced1092237419686df0d6a268448689c3183208d46578aaf0c160f044e4432d997a26cc5088d3521550cae11a85630ac242ac67c408b9d9a306c7764089874e0c241838d3305e20d2430f8bcb1dd22f3c7098ea70c9a192c0868edf06e60d641b8832d1282342c499892f059224b431e89371a8a09bc60a80f51d363b446d78057065616a40138255100a1f643db812d0882022c044821510e1351635a828104961b7c0f0c8d911c6209c426833303c20f92196cee90c9a3b7c77586770c962f3c5e583490ade187c6a2806d04de305474d8ed100ae16a419689db0592086c12a90530bc7201442c907c865b192c4f389c70592086c1f2832d04aa211445790250bc622aa6a2cee90c9a3b7c3258d45050205a41258d3511ce26e46768545138534d632689e719da15145084395872a028c8b34d33869219243288ee113b60dc449a8d291a6315144f8494987ca25244244d29843633b268dc22315f5346604d82be9a2f089c11a897c9a2344842a14d0b92660b3447f4d01844633b2657ccaf19ff080c07d4cf98206034431f484f9df642344274ced8f2244e44274cd9a1b601ca668c9db0592269a65fc233212d32f64f38cb5859a246a636c2cb134d31a648d82cb136519fe6f980e31b010fb61f682cb059224421f6c9a5059a242a15dc7630cfe0aec1f683e90ed6092463489e518da0f8c75a85870ea2492475c4c6d8ec61dac76085870ea23b1450b85d90d3a2852634c76307da0fa42b1876b18d231b42c385890ea2182c4f482c907c626d4757863d089210f46d38fe11d612bee57d854298df057c12c834498db31a43b183ed07d21dac75a83e30c161b444f44c698ec60fb41f4876b0ee23b0475685870ea2182c4f485d9059228644da834d06a227244a18be984b217821f6c76b0ec631a42c385951d8232d45f489e507da446c0f8897f18de31b48ef4be98b2a161c7608be918df1ab450b4be98ed61d8c39283af17d231bc4bf4cb598d232d42c985950b0e3b2c2248dae996b31a42c385950c9a3b7c2c98ecb0ac6314c21e8ed8995f158c2b08779190603ec58880cf0c7d32a635a86de992b0ea44ec4c7385ea077a634c76b0ec61d445fe4c3380be43625fec9f30c1627da3d8c19f07410aee33f876b0ec61ec4464875105760fa41248ee91d6e0f8c2ec8eed13d21a744f348c98b0e165477442bb93e619fc3d8876b0ec61d441248eed1dd20dac4ed827105920b345fe88c904f60d641b882ba919330cc4fb46558caa1b7c46e88c8986740bc76687b1075e25dc3b5819f07420bd460dc4c31c290aee3b587630ea215942b182a3155e0a9c60382bb01f6004400a8019044e43a409e832097fb306c8ea8bfd12de0ebc4da4c1b980e30644da83ab1345306606782be980f24741d5890e97fb0e8c0fe82be9197228c46586548f633eac2c58ec28cff1ec433f4bef9232251616389b08f6319244f9467f8ec619fc1f482491d86)) (q (ReplayFast.packedGroup 6 0x19f44b88e1f136d35860f8822d044e35fc6b08a11130234041d390d521e935fe49e892b1a020e9c1d490d51261358611381f1041e358468b89c323ea209c42283e5074e0ea486a89d29ac334042a183a71142435441491f512e20ea44db4bf7811216442c2828706e6354404485910b0a0a0415e8103041e3c04195825904962fda6aec3af13912fde4ed89f1126a26ec5fb89f50f1e47e26adc3ed123225164a289e49aa333444f94d4f926624b4164893e9a970dac65f48cb809e1c9e66c8a4c8bdb047418f4459a07605821cac6b5069e1b7a196c78d1196150a145c54311422274414886908b20e544ff4089811227ca132c1210419022e068832c811309940458089051617b4164878f134e01fc11d8e750c7a27ac2978083126a0d2403689f506b226ec35a814504360f4430f8e0102e60e9c3ed87e10da222bc47089f70e521b6a2f6cbff051705043b1808b197e099404180890476187c145827f04961f2449a89db13ea382c10d83d105921e3c07a89a70e4e0ae412c864913763a9c62e8dcd1e2e1ad44138829165e211445887f307ca17b41c3880921891c9e2b1856f1f12372c82f87f310122f042208f151ef60ae48d3432d813202745888da908dd09463938251065a096436c428b8ec6022c65f8265010602242b785610b1209cc49a89db17f20b244d3863d183230e44f58d4b08f60a2a6a5c0f52082305268ec47f23c130568048dcd1b8a10f46e34afb85560b4c40b87f5047d09964f9808b15f611dc68e8c15195e07d411989db059209944d34d1d8116037c044823b0ac615bc3b18cbf050e09f42df85890bb2092c4ed87c913ea0b243c789a70c7a09644dd8d4b1ab63584224843d1a3a3f846ae4d4b804609043fd87c311ce01e2132c63d04c934e616489ae95f7022c044823b0ec603fc1958bf715f632fc143827d0b12176469c472786a21c9a69cc56313b61f241648f831eda269c31e843d1fc23de25fbc9f108fe27ac31e80d1134e040c1648bf699f316a42054ced8356068c25c4c158112022c57d8ced182a269a676c63d01c92bee57d858706560d243b5876313e22ffc16489a7019e36647808977126a34a41d383af18d31d444fb4afb86922bec60ac2c917ff0dac4ed4bf78466276a57dc23b0502037c57d89a70ac6314c2b08cf9049615bc15c8bf70c922ffc6a78d7911a620243f98241006200b46b791291a712ffe01182410fe61fec40487c300e6013c79488d31fa12fde2b18c530ade2fdc6a58d7b11a620245ff4bf7804609043f987fb10121f0c039804f1e56234c7e94afb81be158c2b0876b06562bec31f88fd135e034408181f1044e25bc5fb823313492fde1118ced074e0ea41d189a295f708ec14085630ade18f412d82b916e235fc7f68d811fb223260119261009e41da33fc17320a21b6a329c8b7203a13da325c15f0689022e0448d51011627ca1cad1f51379022e3b181e122b61dc41ca85bf0bb2194c326864b011601b413d8273213a425c0f983450cfe18f46348bf70d6a3aa416588ff069e2bea33fc763212e07d41f48bcb0cfd022e1ca865303c208ec464864b0ac6158431f85d90b7e1d8c8ad836b04fa092c12c808a8ca70e543b181e122b6194c13d8273179623243b1909703ea0fa433fc5630ac2426c31f465383c2194c1b58d868ca7194c33f80e71225194e6928df3090703ac48943958ec607848ad85630ade120c5e586530c920e5482f87f31012407460a849b0c7a117422082a51e5a2f041568f0504de361e84e84a0982b19243268bcb0ac6305431e82a51e622f041568f07089201746d98fc0982b158c2b0863f18720aac7eb8bc11e620ae427b8f06872b1924326876322b608ec6f8839508ba37ac6c3843d1bbd0e5660a8de50ec6456c2b1856f0ac21de43bb863f093e0aac85d909d046e09bc6db839500ae16a483c8255010a407400e906c8ca707843298dfb12260ca4073863d1fda127c74fc36b2139194e3298b2f0fe64074328876303c2456c2418bcb12260ca4165863d1d3e00e4042804700ba2c8475a4e9f8ca2126c2b1914a9b0f00e4042805d1a670dac13f46538ca237ca241c1e107c208ec2b78281090619343248eaf0fe61fdc40488190ca60ca415582b9059e2f040718d4e8ca734cc6f8448384760a0412581e1050e0de41af876322b63adc32886530906361c6fd863d01c63a7a75bcd330cff19fc4894df39a6637ca75ac49b1e112bc657887f29d63005c0424eaf8482417c0118d229d5b1a743704e9d93ba0b3448a4d519d3a39da6a5cd510572352a754c92d23c226ba753c93523ea26ea74fcbf718d2239c47f4e9d8ec63a6e71080bc890727ac24189129d1349943fb4d7f8c9235fc798802304821fcc40488d31fc23f7a145cf6d1d1200c41454e8ba02e03b2744cef31eee13de2d484f69cf7161c1914e7783c227ca6c4c9b9059a2432132c0fb1b1203fa0cdc7790eee40548eb820d22ce066c132801a9ceb1aac37e83f50b311b463b587630da13906184909c9c5f07940dc4e21878a446a70ac41501ae0afa2f1c5a900ae178c12a439187220c7a709d01d1641383e3c58e009c1b09241434e0ba01a3e0c3248f809b1b08b46c64e018436457a6f7c09d017536ce01c80849b63016c26e4daf83560e9268cc0d31a311ffe2d1882f0ffe172260dc78b0436) (q (ReplayFast.packedGroup 6 0x13d63c68bff0c7a345c1af876322b613d4294876b0c3e24dc49788ff12720f540a686b50442031c2a184811142227420d888d115e1ee426584f90322128c288893a89eb1e345ff863d1a2e0d7c3b1821d0a86228446e836b07d2425c0f88ecd043a150c45285290ed6187c4de89bf121a1d7435984810946106c28889c109ea22cc1e983b9136d0d7e1af91b704b223325ffc63d1a2e1d8c8ad86370c7602243b88c6f17fe480c8fd8379041e07cc0fa822907d23b044f8878d1d793b0620a801504b6426a75ec52909ba150c4f589351376244c4bb889d0ada0f540a280c7095e1ee40ca89ee97ff27d468b89f11d7a1dc4637876322b60f8431e893517fe1e1c10e85431142227446e88691d820dac766c34f1d8b21948f091ab19513b064868adb13793af675e89f09d7f0dac1e383e89d7b132415585e30f0e1dc4637876322b624d443289ba97ff2ffc65f4c6f86be31ba75dc1c9017d3ae617283429d6f1a8c37f46e18d6e05343b58771111a20a43704eb585ca45423a9c1470eba47ac2608d108dc3132c8de84a305ae1a5236ec6e10ea61b72706c15b13b5245648d82c7136514ee48a891682b73ad44d340c58f0614ea044c0c50112056c2eb80831aff0dc4706415b82b602244ed8d7f1d6b0b1c4894eaf87561c2434e87309d530374106415b818a05063b1915a818b0224062815b0c22175c3348495028213c2753c09f0549387e4e689eb033227ba0adc15b13ed34a628881fb09b91fa639881b98fd206e2529c47912b1225623c8a528e17468c90e470386a234a20adc14102b627d2198c8fd054a027c07d424d8f0645aa0adc0c5011218c431985d7112a387c24a86690b2208d43bf86cd0ade187c4ed8935134e27ac5fc83d1043614bc06484ed0d3a056c4dd81450d6a1b6c47088d90fc207bc41388af244a2c140858ea706621c0c382824d06ad056e3b8835902b6057c143817f16e21c2c03f82e3240d387e44a8089018a18c431985630ed637ec70f4e75875e25f270fc6cd13b624d44f88bf91a520e9c1d583af139a25dc0cf822723aa0e8447e82a5013e0b8407d89bb00da478244ac895018937ee4f8847913d537ce40b87f4818b244c04480c5058e35fa6e5c7df074e2f7642483e4818b03144ed4757843a190c34e875717b936668d88a4c82830dcc0a04d47874e213a4d4c9dd058e26a24a7c9b5058e27a248ac9e305770b1c4d740c58112031415d88370c62245423c8916906f0dac45347d1929e1b6a15dc08905761f4406285d70c6218cc2b087630ee223fc48a852f0192246c124819b06d609fc143890907d2427402e8211074e0ee41e3891704ce36dc487891d113a064c38491b28577175c31882ba8fa30314044863312150aee6a383790b1a427424c8668818b02242eb86310c6615843b187711b3209240cd82bb06d60fa484e9097050e09fc1d383b9078e083c0f9805d04ce0d0c16b80c5071b121c23e89fc818b01b4062838d0fa201b40628631113e228c46387cf01da12643348607015e260c4b9921d0efe26023e8cdb714322f5c4c0438d92fa284c4e980af071a03b43e888369b6f1e242a14db3815e25da6d6d1210a7936660448d7f8c66269a15dc5d50d56351a0cdc3c522fd02263b1819b22b602246bf893e8113066c3b1915b1afe066c04486070ec6352c1b583e9213a0e9c1dc83c70575361e0a684ca9a3334648b34d8180da0a026bfcd7f02c6066c04485910b0a16342b287631b02361c1f4828704fe01740428013006a0ee4177831e9b0f0dac0cd4d818112066c3b1835f07d20f1c30c4d7f8112066c8ee86189a8f1d8c3b883790dfd22563b18d4a90db05143c391e123da19443f088e119511c2e2b287790eee1dc426e91e7201e239425c44fb844e2c420cdc19b13e50cb61d7884e8657063437f42bd843a0cb2128c34d1951066e0f0819b057a02242c2858d0ac615843b1877100fe35fc31f861910da276c04185910b0a094440089eb08f614bc10d89f50f1e0f4403686070ade187c6a389bb028a1ad4707817306561f6c2e08827112a22bc2898519176227bc4bb8383083a0654385880309f535fe11a877901a21244080808b017e358628c86189a8f16442c28d4584b20d6413f419b83c2345c0cd8dad19a1345e24289f0833702242c685850ec61dc4436819b13e909461a4825104fd066e15e808913b6066c6a286188337020c66880cf00f61de40cd8d1712fa04048c884ee8337033c03f806d100225dc8f082271376040412c8d1903353516668863d13d627c4036877110022fe46a291e1075226ec4e682591a8d23b6170860883cb07944764d4785c218240fd8346995f05145d84bf78f122192598d1311609219610e91f88cab1e342a1444b828a05c2195c7870ca90af64f982bd06560b34489432b857a2cc448842bd9aa2022422582bd0a8a0caa15ec5910b0a0a1c1b989e5141e1e442c8858505020af412c82b904960a1c1a4863d0c0e1dac50a8bf708ee18646b08caf06e202ac432893e97ef279408181f1044e351c4bf83a707520e8c4ea444b9aa202242c885850502096412582870c7a2fdc6bf8235195e27ac30c844b06e627d2225c0ab08ee181c1b88ea71056219c289844b083a27ba6bfcbf71b5a3542432c21b1a02150c1d388a1113e20a443291f5137a112c20e89c10a2e) (ReplayFast.packedGroup 6 0xf342889041074907be3b580890092233427884f50c5a18c430f877112761f743e4897512de25e44c1890907a21e2c10d80c90a5e43fc11a8495230a26f44b881450d6a07bc0f047dd9276022402488cd09e213d410889bf0fba0e9c49c89e913921e2c1f2812b028a2cc249cc12b127126fe317862d01121dc42b689bd9d72057c276493b8ed6012446684f109ea18b4318861f12761f244ba896f12f2260c48483d10f16086c064852f0d3a08d424a918506b225c40a286b50db607be47088d903de209c9128191176225cc16b83a492771dac0448049119a13c427a862d127608d424a918506b21f741e682f1074a253e0d585228fbb04ac317862d127227a42b689c90bd605144ec8b050fba443a49cc77f042224e249dc21106b222443bf812b12731a7449b88e9137122464a7891c8bd718b43b582e9112113d6194808913ca25fc0a3878b043604ac49b8a17099a13d44e2835912720e9c1e083e50bd6275249cc21b0f161dac3b187510d2e2884502817f05c20c0c4ea83a91c8913d610d878b0ed61d8c0a288e9160a1a5c27a49378256086c1d788d70dc3212442587df0fce1b82474c1450d6a1f42466ce9f09e10c5618a83b4916b0ba48cb45c1833e17023aec19f077e1d72458c6430d6a26e4196897091231d741cf888d834e0a92443c2030205219e1eb88658e121acc57a4801840604023c7c21d1b6e43f43c747eb922a279a3e4c975058e25ba3c7c7891d891d763b583a105d243fa3a9c15509cd06de11687790ed61ddc3b185b504ce01840a89153041a063c0558191025206da2e0c76b077e475438381de86530ca42e0473593420b244dc43298ec6352c194472b8be61852394c19f077e0b841d047078bfa23f2370ce2f02e1131e90084c7110e222a36fc52d0ed6187c27e89e10dbe272c17091968dbf489438483ad11d21cc227ec52d09fa1c1c339c897116918ee2a28f848bd7212c3f3910e8bc716ac2ee45c18092334227cc2c912dd13362f986168653012419444cb8c722b8a23fc1930fd5113617483a0868f25fc1d78a1683c31dfc34e86da828f0d241a8909d13c90126024863313e501261a38049028e139449a4147809207841a38089028d0ffe3bc877702df40ec09e414789be0ffc4ed89ed0f1e431c0a389770a3218f44f5852f04360f4431986370c3e1dc430a89f706e61a8c06389bb06961adc370884911620f9439587291f19051e26f89ed028e431c1ff89db043608d406786330c6e1dac3b1812b089a27dc35086170ea215141d390ab020201b4055816e889b086c3b883af0d46031c4dd834b0dc22f721ffc23723f50d1e4fa8089009207841a3878708fe18cc31d85dd019e18f43b889351002276c4f5915317d2138423d80ab07fe26ec4f6824b0f921ad40a683331056209c448886711b2132c12886db097a1924226434788fe0224024834717f2431c266851913ed133631e89eb0a5e1e1c3b5861f0ee21a7406389bb0d6a051436d88d9104e48945d889cd05ae067c1df83a0868f022431986370c2e058c23f863b0bba18f43b889db17f2431c266834709d913364bb821b099a27dc09587870ed61d8c4dd81450d4a2c1427acdcb0ea113363c3869d0c160ebc39a8481908e0f9223fc38f03c111560cf860883c3012474f81e0818f0d64063437991ba1b8434b91ea818f0964063434784b20de40af8c39068e083c33d4049809227c21ffc37105090f561828c1286f309641ac8284857b00ec09e40c785ca0d02024c0c70092078406786330c7a24d44008d8c85171d8c3b883731d6d0126063804905160d9c044848505790d9e4ed834b13750af610e878d0c6e18ec3b587630c3e1dc44dd81451a2204a44ed8d010ada0e9c1b986a3063a1bfc17485bf139a0af41d5860718d10a2e044877104b20d9c145834080931e34063863d06f21004024865108fe27744ff89bd195223844528efa80930ffc1bc91e9018e100410e878d0a5218dc31d863d0112187c32a8d111142227441483d513ce281c4e3856d07a20b3468086b7237a19c402488af021a0e0c61787bc87ab0ffc10e8655114223741bc91e90f1a031c200916b0c7a0aac30f83d501be01243de901d08aa21944178ca888ab08743a989be87ab087432a88a111ba1e34200875307a90ffe1bc83ff0f1a18cc31d8089137612142ee89f510ca4784125806d0509100695c924e87ab32f46c4834f07a90ffe2648379043a1e34063863d0556187c1a483d501be26ec24289f5028a21948f086b51b6e344402688a10042237403986df1c261ef21eac21d0f1a14a465e8e9d1b121ad468e847f07aa051432a88651a22228444e85e3009a008446e8869115e2b6c22a807319521b6c33985eb0f7a170c2e087f086f308743c680c70ee209645fc848513ea36dc45088dd06f21d4c4f6437986b2192a145c2e5218d083e349856c818f345c5ff80c713e21e341af852923f6083c2a1889d13761d8c1bc83e90c3e0f1c1dc89ed13ee273435b9224818f27c45ff863d1a2e0d7c3b1915b07c20aac30f85290f1a0a2c503894113fe271c0a3821d07aa1adc2a188a1113a223441488af09961334251840107fe031c48d8d35197e0d2490240c78a521dac30f80c709021ee420d84f903221444506428b871e13d2024c21d23d245ac688802100e60124027804d0515)))) (q (q (ReplayFast.packedGroup 6 0x2f6e1e083a297af04ac10888e9869e23a25d8d1e7096927564ea897e96973ff45444b3197f224d20adc76b0ee2056a582c2490c2d0cbe35a832e95eb161430b4ae3823204f2446c88d12f92b6e35486fe93ab0ea44ea488d8752274a399d105111a43820dcc1b90e6520e65eb883922ed299e21f8f7894b717ec22e842c941b088450641998f0a0eac0cc913f243928360579132940f134c0b04a059b92038c6af49ff80ae095a4ecc0eb239113f627e9176935705144738ca9049623844d5828084cb099400d45439d16150a4e8c1250971260e35a8982938f1f2426e49c182a622424dfc13721c926f6094831e913f1ad41a6889e93571f848c549a980ae33e24c4c0330109260e3c58d1a80d7103c03549798ca22d2a4b9c76b0ee234a24a4c19f18e60e824a2c58d0c2509963bc8777023a099249dc23501a2124408049398242403a491c78b07c9243e08d813c92130eac4c448f19f4a19247d148d7887e39c2458c7890f16299a44fc78b12912256066806a912716845f2489180ca1ca2443c5fd0551219e2c385e290cb16cc208484983e633fa422c1f3110d209e52d848514b120062c285e28e531de43b587770ec61ca23fcc5fb08611f9606884968fbb1de43bb87db8132025c10647c980c610523d8c0991d751e3e2fe82a48ebb028c10647298b6a099a1c1c14f0706006a387c099012e062410646e1838202fa36fc1f123411ace316861a8ce7225452c4643807602fc31dc01902790de61a783788c3f1dfc89645eb83e620022e0c351126d13f6808921c898f0dac1f444818bfa0a8a23ec63309990de63bf821102560a2e34e88e884a308448ab420f877e057a0dbc2f105f20a1a0afc2e90f61056e352869482830d3c3c74049811201240af80c98bb618bc316828b0ad901260af80c9009208c40a08495010603fc780820301960dc40c781d9027202fa0a0c14102b5051e3a4861a8093051c0a0820f142201243f580890c5a18bc2b680c9036e07844c041b793ce1e441118083045a1dc487d889f0fca13d41b881b6841f03240a3814100920224107853b13c608b4041837104a206444be42518ee218b4317856d09ea270c1a686b506e21e2c31889fd0a5e26bc1eb876b0c3e08540888a130d4a1acc4e983a903260f94424884b108a23741bc8bdb115e0944501813f0e1e16fc0c78a09050e0bfc240420f8192051c0a0804913b6083c1a4834d08fa04dc2e087f9065111f6111878900921dc426384f512e20ca487d822d0106227c3f281b7836e0a1413e865b048e3c041019207070704c40c7420f8112012406481470282276c111862f0c6218b43b58763070604dc2e084fd06e21fe419486b50c8622441e586a508fa1d4418e8659041e248c72684c11efd13f626381468707022402489db04460f443c485290ef21dac3bb87630c3e1dc42e088b10bd6131c35286b306e213f4041863b12e225cc35a8efb109e228444e83a7105222bc3a8838320b2461c197463b8106088c3bc876b0eee1d8c3b890fb109e227c1d387e50ea206dc82c828489fb19cc16384fd0c76243a339c96f134618ee1d4884e8bd718bc316856d1306213c1d383a90bd627622e0c0890ee243fc27ac35b1d691206257869488fb088c3c4863100920ca435a86db11c22294491854286532684163890c82830504064414781920ca40248763142a283c8ad89451232051c4bf81e186e2064609b87f8828f020c116876322b6279411187890ee243ec450889f11ba1f941b88147138a06dc8d48250828f054c8a8818f05c204a488789d48193032449a4111842a0ebc46b811103c103264fa84f1065202243b880c906920d3c1a88147213a26e44de90fe819313c40648089032218b4318847d092a146428a861b0cd216fc3ae89f70d3a1b7447088431c3d11f624084f10192064431880890eba1464024861f11221dfc34e84f5135214bc23e85c107a20b1c4d089a30d6a1c2485a8eae8b831dfc4d289cb13720f5c38486b5180911f61ac847c89eb1dfc488890f180e3abc478884d04360f9223ec69d0efe0124044861f135214bc23e863b0d5e1a240bf84f507a20b1c4d58865134513d63bf89a513be219c4e5448189e203240cd819184560ca4024819113ca120428c8a168903086c3c5876b09ea271439489d50756120475744f58d3a086c3c586b511d21b6c09488db0b82231c75789d488ff15a42b5863e83230f1485d415b93b601240ad415f865227ca064c8cd09e20124044876b0ee213d4318815f03220d241a892b9134a25d44ee90ff07ae0324108852f0d4a0b9475c817f0d2a04fc0fd89df0946182490089cb08fe224a0c8c15f09e2233427a86310092022430f85130dbe06444ba897912f625c41e8878b21fe1ad433989730d670f042f546738a5e066438786728323144c3188211025606441e8878b0d660e9c1d490ff0bd626dc4d189cf13a20514064852f032a1ee43ed8b048dbf13c446684f50ee2022487f835913791ace10886e107c9064610889a513ba26e41eb80c90a5e05140b887db104e1ee45d8819103260b5c30489ca89fb1f2448444c78c5e18b4044856c83df277420e89e082bf13c446684f50c620124044876b0c3e1dc40f7834906a24ae44d2897513d20f5c87f812b0d3a1dfc75c82e503f6057c4ef86b309fa131c36f89e10946) (ReplayFast.packedGroup 6 0x19d6297852b012617bc21244718a5a14a45014151993616fc01c847702a22c9c33a84710c2e1e84024866c88e314bc29585df0ace17cc2fb85f918fe302c049842510be214c7c68c7908e221ce28a89ee88e302f48ed8471082919d629489f08b13185c30d86310f2a1c543bd824f8d8206ba0a8c0390a5614a44f789f1087631fc2fb85130c3500e60a8824f22d200e20cbc017027900e62c7859700722f4c2238b0e807315940cb83f5002600e40258ac5167612dc93087f30f563e342678b2c849f05442c4824f168216242c784471a11093e8b481518ac62e842978529049e19d464d844708722c9c63f809d247a3f848498c8b0a12054443e88731fe6193424646758b0a324c2c88bb50cea2c9c0cbc52f0a52194459780e7032d19d62c88bb510ee2b842c28c930ade08fc3f987ab1f1a19d463c487781d616146498591176a49843fd88770a5e14a4328848c9fdb3f4c05c84c11fd93fce06f8563247a322c7e980bc9fdb00ec5b94879960e3e32127c445174212f412788790ac63fb42c88bc7247a10dc5df4fed8ac6110c21b870e90f32c3c2c88443168d093e7f685bf174208ec2cc8445086e12f42b18ffb0c32093c43c80bd03b2130c7f94879897a15942b18b3b16664a6c28080190971093e320852f0a52037c24688790ffa15bc1274ffb886e00c429785291ff6037c328848d24e221e27fdc4bd0aca3fec5998cc9017a33ec28b84b89ff712f42b285631ff62cec28090ed09862c227fdd0930a2e02f27f9cb81247a2e327f8c1d9229d3fb65d084bd0886111421b85630e1e16145a08ccf247a33da387cb4719aa48f467e46758ac249142678c8b0cea30e402f8ab70e1e26240688fdd8166089c8c74675830619d2387c0330ac249142678c8b1872017c6d48ab70a4e1c3c0798fdb0fb6006c08b86748e1f00cc05c870f14393f6e0798b109fb300cc8498467013a142482d820c9fa7076433ac4c116e5054633a8ab70a5614b42568107021e2dcc01d81d9003602e409e815103022c427c0c09d00352e867c08ba11fa632842228443086e2d3468a8cdb0bee48f47ebc4bf1a053f4e1f9858f1a2a111c7d2d16916993e8e04b809d100d3e36297852d24593e067c0912919413e2e08d801a9f130d443e84f87809e10127c0c445086e2d345248cda832f123443a87f6812320240488297032e1ea27bfc79907d13dd600f80729edf216c3fe92609e631cb42bc860c8903120494188069e5b0f7435f877a9c2718cc73a48898f42442c24a888920e6404c8558ba91c260cd202ac0a700a93c5e0348f169e571af437f40898112404a794cffb04cd3c5e2dd84149e2b13843654f078c66412478382c09e171a3c345877a9e13034c1614f0781a60a9a74dc7a31d353c0e34286830ef53bae099813b22253ba62c285dc8d731aec35c856c9dcf1e6c88b86b90d421bfa1b4c36922912fa635f8be89dcb123c3188ee38f4219b2770c79f197d3b7e21484749dbb02ac0ef4edb844e124c06881010926034431888070f2a19ac76bc51715a53b566278b1f088a311203cc0d1202619ac1aa880680ef01e400080769da70efc8ea4889819e2222432c41110ca3b462db877a9d9f2ee42ee419d8c8a0b1431e8864825f04d409783df222608340ce916e9d9b006c889805d05893b260a9818e848700b4121905502593b1690c801a9d8315a42ee4ebf9b1a3f3275ec5690f91223e2b0888e9d7717fc2164eb98bea185275bc76b0ebe199a75ac76b0ebe3a2c3334eaf8bb2174c84c4e9d8ed61d7c33545d58baa173c84c4e8b8ba2175c84c45cb8b9622fa73ac5db0f3619b23dfc0e30f7e01c2393c04f0c9215c43934ae583ce115a521c10f021a3d122d5c5ab15c926364c68a43075a298a534c78d0f0629a2545ca8b1cea2962688c1d91a2130be3038c2e97b71c5c5ed48b18f0e22c2400c6571001057e38d815e9c5f1e6475f40c78d86031a657c34f195d22d639088b496fb1b045be44f58d8613d2107c71b041d192e364864a98a717ec62948718a5e21c233cc77f0cf10b6e37e82da9b63017c6d84e138066384a5b8c46116e1387e3a787490645384e28c80be9bdb111c21c8dc69bd337a46f68443088e10e46ec4dcd9b9a384c22184471b89384e6e484491ed937367c18f73088a3732708c4391ed538262fd842c9bdb37b421d84451f7537b66f084371bd9377602f8b709b97163c8814db78b66119461c4dad898237726c6cff3097e3a5a68dcd8d1a36385a6c6c4bd09863842510c7871441362606780fa9a2f345c4f94331845a03ec06783309b0b085c0958dac911b22344f149d593aa27926b6c233078e437a5aac2ad16a9357e0a791069a6f391c72a84bd1c9d2b8e1918ae3063534d6770843d1dad34a669484c3097e3e1a694cf7509823dba68ecd1d1a5e34dc25e8d3c9a3b347426184bf1b0934766b984c11ad9346e25f8ee69a2300ec4874cff802640a267ccec91c1213047674cd18d5213c258ac04d162932f627884e702aa1372639c6ad18e51b463b587630ea21b44639c6a521fd11e623c8a7098df1bdc27842f785ee1d424e8c69313a131a62be8242985f15ec8534c13809e01347814a3d88f228f2603cbf913b530168ed8c8297ff10044994bf992ee0ea44e64941848e006a3a9c753031d1b6620086d912812f766e6843b1ef9)) (q (ReplayFast.packedGroup 6 0x44c256830f11062acc4128b8a8c431a242b586971502138426f895d150a28c43e886db025204ac46d8993118e1a941158a872126402c310873082b700e434386890aca1a5c3ad87590a561d542948477100e18c42d5887515022a0c27084df0c8e25745428a310db6236c463815b0e5e2a1a518c349069e05fc51a49598aca0fca43ac56507e62562387c58d0e1d1b06221864719251a2e01c858d0b260ffc2c4ccd5086e326a1ffc439088631fa1bcc1fd08ce1442172d19507c906e65418489124900e60dc852b0a5200e454041bd840613720a8c1fd0a2100e636081bd037205441bc803905ca11c21bcc52d0a5211dc23684cf14f1054636081b9037a00e423b84710d161b040de81b908e211dc1bc815100722e84293876b0ef218d4318846b0a1614440f883f312b2178c271858907fd20060d5915c8d8306e443c42e5895e132a0dcc2e5146206e41b7c5130d8106e62a4880109ca0b94296895b037a0b94400879d14621454539803907e62e84272887503720dbc1d383ea94e714b44c84875807220041f984e505ca06f45d0852d03720ebc52a41b982561d640f481e30eaa06e443a843918fd28c6172885e92b3333c21b8c9290030b9442f851310022e8434e86c0900314b453e46c18a5a29fa172c4df09c200e41f982e50f2e06f40a88ba110ea324c63f86c1100210e464d4875897a111421b84c316662e046888cc88d8306f40a880390a4e324c55b8c7f0872326c39d8bb90ef63b3c36091168d1711b440384cf081a07f420dc66f0a210b965d084df0a5e21942958a9100720fcc27081bd08ee151c28a841b233214bc5d0886508ee06f401c82e508361a2c236871d081a15b2432ca730d3a29d2345c1bd0a4e11dc20d846d09aa1dea1bcc97308d90b962978527095e1b0438c86950ef60b9420d8a3114e6256453a8379131d19be38c871d0ad9106e0a880390a4e1dac3bc86310e563b3c20d8d088b5b034423941bd837a14ac296847114ee06f4297852d14d606f42d6850100720fcc3378ba10a0e151c28985150a92109c345863108d2178c30984e507ff2194221844719162c9c2608b7300760ffa432cc9b097a33f2345c5270a5a11dc23982090ef61ba453f869d14f919be0a88ba10d1633da2d6c1bd0a5a14a42d68a790a12141c28081bd02a200e45d085270a92151c1f9866f08ce11944328da9041a21d455b48658a4e16bc2db8abf0ef519be293841110ca16bc55f45ad90be06f60a880390a56149c2948477037a16b43378abb085a10cc00880a107ee324c55b8ff308e62a8c5244ff38a56149c29487630ed618c47678fed89be2a0255dc5ad037a3f4a337c5ad037a2aec3378fd3814a10ca55dc5ad0a5614a4551c54915012a5e3b8846509b919be2d681bd085a19bc2678477152e08243bc8472952f19bc26981bd0a4e0834050929a95232a1c34e8a849493135c233820c8cdf2e842d681bd212619ba43ac4bd157916b65d085ad0a02130c25e8b8d1492111459d466f888a2a422d6c5070a0206f40a880391742149c1f98c93156e322c2608b730b5a151c27084df0a2a3b3c31d84310c6221d231dc0110c7516b62d68a970b5a2e8401c81510a020fcc64584c116e62adc6498507037a149c2148aa3091a187426e85af08ca19bc2ee4aa3956e00e4293803b164e111c2c48c9a952f14bc2948ffd152d16b628485070a0206f40a8803917420fcc6498c8b09822dcc2d68ab70a4e18c40c584e3030240ac233848d197916b655b85271fc22c9c246844720b2326a246c5ad091921d65dc877b091b1b042b641bd82a200e423b85670bee17ec2468501084e21d422181bd10f314bc2948a6e837b151c26f83f3037a324a43ac039174233f41f984bd193512362fd85f7091a00e40a88d0907e6326c2b38ba108ee21d428e844509862d1c0ec8b9a891b159c01c848d07e619040a8803910ee137c2ee841a90ef14ac2948a08891b14ac2948a81091a17ec2fb8567007211dc43ac54709be06f2246c5fb0bfe054401c8ba10a4e2afc24685470ef6134467b83f30d1712f4649448d8bf617dc295852908ee2a8c33287950a35106e2218c9282a32e840a88443091a106c21c844718fe2c9c04e86990d16322a34cc4cf0a024a6c2b584b28d17110c7e984c116e600ec89a448d82a2110c01c848d18f2111c345448d82a2191c21c8ba1088615cc01c852f0a5216847c688550f56214c43a88b7091a171422380df0d321a2c6458c7f164e02747f646998ae61a2c63f8b27247a177c34c88aa8d17440c7fc92590d15217e295852d14ed1c3e2fb856c8d172b145968b0f10f249820a8c151083700e41f9415182a211140a8868b174212f420d843719a9106e20d8cfd0e1e14042b590ed09862e6a345cba10072149c23b8445086e1a2c42f8abb10ee15ac2fa85f3097a3fcc66484c30e8a2e043bd84d121c53fce2b584bd1992130c5c081d91a22438c270852490ef2aec29386170c361e5443b80491e1612f466448778c2e21dc317856c90ef186c30b87950b7e19b242fc5f70c2e186c42f803b097a48f42618b8c8d17149c5998aa90bee185c30d87950e7621dc2b6868b00921dea345c68b152121de3ca8aa90a4e18bc3bd85b70d8a21dc23980a125362a4625e8b3a90ef14bc2968529085a144c548485fa26a02747f08edb0175) (q (ReplayFast.packedGroup 6 0x1aba07ec03901fa1bbc234815f02b6149c23b874309fe1abc345850109ce1d8c3b0830906d905be11983e682bf14ac2948a8101fa1e842958a8301fa1e5c0af86cd02b600e4357858d0b0e19340b7415f82be03f401c852b0a521bbc552415f81fa1e742958a8482b703f4295836f04621e74542823100721a5c07e868906de1e743cb87a502b61384295815f069205fc0d98351069a25320d9c955069e28b20afc0fd04621e5c01c836f0f4a14ac52b852b150e1d6c3aa86970db6238c42681e312460e9c2958111075606cc0af897a836714ac525415b8ec21d6c29581e30eaa14b454f8a65153a16240d9852d0a5629941a4815b069a454451f45898a5614b41d383af0756266c8028a4e8adf1cc44238922846314a4118836f8a5a14a41b78a7908d3151c07e437988da0de4403436f81fa00e434387630ebe1d84293847706da0de4403850906131d0c3b386ef0a8e0c24292436d837a11ca184ca49044a13c2118c52b1501056e295852d14ca0d444b340fd82b611a407e852b0a5a144c53b415b8a5a056c07e8a7e82b711a407e852d046214544c8803906de1b340ad86af0d061a1c3428671158e14ac293852d06da1dec04a8abd1562044c2568883104a0b7416f8327075a2acc1848ab486db11a4318815b0e5600e41b786cd0d5e03f434b875b0eb207a40f187550a5a47fc27684f514660bf452a836d217a0e9c39888ef0fce06ec223844519350bf61a68110846300e48ff80fd00720dbc366815b0d5e1a0c342856b0a4e08c4318877b0412257c55b858915a6111455442318a5614b401c8a9b03d6182c64d8445086e2d1c8498cd482b711a407e80390a5614b423b85630b2616342c3903f02b6145454f8a9b0c161a2c64d90930349056e23b80390b1a161c81f80fd0a5a056c4cf899d0c1605be3288d0882b711dc01c858d0b0e40fc23480fd0a5a056c0b7823114fe14b434584290a02142417e860b14f50bf601c85930b1a257c17e88c7029e2c420b7c46902b611dc01c858d0b0e40fc2c9836f01fa149c2968665154225ac345895f0d8204ac214850105fa231c2b7854901a205ba332c0390b1a164c34b875903d2078c3aa852d0cca1a2c28085090a0e19fc2e0812b10ea15bc1d383ad06060e84522467f8eb207a40f187550a5a254c4b483af0c160ffc3f4466580721a5c3ad875903d2078c0f687550a5a19944b484891a96240a332c12b10ea1f441d383492179189e2c6861a8adf00e45cd844708862c24237d21516e511ae0d5872107410dbe1b7846981fa11c21ffccfd097e326a1b7c0fd02b6145401c86970eb207a40f187550a5a29f44c884e50dee256c1b78875074e0ebc85e8a5483730ebc43a41738b5e49120adc85f01fb14ac0ad80fd10ee137c54240fd8a5214ac0ad8a8101fa13840ad80d100721a5c3ad852b03c607b43aa895d124a06e4075867e82b703f410480390a4e056c78181730a2a137c289870d0d5e15bc2ca85870d1600e48ff80d501a2119c280862705fb231c64d80b9034b11145a3417382b611dc07e8173034a11b421386c50d7a082429380391e06034438680390a5211dc2b685870cca249c2448a88834b1da426d837882e70824101852708ee1dec0b9840d08ce1a2c337417389ba1434236415b8ee203f4101846b09ba00e434384690d16132a07ec17301fa11dc5398039034a1bcc0ad846f11b611ca0d2c17301fa11dc278815502b611bc397847282b700e48ff80fd05fa1c5426784d5081e056c23283ff0a2206a40d28749118e006a0adc03908ee201c3a4815a85fb05cc07e847714e600e48ff8589084e0bf437286f311b6056c2c68a2691b710a4213803923fe14a431888f515121b0447042fd807247fc2c4817301fa13c40aa82fd0e5f140454b42fd81fa162421481730072149c23b8473099e1354207815b0b1a1abc7818abd156e12fc292916f155505ce07e80390a4e11dc28a84e109be47fc17e872f0b12236c23984cf09aa05cc0adc15b12bf2adc2218ac091b710a401c91ff0c62119443381eb11b61abc2b785950c4e23862808a97118e1872313c44318f2324c5da8f8d0c4e216a46dc4650c6200e434b875b03c607b43aa86870cf62a5c30e88c70d8226544af8a3902560d3c3e848c799fa326c25f8445173600ec5a3458988ee201c1ff868b0c621cac2c44875a36a44f2397c51301f918860958f8885fb137c4fa41738b1a1abc7818abd156e12fc43a415b8a4e141c3bd40fd88ee29cc01c852b02b603f440386350c6221dc26f82fd02e62a1217ec5930ad905ce26f84e1007214ac541817312b903f60ad8477007214ac29491ff01fa133c239863115022a0c27084df12ba2a140b9c1b902e503f601c815b08ee29cc8ff86970eb614ac0f181ed0eaa188443b84e1150a257438780fd08ca06e43e8817302562a0c4c986650a3208de2c386ae83730d24518835114ae08dc17e83ea82e714ac54280390d2e1d6c3ac81e303da1d543e886db0256236c4c988c70a321abc54385870d821cba07ec52b10ee138401c847712ba188454286970eb6078c0f6875508e619ec31a8631152e28d40f9834f0db623843f08173212606e403680fc94e718e420684728c4314ac2948fec82b7056c294875503da078c29587590eb6188401c48758d0e1a24338852b0a5a025455e8ab11556) (ReplayFast.packedGroup 6 0x236e050845f085d204e409804b0892111c2a28f429027012c2248eef088e3d0c0298c2908823d0446d850711ea410c224804b08823d0477788db0a02141c2238f4300a630a44778903089e116c22f842708523cfc2d48057122a102c42d88130ffa248c767858b22563a82491c04b08923bbc824885f054a3c3a48ac4c909cd240e224844700963d0c2208f412082125c24c8f0f0c82037c156885f1016205c16948f58cb6117424b48ef8ec2198c481849691b71124223804b1e8611047a088ef11b61d84331849708b623d47a28283120b15a42b285dc91eb128c65e48db91de012c22484411e820154787851d03b6146c2238f4314b6014c61488db11ea1dec75d890388b632f247ac4490096181c3b48751062e3a8415690b091df14740ed851b0c0e1e4c47787690dc61d42477c449009611047a08c2900a6111c7a18a5b0a361e4c757877a91b73c2c14146d58892012c36a8f46912f141c75d483d8a12071428e46d5809611242208f41088e3d0c1398d53003e09b4750912b01c61fec3e186d50b4e176479f804f0a8a20f403846d58892012c2238f43009216c444b88db213219bc36a48db80a630a482248978892012c1368ea122561fdc46288190fe6202402984471e8609cc6a980e304e23cdc2d886070c82198c32d869105aa0f841f18f3b03b6225c2b685450a4a139c7458846912f11240258ea10afa11047a085df0c061834787872524820df41e6404ba252012c44b90c91c7d225e22088970096496446d8447225238ec70188c91ede037c40e844f2435236e02584470882236c4778593225238ea477d1291c6d236e8948e388b27169c22d83f7001e00445fa841484ab0ab412a406f88b61052025c04b00260fd2025c95911b6110447a88db0252111c22086070156432403783f30b26012c7ad84c11eb1012e2b192590b4e0fd4008804b08623d7422788ee80df01b492c8f5307e647fc03783f491eb496425b84cf11ea22d48648f5491eb12dc26488b51d463d347b7923891df3a947a78f6f1039238e3d5881c91c3113c40e48db8882225a463c687116b140425c489787e6467c1fa85631aaa0044025929b1aad222e12c82c486d31afc1b4487986ee483a43ac631081e11ca240c2a101aa120242fc2ad178121362c2865f0c25211e29a9182898f0ee426347e98d1a0bba3e8c5650c251f2e2c686168f831644143475d87260bba3adc0351f151d663d183e8889b1c6c2264755890e2832398c7a3197d1cbe150809f0eb91b6628184b28d8334a469b468b8bee10ca33fc5db0cd119962e985d90ad9116622c820c8c43111421f8cc48b131da426e456f8ab237146e484371b8d15662ac8f6d08763daa2acc44514cd149e2938bfe8aab15ec2ba857f1fe9154e01482450f9602c21f6c5670ac61772194c6bf06850be6171833e85ef46240ef42f5a1fe199a15ac5451bd109563e0825483d3116c619405380a6326417a82b503d10bd61ed82f483d3014c0f48c4505f20bdc04a820907ba0f7c4d0832706963094496814b0156454a17bc77907be0f641f682f70d222fba17cc09507b60f741ef83d9134a26e415a832705460a84612856b17790bde1ee83df122a0d3419441e987b6014c64c81e905eb434c92e8b25088231f20f4c05318120ad40f48c63060e07a46318c99060a2ecc858800483d30f7c1ed89a307b226943b78767074e0eac1bf89b505ee3092029c3db03ee07fc1ef83d900a60e9c9268c09056a308c4d289a3188a0dfc1d48c2512de0bd476e814a83c7168c2e44053812a014c56f804d18c6493415a8c0903c60c145d98023060e07a400241e387ba0f7c631924d056a26841ec89a5012a014c125820503ee311413e834b0622063c4964053a49a0ad41ee83df07b2014c4d289a104f631141a6834b136624b42ed808307da26c2029c06d18c6493415a809507ba0f7c2aa89a100a60c1462282f90aa5014e92682b507be0f644d28a8d012a092c5d9827f00520d240f1805306e20dcc4968e0f1365155604a824b0aaa0014183827e8aab052c6128c91012a1d9c1ee877507be0c141898c450dfe327c19386d7143d078e6048095056a078a2a9c3271849149e1f086d889eb086c10f890488ff19ac80044698cbe18621b7c0e30e4d0db604d8c6a861300ec51542fd85fa390c25e8e3c85fb130c25f8f5e83db163c31441e9811a078e0f185550aa634fc14a41e3848206cc3f9855910120a520dcc57724c245f43f741b395e209020d2c7a30ccd057e0f990968223225c44540fda1fe19b201cc52f007203f42958a6c8073057c07e852f0a5a00e426f8a6a8073057c29780fd0a2a263c0af85150a2606cc27080390a5e1d6c07e91ff034a0c2456381b912ca258c4a8811105fa0d240bf894a837300e40af85130eaa07b40f181e90a5e1d643ad869701fa14548ff81a506121abc1b681b910ea0e9c45a898c86db2a643108a62834b057c01c80fd23fe151c29383d906121abc2b58f0306da186c05e81a486db0e3c23f8e41216506ce01c852d0eaa078c0f4852f0eb203f40af91ff0a92151c4cc84ed06121abc0d9915914c10c2601c858d0ac603f43458fe1034906ce54a869703720ebc4b084e5152613d42b7834d147506960d981a5193506a60d491f0846300cc7c041b3888e110c593415f81fa21e20adc79b0f2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc638a87508dc30264370441d8c461072577c7710ec61bfa42ec56d0e2617722d9c5b31da112962d48057055a102c42e84f68223044425247c9a0821f247048f0895cb2f3405444bb8d1e140c25d4adf8882112477c4995821a19dc1ab42018ed619b20ffc1ff0401222e3c289948e17085c385486d869e21b22d5c5870b550d8e3cf83628db31a3c36c487581b221d23aec63311151b56090875c86c30d8436a4adb8aee2d0a27ac22309e90be60ab82f894d31e44534442b8c6a10aa01cc039170d2b0601c8c84957f00e45774abd8072339a55dc03917e52ade01c8c30956b00e46284ab380722f0a558c039166d2aae01c8cea955300e46634aa580723382551c03919e126ae01c8cac8f070d3c4d545438442150a385c7830e1519e610e867892930efc4a44aa18efe3ab254fc3511c1d2a761a58c1a953700046de4a9981a2201a54bcd49069e1b6c45048df8dfa09f2088c11111bd057e1a0833f0ec2057a54ac0831abd1b6e35a81450fbe20a446e8171195e1b6c09491fc9527160c5b64a91899e1912546c3a1073a2a1e30088fc950b034492a4a838dca1bbc3bd4a7f83b202748a74a7d8cb219847814a7b842e121c057854294ef144438a852494eb16143094a73a3ee4812536c2bd0d81129635b84a494d713942504a679e5613a2532c79315b5298e35f834494c31ad41a686da94af061418d4a55809219aa4cac995214a3bea527cc7721f23ef42208de291d3086447444a5894a361a3f7d0310fdd292e88f853e90df033c44548438106441a23dc7a321011076437884308f61074572914094931e8424a866a948b0e741cf81f10ebe0faa51fc681147d290e06884749003200428e420184021dea51fc113103f0dfc16f881f218128ee0cf839c9473043c1214a358a5a14ac256449f8c82113c24f4a33809244ea518c79f07d127fe2d489fe911318cc4444229845247ea516c3c71efd28ae1b5895089fb0eb427e4a27851220e2512c63108d9287e06d903486c70d8c1f445cf86c61afc1a181f31f6d0bd62b085690b9e0bd230fc21d0c3e47dc6574a0d87220c8a4d9c64d1071267e3a2873b0ef525ee2c6897a8293116c0a4499d9e1612e24cdc73d051d266624a8ee2932b0eac90e449381a2124c08045b7842e451a1cbc5b70d7a4912154c601072e0aa24c9c6311bb926462f985f50ef5263e3ed8ea8931b0124481497ba18e15b42fc82c292d717cc2fc913a89fb1e0c27e4965a37e1fe44b2496983ea1d8c1614967887a3de24b2d0410581258e34384b88d4f027c05086048857035421546a18d421a9c2b64961846a04024afc9e7196a28524aed1bf208123c680188f092b70ab42f38b21000e0a524acc44f2081255622184391f7103f63cd80fc922b17e448a4953958e0c624a8c3c5219d253606880cb0861252e33480490c361e543364925975202fa491c7610ee219b21c5c37f07160a5a48acb7f0546027c162442b8856201a481c0cf0589217e1cc83f4902f03443188493100d204e2fc8aae90230124333480b8a02274236ac22f1d911536186830102fd094e8f38501176222d4269856b0da9012e6d989128003112402584411e82111c7a1854d1026094c0538f0f014202942b880531852151400088111aa6205c106817b0c92240c777826b1d422cbc3fa84f10f5e334a000c04b0892202c79f84411e82094c0538f0f0bce028405280870a9a15c42238f4300a630a40008057009e3bbc6a98817041a05ec5e5826b01be3a843248b2f0fe61fec3fb88090f9a2064462924101620b54306837d035a0ea41f08725079a3cea40bc0f903122f2a405c449088e012c7a1854508823d0412980a1014a00540298c2908b623bc24c84131dde202c26b804d041a03e46a948138b46168477788ef1e7d2046224804b0a9a202c1b78f3e90171124223804b1e8611047a08253014e3c3c2a688ef12063bba2e3c6e509cd094e025844910223bbc2a684471e8611047a082531aa601341b789031e7e48ec7874253809611244088eef08823d042a684471e8624545978ea104ea3cdc1298f0f0c06410422f881284a719242d1857110be0ab440590250f5e205c12985c7069a312248ac54d0c92168c2b88449088e012c7a18053185211047a087f30fea20243d587af10be171c78786cd0c06410491d8ac3089e117c79f8057081613242a284ef031244ba481c85f055a202c8128b20902315342b884410892012c7a084471e86181c4778f3f0c920dbc6a9805d11de3cfc2d085bf00a609ac7508049165e1fd43d785c70d9a1514278808302f602040c484a12436006c333879508be289428d436f803e0dba36acac304191536025844908823d042238f430a9a3bbc4778f3f1e8e1b544088e3491eb17fc28384329023009c139826d04e2354c7508f37009e2042477c45b1e2d20460b587be8f930154884842e8a9b012c22486d51c6a009c2238f4308823d042a680a108be236c21890410a02159c7878a430f92023479f80570f6e204442f454d8892012c12588ef0a9a3c3c2208f410c06029c409d03705491536224804b0a9a204c79f48ef8892012c2a68f3f009611242208f4120823c3c409c85f055a202c81284f68a9b012c2248f47088e3d0c0298c2908823d0422d90d9002a019c2178509041a153448146d58892012c7a386d51025) (ReplayFast.packedGroup 6 0x1ddc7744c9183ee082408140dd813e0372646c64b09dd321e11281de990b1d9c3bc86669903052c3b94c7d804a15d44654c7ba12a186a63bc79b0d461ae437f4c6782ee06041034c638266481a630c7db0ef6186a62ac6cb0ef531466418c5497870e8c38f8bc2984b30943b48a649893026c54682a0988f441481e899c988b2bbc3484c4183fa07d477581de98631e544084c298eb23dfc30c46d78dae374253bca770a39309635487930ea12ebe2c88bae98470a6c5e1c2491785005e00b8ecc93b3051411089d923e9306e3b4875f0dfd30360e981c9040d1a1607b86849813442424e46e18da616d4190468580761a143708984980705841034bff8b1a051a595c58d1656186a5faca911f1d2fce112902a965718443ca88bf0e6e2caa5dcc3df057216c45dc4bbd8c2a2ee62ee8bb78d7211fa5d8c7410da52ebe4b58616974715842b3894a971f135c2094b8986b22e925c1c23302012b7602685a315b92dee3ac83e90f3e17725b5c03310192d6e5e58b4f82f6062410346d78dae37525a4c5f505c92d162c292bf0bb92cf63518aee9673147c1334b358e2602ea228c79b0e2e184435c820d08a218bc7734b2b8a3e15b2594d189040d10d6337843496370f6c173871300352c36488890d069a246a585c61d09b92ab6024847e950707dc104810094fb1d843b8866a94bb04740b04a2980920b145148d5a94b315f42c08e98946f29641a68a3694531e8433549399272403c08e82069157177c45544358bfe10d2287c50f03fd069e0d3907a943747745ed8c06933f19c48ed499d8492186a0abc157024d265e0fa916293230f740a98206931f1e6c2ed911c825f0f7c0aa8225025e40ac0c7808123111c76098813922250546213871d02a211d21adc35b137d136e26d85030a0a08340138b70930f116c88a498580ca0184103491f8ae6406a0e0c1c1040d235605182068d0b03dc2a946838b0a42fc75c423f8d5e08fc34186850cb6198c106423f9d821aba033c57d047d009e01380668b67009c2d9485d804e21720f6c02703d922fe0138a7c9043009c54147e9804e263a3edc02713211ea6013899c8ef7009c4cf4459804e11623bbc027208502b601380ac8e5f009c3974773804e1fa2129c02704a51db60138fd88ecb009c767412f804e04ba389c0270fb51c060138f0a8da7009c781469f804e3ca2346c0271e5905d601381748ce3009c5a245e9804e2ee22e5c0270bd1062e013818a8b6b009c3464553804e422a29bc02723cd14d601391808a67009c83c4531804e1c4a28fc0270b6911fe01390ae88a3009c82c432b804e4222172c02720890b76013903a841b009c3bd4207804e08320fcc21507520b94887402b804e019c20a402783f2009c222802a83f3081c595847f004e07e44c2802a840f00ac01385330a6e081c5a486f5086e2cd2103c027088600aa0fcc0270056110c22281f9169210dc5958cd683f314dc29986f5004e00ac261843714ba3372015c5310a6a139c1038b0d031a2c34013820703f2060c01584bf004e12f45d1402b840e2c343b9876503f2060c37f85370a6a1b3c01385330656247c25a84b3020e0064338856b04e610d416e8ba316d62dec5c4869f16b62e0c28f832700ae2c2c819802b08a10b7629b8535040e1b3c013802f0986330c6798c611882300c66e851f064e015c5a782dd08a3023c8c6432b804e34142618b8e83f32c34013820710421bcc0c186d317e612fc28f85cb177a2cf2013c1f9004e081c3b285310a6a1dcc27384e9244e0caa0fcc2070eee1d94298853703f211445db84970aa619ce13c86668aa707e428f8a2908ff2ce4103445183f214c429b849903f2147c5948027194616043d485310a66037c5d38552841706d42a941f9840e2ab463d8c870416320422885310a6e29bc6438207155a31ec1058c8108a207e429b848514e107e61058c81190e07e421d8b2883f311fc64382070eee1d9429881f90a6e19b44cb8c47212e19cc1f18baf18cd11fe643820b190210e464e420b96561c04643877704161d9429881f90a6e040423f45cb8eee1d9429885370e02286a013cb1b004e2ca45958c8114ba327428f8439190d147e3b68206804f2c6c3d48bb10a3e009c2e547a9811e02344c345cb90422c6c646810f040e2ab463d8bb10b96015c46a8c47117e1ea43db87f3100a2b6c4ff8bb7064e0c046144bf3897e338c41084c319e52ebe0ee8bae97df1fd43d78a4c8d3f14d4299869e96cf008c65b42078a6214d4299820717de13a2103cb67040d2fbe09b851c840f07e4103818f16192f0e226856c84ab024c12a4bbd887e332a022c04507f52ebe2988533175d2ece1a78ce8932f063429885350dfa13ba4c3cc81130e303235bc6b7132d2ec6379910096d72dac37e86d2953f15ac2b286169317003c672490984362a7444f8145049616fc6c08a9e8d6f24244c540c79a8a0964063824704920be486391c08d571adc6c346a38d561a8c2b640c9819239d23f7c7ef24712e8617782f10cf92d961b8808480cf019c5b24b8b814e180c1524b87844a43cc0ef4b3781b2006a574c0b518a9163e11281fb03be02cc05a814e88cb013c0758cd915d107b62fb858f0b5e0fdc0078011082a105c2198465091a19bc82c877b0bba1e4c0f644219fc2158c7fc44078842101a592c03b0dc1)) (q (ReplayFast.packedGroup 6 0x7be041828504960254143822d051e328c133869f0b1e3012062d1230cda24dc39440798e7a1cc40628b3107a2031403c879503ee0f740f784950cb63374745820c83ef031439e821b03df01e459c83d10ba2031403c873d0e62183c32b81f7046a144c28c874f092613b4216826318960f6c6218bf903dd07de03c83d10cae03142e8873d03ee37ec62782f483ef0f4432b80c50ba201e424984ef03ee098a1e8c0c513310bd627782638c221e5488b9099108d086e23b84950c59031639e80790113176c35d8795190a484417a8c450a621a8203cc08900f2222427840898bb601e43cd91110c660f7c39e866d0cce25ac595861b18363cac2c8868d2222033c88583df0e7a096c14380f900fe098c22c40798e7a022431380c5092a08d43d08079149219fc1ee87a10c961b240bf867b0b62274434985d70cde43fc10640c58e7a1cc44ed80c50c4e12543d0807913ea022439e87310a4e24d455a85bf04362cf41e889a713ee27ac4dd862f154218ac35a851511b235044f74a49a1b230cc8a6467f818a13b2317ca651d0901e631880788113031475780888c5b24d44f889f5028305044dd40898cd20224313c4f1018b176c39e8e090c4e18b4147879b092a11dc12580950e7a1cc4670826700ba0a1c4ce87db0d7a27dc49a89db13e226ec4f680c5069629ca316c73d0cd22a9c07e46278bb61cf413f82851492125403686270f361cc4704862f133a17d4346893513b627dc4dd89f10f0a0d2c6a1462788ee19fc23b879b0e7a176c491866d0dfe18b43134a498f3618bc33642618f2a092c04a8260835f06bc1064a1997ee27224e9c9d3153924de125809500ba1b7c4c248178a2e2822249c81709262a1476d91368e7b0dc47568349126e477413d827706b20dcc50c85d700921e546488b390c1e1cf4630493786b23ab41a4827706e60dac49b8a1988ee125475d89f0926f3ab41b9836b04ee09ec1a48937126a27d44dd89db14ca242249bc0ff1922211436f85d70ba2089c3388a8509e213b43ab8b7d21fe15b452485f90bea24da4ebca190756275a498c931126524de49a89f51376276c49b89089d7724d44fa89bb1cea08743c483a7152d3ae60f881fb1a8a320a385c3ad0e1502263d0808894a724cc49e893114a53abe24a84f09d5b0dcc4ccc049133213c2754c9351376350c4f84ea7814a10ba3abc0b3016a006a2e0c757109e1702495c92b12653a96281851a9d470f845328e749c7f38fc1914a5394a634024c0c981075e28622c7c375026e163c4df4aa1954227d22eac5d50de6266a498c943075624c24e9c3ab13a53a86099813b00352cf63c58785143124de1d3893713ee47541d589cc9257250c1d7892a94cb27dc1d789768bdb04e4098801a88b3300c10384590bd91aee77386bb14c918be316862f16793a164ed89f5113e26ea28fc0950a3d39d64ed8d0113e139062d98cf2926f27dc49a89db126e25da2e0ca13127a28442e0897c8eaf278c4f389330eae27a271fc13b18c524a62648928815307ec05490149c7b462422c46af8b1a1aba71bc1a91fa5338635f87db19c103f63cd892301fa163437f4e0f85ba04f2601c53318051b1636986ae8b7b1b142de42e3896e14420abc2e302ad0e961e682e1074937b621c8dea97bb37b45ee4e098f360bd490886670dfe18b43514b8f804e2e3c1034d3f8882401a682caf10a4931b64df8d44854f08b41c1910684c7028c15382a5034618cc766426184c2098a4cdc7950ea11cf624684ec84c7183c308909919c506de3cd85db050a092c04a8d050b221964131820d0d1a1ae44b581b684c71cf42fa861a836f176c142824b012a1e6c4cd800f002a019413191d11dce06dc6368c829a0b1e6c2ed869105ea31142ca8d3e96731e5452a41b7851e442c1428267036e19c4682499b84960254133899b167130be0798c2e877b484c8ba83bd1ab5380e36191509bf3051493a91f49bbb0dc418f4dd18b0a186a6e2c1831b89173e17d85ce9b8f18142b64dc5830a09f2102c371132d063e0fb8205031d36f66c3827c9abf16146af4c2f81de0b74807457f8afe160c6178eec9b5f158c1724d9f813a11d26cdc8451a8936660bb8d449b0f16c434f438382720e0a6c0c2e1079929ee3ad80050a6d1c7e38d871f0cc90cae1ed820d065629ea6afc7db0c29355e88c86ff0d7e099a390c7211b5d35563ca86669a8b1c4c05f4d3f8c5a31da0b0c01502c134de26a84ee8d671c0425b40898cda02243594d2983ee082407d4d059a0a0a3c66c83a49a0b0f345e8873084031d7c1004cf3804e105a678c51f0d3d330e39f8cc299cf2ae40fa8ce699d703dc078820699cf3a9c2b3869e99cb183c3ca86110e7a338e361820c99c30d7435186fe802f005400b4cdd8d9213ba66cc5f514f71c6c2b64017801e005a0d7c847035d079e0f38a7a94cf299c27845cd86e21732480c21d1201335e2d08d9899a700f44064ccb897e130c6fc4cc78a6e12da662cd971b4a12f46cf4cc38e8e083246bc8d71d0932fe6cb8da3087a366a363c5b308291b0e36386c30ad932de2ff820c8723180c86986a307211bc603f80be8dcf1b9c378820c996b1a8c2fa8820922b24541604161803205824bcc97917ed32b637586fb0419328e2c8896b0c3518de31b90c7041e0a9a64fc6010eed32762b385f51933) (ReplayFast.packedGroup 6 0x1cce2fc873322e9339e67d80bd07860bba625c0490582356a550c917141e0b344f1468b95420584345495d92ba2e2a550caa118961a2a1b2c3651d91338e88990c70585073e1048779100d070e0e781c30a6533860098eb0818b134c26880c48e5300a43944cbf996208c2038c02300e123ce1768ba488271bf477442eda21232fa0cec19d01ae036c20942bf91e60bb415f4cbf997e3c5c2b08e1499bb03c48f149278e6e1d043b24489827618740e242bfa2260afa242cfff091212144934a8f9b3a10fc7404a5f827638f212ac5a304a9288e52f8a8f0592288a5a5d10900aa287a06cc0d904cd11e65a5848508f116e62dc84dc9997389c72b8e611a5a2d5470d4cc5995a13aa65fd1091e2e23cc75e82be996f07f40fa81de8e7b092c04a46b7a2260b0a347c6b70d1e1cf41be83ad0d6d22ce31288b2966f035459b45bd881a16f24a2cac31289328e29284ff192b061464341d19eae10fc6e041c583a207141034a2184322882640c05319de12f466f468f992a297a33ec76119010e7e33e89d1073e0e743478cec832f003c0cb4c818ed21dc40d74c6d9b2a10fc72d45238cfa148a550c5f71fa5280621f84491fcd273e50089dd0756273a52ac24b012a074c0e4898514a92a5e8b790e494ab074c0e487e8940b3afc8868e8f097a39ba228c60f08a126863d0881092fb33146658dad1bc502be48b80af12f9235684c875082bb09f40ae845900f2091c46a8131172a383246ac15d132e412422c80791c1914d63ca86d10cd50d364d2834d1341123604f88d4882314d4550415d82ba0a121e7c4110826159c1e7432ba1aa301c6e1415d8656176c0ae909d16610cae502827d0ba2176c2c286570cbe05743d0832b0ade17dc2768ed5091a3182195c5850cae1e8403c80ab017a33ec52a8cd30a3207740ec856b046e13b4195831d0c96320244fc9bb180e27d444f89da94ab02f428c8dd0940b28142a2815c940b05743d08a5482bb0574142494588be081a1b3c46b0a350b1e1b3893482bb176c163406b82ba01aa47cc0971b3d0b1e163893513ea0d3c277864b13750b1e16382848683087454b42c78682197c1638a050c5b01e448942c78682197432b8079122618b447c89a7058e3a6c4ed462d8b0a474c40991bf128a2f84316479b814e1e6a621c2ad0ffd01ae06c806a86830d0423b84ef0c9618b21a0c27d00f2310a19fc0a1086502a61a0833f0d86080c2fb80a898b7080c054491b9222246c1a888fe98970284103494585362514361839b06810cae195876923a931163258526988737342498c31807a37ba602c71301712fe638084b297d31b4c11b4baf86364aec1914b958c6647025bece890481124e2498f731c223db25b8c4411ef12ce687b853521a52cae0ec80bc87d708bc3d183ea963f466c23a449980f21262576c5af19e503160628206940b430c5024ae58bd215b252ec61d14b92b7e03c80bc954345ec2b64a8587721d62539c6c3068129961dc838f247d20ce227883294c30b7415e4a49873e0e8414c907a8a0b081c29b85049483346c67c49998a8e266429141f383f607ca50dc1d50396081a0d4c5f71585052e0d485108243052c08ec11d024126fe03c88890c312666337820c930732fc46bc8d708821124734450fa53615ac45a40c58a1e031246cc5fb08651bfe3c986fe8bf717ec65b47f98ff22362373c501096918067f1843f1be917f630085fd0dcd260658f844918b525ae56f8db492cf29944ed496588ea03924a2c3dd19c51e6e4b2879a926f11ac02a48d99aee0832444c0490ef5141628284b8910f2bb41774847a212434c50f48438d7e47ca3e8c3231b020c7a154c20d12060aa23dfc05f16e108e61df82388f37015423592828eff1dac34a84ca8e7b0ebc52046e58dca1bbc3ed89448e6328b430c472980ae06ca35dc75b0d291a362b587d083e707cc0ef467f80f22eba063c359018d18d60658ae485171dfc145462f856e339a315c78b14c1085e10b8ff682a318d40a8435b82a60d6a313c5010ac610cc00c85650971147e125851e85170d3c145458f80461efa298c37f132912564c089e68927124c221896689273df421b8f8288b31e8c82643d1a4b20a1a090c121040d0e0e3cd86fe866301342d18b9485eb0b9c1ce421b800a1b820fbc887002a1ca20dbd0ff1b8d06460c88d21087a34920c8c449087e35ea062c5370f5101e606280790e7a0642062c0c50e7a1cc40db808903dd06de39e80c50e6206dc0f7c9f513b60d344dd41b785ea1cf403c80830f36176c1428287036e07bc3488c45223a270418b8842818b03140fb82f5092a196c331821b1d160e0c19889f087070f7410686c909cd0cc60fb873d018a0bd423b85bf0e62276c4fa89831375064611680831d92054c1ee8191027204c46a2920722a5086e03c873d04360bd639e8079010608b412fcf01019603341c1899683ef097c03c8083045a1cf4142828703ee125406284770496025439889db13ea27c473a917311420124618882904c2183c4dd86b5066604fc12389bf18da3ae41988a1a84bf01e4041873d050a07dc10dc49508ee1cc44ed81911d4507de03c822d0e7a3c04422893701960a9a062c5db0f3601e4116873d01060a1414380c517d2097c76483171aad031603c873d01060a1c14280890f3608b406281b71c12))) (q (q (ReplayFast.packedGroup 6 0x22c43c68a14824b25bc09286db0e6904960a189e6818301ac893827700f20fb457a857f03be09c406f835906420f9436f8845133e03043ab812504bd030611a80c100f20fb457a88fd120a02ac1a48cff0e222e8411a80c103f601e43b184f9042208b40ca43e580f207ec07241958f022cf40ca42d993c634e450741bb905a0ab416c419589f21e041f2884b0fce06ec0ca89ad0592282a0fdc23501a2124408141df80d60dcc1b58359074e09c413b8049120606660fd876280d725c403589c105e206642ae81df016602d428c837306b2020c0e4851713a213ac30e8671050223ec5c485b904cd15764b880ff138206642ae91db00f24b04035835912e20a0413389650501157617883590aba173212fce1d1a3a013412f455d99fe1c4212fca4111d634720efc22703bd06664e0897100d6066412f41df8aba077a12fc3730b660a041ac80ff108a1b7c4cf82670ad2159c5c482f106d608d412f851515d2151c58d872319e1097e03c861904bd0666178836b06e60d640418079050203fc36f88fb2156092c12e87a70c3216640cc84790b15066603c861903ca06622ccd039221218f45e4859916712706035828104960c841d3836b06e60d64041888c92cb092c855896492eb00641738b7e8ea301e483347118f2e1c443a8478193d227944ee89750f0227824b8c06b05021514125896492df271450a8341141d25961b988f186b218da446c9f51376276c54e8934868f0d1c4f24637810601e44dd89f513e224d44bc89f28b1724d424a8a8b17ee25c46ae89b8854f24d40fdc9f5137624244ed406b8bc601ac18282f304d20d641b9836b03f600f403c82a70c320cc628c85cc854f21146a282350b6507ee024890323a6311c024890323a600f492c81fb039202cc03c861919d6187415341fb80f2037c3b184f90256332c4ea83a913b50666478858a80d7178c18282f300d61b7c0fd8c4924b206620fdc269019e240c68c876b07a9079603c847883330bcc03588450dbe09a4182837306d607941138b11073a306403c80df066216cc28c8515139e27344ed8a2317fa06644f741e58dbe0e7460c807901be1d8c27c83310256369c4ea406b8bc603c41798249060a00f4134806b01362eec05f819f0c6e240c546406b84d2178c01e830506d60bcc92c81fb06e60d2460c888d0a8a1d8c03c80f701e211dc055808303ca01ac27541e5951613e45348d8502560792446cc19220a15143d88ceb027e1d8c03c84770106259427c8d85111907ee07b80df00920cc4481809b054231240fd819f1a890cc66658a0109863bdc7d78d671e360cc47d6406b892e01ac8c849478c16251a27cc4f912e92596059861d09d5255e8ed8a071a89250604184e8912b134c66347dd995a34da3b1c08300f2353a1d4c2c912de0ea44d1475380f203922f1c37301fe15142d9c08309e1162e0418079127e283c50a870313c90786682851c81070784041436788aa0d9a271d20703890dd63b1876b0ea10a9e54f92c118a9097e03c80df17fa259c65f8ec2845b301c4b387170f2e1d420c8c5b3082d063e69a8ec6819b06445e14083810608b4066825f031e040c648884506ea0a9a1b4cdbd050d063e2c580cd01e2097c27284e3045a01e43a9803d0bc609b41b4818f02ee476c24b80bf246202743ee8474831f00f4116818f21e62a5404d809d0092255a3a9c25f0bc6174c37c86e90b16033427284e3045a09f4125809512fe1914116807913da125c31e8b4b210a211a2f1c58b019a097c27284e3045a0a1c142803d049602543a983650bc51d4e01e8d988bc7092c04a822d00f2441c8798a950136027424b8957221227022c5c37504bd0a9e4cb803b1a89097e116837104be0a9c03c8cdd0b1617742d780cd01e209b42f1875302ee04c444a8941013a259266ec37104fa092c04a80cd045a1d4c4bfc03b1b3113e627c897e8ea70dc411685450ea50a9e1b88285049602540668287007a08b46cd8545045a03341b88287007a0a14125809509ce05546a240cd845a03ec06680cb10920dc41534cbf9aca3eac4648f9c83ff1d0c39c81fe8aff15fc8534c6d9ece3da425e8f648c7f18fc23f49ed8496025476490f30d3d04464e689bb13da04444f74b4b833a2d2a2aac55515db2bb47e685791f952bb62b88aec940328047cc4aed8ae63f3a500cf971ac63bd41988f1892af01e466e8aed11e60a12490c733242514262848ea68fcb11045008fb889eb01e427a80fe8b2f165c88144f58fca03ea110c4f50441086627a89570432248259bc203024e2cda4abc4f50442255a611cf25011a37825e1cd711ad2110468f42bb8576245a55cc0bd03a62cd24dac0491ab60f7c106490193be26e44f0811113950a2e4dc893313ce0a2c4f4422184422402171c51b09fe167426782e28e1726d44b789a30e1626ba3aac58d0d89036606c847483cf079c3aa42b78a3e099a06ec2b701b9292635c838292a7254c19146e598da395a0f5c6e503d5267e4cf898a942f22a465f496980f2185a421c35d108516f631c85bc8c5f07f431746db869e1b6a342cab90d090cc6324833081fb03f433446378c6e1e3a228cc23178508fe2c3823e87b70f6c22843e985d229221f3c3e912d20f9a361c9b5123a0b2c50b43438d860d0a679c96f059625fa1a1cc5b068533b602489151ab5) (ReplayFast.packedGroup 6 0x1b120f2c08314d5073e02486911ab5071e2c881c708fa24520e3c2470b220afc2fc81c70c66185a0e3c591057e17e48e081a312ea18244ce41bb8b2200f40e381bb102617e404d87170782073c4c680ba839f096c12e83e90ad9071e01e8591038e2ea430c80790175071e319872a837700f42c88a3319f611f435b417187be1e5410685cb213209747834143810613b209fc21d149605c2093c5e7052d022e03f813f0bb20fdc0454121810624d2045c27300f2050c0458497237e04fc9018d50823b1cac5a48a74811704fc0a1827304f209ec03c808b1866047409081cf038e049c23c8f851eee3bcc7598dc90b020b242d48728824f073c13d827904e6050c09f808b186604740908a83240601e406f88271f0a3ddc7798eb31b9216042d481bb00ae00a478981b3055608c409386e90df21e3c15441c7839e09ec13c8273028604fc08e81210bb2480c03c80df038e07944138eb31eda0b546f98290838f17ac5e6807b00fe240c60c90c70ee21dac0e38231814e15ba0f2c13f240607943b181cf00da09ec13c8273027e022c08e81210bd6298c5418bcd0bb2480c2e98079046209941d3834713aa049c0248bb7053e4352132c7911a0238040a28a3c8463089c0808d471c7d07960a180791511073e13d8273027e04742f58a632406020c16341c780363b1417586ba82432a0c2e986e30dda1a8c2fd87db1bd1047609f86f3024203cc07780ab011604fc2ec92030ba6050c13c807f04f6073c002831f038e047404c809d03ca106c00286e9155a14820f2c0830dd2255c55687d0839f079404180ef01e601fc530890f1901071e07980ef0156001449c831e82671af45854121827e09e413d8121016603cc07780ab00f601fc0418843024e0c240e38005063e2974103412786460c6c08c900e82431bcc09f408b827e1bcc174807b0242022c11881ce811704fc2e982e9024203cc045900e82430ba407980ab01a2048413c80d100f60ba40798019015629ec09f807f0bb209942d681730c3a0e5c54c83dd232604cc09343dd827e1be403d80d101e6006413c80ab14f6050c1ee876f0d2a1994213851c87bb01ec079807f040e17ec71b42658ee209943bf42e9827e17640a182e90de60f742658771010613a425882eb0efd0f7609f8a8305d2006454c83dd0ad61ddc38c843287bb2a0c54c86650bfe1dda174c27b04f2050c09f85d30bb209cc8df900f085619941ee86f3201e10ac35c920300fe03440808227010610a41e682e90e361a54487831e885303440808227179a11342408635085214821eed00f08561ae45418aac85f31d8c09584f8827f01e41f6808304f601fc1398143244e2bd409f849101e603bc68b807b09260be4041814304e609ec1ee4493989e124c04e84ef213e44d2248c0831b9a37a44a684ef1706311209fc143027e09ec17ccd6d02de0f1429241bb8b52015c0dd413f8106050c1398079092e46fc07c80f507da2bd4913827b00da0b643b182f907ba11dc10e853d11421f7c60a91ed027e25121eecc8d0a4d0be61ee80530a4e26020a1c49104e6050c2cc893b12c2489c06582f90ba617643ce86e91506306403c87f91bd21f6c31f8d5e85f316644b080cb244e09ec84e827300f601fc03c83ed00360be40418079129a2bd42dc45998106166405986430b7a1bcc2cc8083244e027413d909d00f20fb457a8b31092516f62cc8099046a03bc0418279244e02ac002820704f60c8c2de87970e7e0124106877709b213b22dec08304f609e407785990132027405992270156001400c909d046a01e430c87d11806137c2dcc5270925166613c827b0b321bcc5e286f08b3309e403d912700fe02fc07780ab046a020c0ec84ed000a427a0a1c23504f609cc2cc85b901de09e403c814307be240c16e811d0b560c7a0a1c5b90b32006403c88fd0f1e497454381428b73166400c823521722a0c2dc878f193e0a922dcc0790b3200641f6823521720a922ccc07f240e403c04d8960892312443a9406f8b5e01ba2c5c5d1222e176c357458984da09e40ae455d8046482a271c19d143d12662a280e58932039211fc6f3047d10462c881b104d209dc2fc90491e0e07f41eac0c104020f52126c4e308220304320836b06e60d641b88349009219b43ca8e0d13e226ec48989f5126a27dc15586b5028a121c33c869b15fe09343ff8bf68a63144c37a44e386d639da208c36b1cee030410089230f42012410643e587be0f6470643418066262c5b2425f943e11d40fe81f504061624678422d8b7a19ba0efc3210dc20bbc20890d5051d06663c48340832b2bb47e78fbb1ce23d2479285ef0a6101ae1b9806a8287159c6d7406b80d6178a092c1330276138a060c5450b9901ae0cc827102860dac035830b06b2030403c8195046a345c0924199833201ac1858281049623c20ccc06b028608d40cac03b108a040c6318d448287151403580c1032a09c41b5830b028506562a2806b01e203dc16e830b06b200ec03c8281164a1a1467589850036027424b88f32212224423a40c1860e01ae03586fd00d601e45a2806b018203fc0ef819508ee09c413b835906d6049602489030249065603581df018209dc1ac82351b12314485d822d0331049603c812481830dac06085cc82870d6403c8477092e46fc092c76305b2087429e88a1024a)) (q (ReplayFast.packedGroup 6 0x3d82014c0451d563704014805d1de2160c14881d10fe61fec3fb85f710121f3440c80a91e7a1e6c47b8f111ec202341568c710162082c16982cf2196193c0fc40a9808a3aac02e8ef105221fdc40c87f3203a17dc3a780a91e220ab427b82d31ea219042d386128153410405391bf23a101a601a8183121d01760348f61015219247b186511eb601740738dc101c63564249864101be128484e8e7681cf01a47b080a90ca23d6c3248f6300ba0b34165864101be039c05e86190792146460489a481cf204c05e84550c3102a602e80df01523d8c11e8f4b02fe3d6c0738dc1086e3d5c53f85f7247a0bf20bfc0691ec201147558577047a3d2c14887f50f5e29347a880a91ec6017406f8385092619140bf88ef11e62dac0e8438580d201141adc0c1050d08f60548f6300ba372c6ac80e3096102a605480451d5601a47b0823d1ea2071c0eb423d81520d6c11e8f5686b701742c98f5b01d6075e8cf8d588153011475580691ec215dc7a582910fea1ebc21e8a4d1eae3d4422188ef1eb501760228eab00d23d842bb835b1ec619240548f4b05221fd43d78a4d00ba3d42054c35b1ec600040eb405d8152356413780691ec20d6c7b1864900ba011475585770b76105c0bf8afb17490d6e0548d591b963d2c02e8c3d06b637041c3809d0132025c7ab8b4f086e0e144c44387815235640198045092641a418d438581ea3d6a1adc0451d5601a47b080a91ab2372c7a582910fea1ebc3f987ab187a02ac22281d11eb623bc0d484990a8a3d44227845f0b4248dc5a78929080508f622081d7a2d23702054cc3d00da01a4022828700d6244a034c1d71b820114755802900d21fec11e406980d23d2c0eb8dc104e6356407180451d561f0c1ad8f51009e01c49338e4302d602a21adc0691e96075c6e08c3d06b63d6c21d8f5703da16b21adc0691e96075c6e085931eae11040df8f6280d3075c6e082731ab2038c0228eab05221fec3e181d1088a3d6c1728f5100d201ba172c04f1ee9075e1ad82e503ae3d440278385013e3d8a1c2c0451d5615f447580df224e3d2c21e8f5703ba29fc65882fd116a15ac91e41d780d2011417285b1187a3c5c20b82711e7205fc5d288f301b6026c4de8e4303ae154c0418233058d0d6e1398d5885cb0114138831a845f06044bf41c78aee2fbc930416d8aee013c2ae415f8d7e1bfa054c2711e7101160228f63015204960008dc0815301147b185211e7202a403c8083024a09b41358f611ab2192449f816b11323cf40b792a6824b049444c8ef1015201e42908f390092240c0af816b1ab209e407a8f61194a3d6a0afc0830ec624b453285b6824b3bc40548079008a3d8c2908f39187a3cf4124816f00920f8c48189e5024a19247888f61150e23f42b382e4815314845958c890639011629080451b8202a418e815f02cf01e4595415f808a3704290815f03761cc46ad415f8a4202a40228dc1037605bc6a841259e7a3ce40b78bf0815301146e0809f8ea23222022c0a9008a027c78886070a423ce40928f3d07c6057c0718d5904d63bc40e382ad1ab642ec5228a2d12a21c2a0afc911148a28b44a88bec824b011402480a9013e3c442908f39062222640928d5901c62c4c4cb82c31ab6242c1e3822f055a223c4f68ef0824b181c290827904d63d8477881c7055a356c4d8890b07720f1c1e2909d0ca233cc4d186c3090226ba054c04520ce027c022804922763c4405585211e7230f461f8c3b1e7a0c740b783e30ec627944d282ad055e0ac4778826d04d63d846ac8c831092193c0b3816d073a04944e58977070a0e1c1d6904713d21ac43bd4045813e02ac2c88521008a057c01b826b0151057e024815f008a01e404f85910a423ce461e8d5901c624441f18f3d062222646728b131c060d6c87985f50749057e02280790a423ce422c875902be22641358b131ab10116290804508f642745168524808b0fa42c885210bb629242fb8f57087e01147a543e980f2027c78885211e722c340718d5904d63bc415681c7069b0d343f5409f8bf226742c4807907d2027c05180190a423ce4123860922ea1d745ca8a2d011209ac58680e31ab116262fc8b0487d317e45828b7f23a2148479c82470bf2164403c81c704d6097412c825b04da35642b68cd918ee038c1f483b91619148629085888b7b11147a545218b7e14822dcc41123a1148629084931ab230f4248837104d20dac1ac83730182071c0248f5b0fd6356c33680eb0f2a1e8447f891d121a187c29d45b7855a3c42290c5211b8216b60008f628b33140402a458984ee3d82290c52116ae3d2a290cf6304ea00f461e843d1eae027403580ba89f3489c7a5449384ea09ec7558f61092622f43fe8291165e3d2c258d1a51b81125e03c8ca48927124c1378ef08927168c0608ad71eb5124613a806a832306bc0c844818e120eb42db42378b0e1bcc1cd823688fb490c1bf880f107e0ed223cc8d900321ea2226c809107510ae1ba8d548853146427843dd8f26174c2ec88d487371d0c39c86d315c9055e36584b302ad0e5e13b8588868f15f45be430989aa3902175ce39087a38d20bec07919e21fa40be815c822b045467542e98f464472164c203163d0afe5d7831b05ce0e6c87442a981820c7214fc7490ea909963ca85870e6e183c32b8bb115c908c62c3820d1d16) (q (ReplayFast.packedGroup 6 0x3a642c2874b0b3616bc73f805709ee20b41558e31077a0c8a184c2f108924a746d242f184e6198c32d865f1d32489c73982f11cfe388c2d48057173e09e413d85d10bae385c72a8291087a1fcc743901d13fe20b41938e31000e16d487b42f18cbe3a640f4843d1d0d06ce0198dee82db388c0b68da5066a39cc8d28e990b4623420b6ce2302da0c240d98e99037306e412bc4491ce506e62c984411d0d05b62d1804d004641fc3f9901d04ae1fec3e187ab00da39fc0b681b9038e10244648bb3144106ce7118577066a39cc1fd8011004641fc3f9901d0b4601340d982ab23a20bc219ac5a3009a008c83f87f3203a095c3fa87af0ff61f0c2bb90cd00e6078c5b3878711d10c260118e8d1c46168c02842fb88b64aaa178c82d1c610b862fb85012536296c00c84b90f5215943a286610c510a9e0278be324710a7e318818a837b25cc28584750ed206f2138c4411fbd03661478aa70c36412c2fb88f322120362116c22d035d098e03c81190182077c126421b9312287402c805b1819077e3b381de83e3092c04a88a900c2019460641df8ef219b20bec6b909dd046608c80ab037e049403c8b2b000a32242ed85d10b0a195c32e829f02fa13b41318c61017a33ec30d86c9039217e40ef417d854e046405581bf024a01e459580050bb617442c286570cbe19740f881d3039209c410d8015012e2ea47d180a913222d6c0be42a7823202ac0df812500f22cac00285850cae19746308cfb09a21aca138c2630a32139a10dc11903e2074c05581bf024a01e459580050bb617442c286570cba086c2b68c61017602a42fb80330b3a0d9478a421b81562cac644821a83e32b7c08cc07907ca07c409285db0ba2161432b865d04e216d408c904b222e318405482a705de3b4c17d8522854f1b2419d8dc509d909c62ed86570cba07c414f81250ba2161403c82e10ada412c88b82f106120a9c18d8271122a3832184c1db07261492178d03d0e424172170c5db0cae19740f8829f024a341c1708a5709d90b862e8865704c62a9a0f8c1250cae19741c381f10dc207c403c865d0cae16142e881252096445c2c582a7064609c41608e0c854f446c85d852483e3197432b8125070e176c1d3874f17d207c46ee831f06b20dac15341f18cba176c0928585076e1d3c32b838717d2341c32f80790ba215b405485f703e206fc63082e103aa0c242368ed305e238842b783350d961f8c2938b0d09c20e341ce433580f219742c282e1076e388417891ad1c190b863a7865f0cba341c2e885850bb6049432b838717d215b42fb81f10a4a0e4c0df84c705e20b8419a856f09c2149a1c9c837079907c60f881cb074a0e4c36a8359212e0f321d2c1cb129e2f4418f439d873a39ac7e284c11f7d0e7630084c3151d0e1e09281bf0ba2161432f8053000a0e1c2b685f70c410e1e09281bf000a014c32f83870d0e11145c284bf19bd0e1e0298005088a2e142618cee866b176c2e885850cba15b488b87db0ed22a9c19a83a50d950e16343889482c3058405d42978596251a0b3c3df02ce0f646a840f3810602f203ac0830279000e45b88bb10121f0c14b800300e903be01d813d19c2022c07980ef14c21cf413f42cf8a32205a132c58d04ca249a115c18319c2262427882bd00b6016411581c0845f34440ec822e823b1614447811c852b219c2c3868721fd0a363d0912282db34f40b68e7e847b3f247e784c11ce1082e035828683f30ea44ea41d7992201aa0e8cbdd1f062dc46e441ab8e5a11f20bfc161091905de3a48bff154e0a3c2f98cb50e1905c61ef860f0c2219640b8867d033a198488491bf1696138c423825d03560f0459c4125a4b20e5a054c5f518f501de041818102ee3012014cadb02d600a202ec03f051901160da8976805341d403b4007800e02a47a5400780ba3bc40148f610b46011475580071eb600c402840a980ba3bc40148f610b46011475580071eb644a45a88e42805300a405480df024a40847a54125808a3aac02e8ef1024a2a4c6ac40298052001c7ad803b008616f46e040a9805243240548f4a824b13e4014808b0151039e3fe82908153001c7ad8437088a3d5c53f8dc0805300a47ab80a921923d2a054c0071eb60bf422184450a023d8c5698dc08053001c7ad90c9086e3d2a005c0eb11d5001e0228eab00523d8c2be80070fe60a445a181251e95001e0738f570152011475580291ec615f402e8ef11012407443d84f71ea2164c91d845b1e963c4401885e717820a546e08007001642840d984f3079e156c26484ad099e3d7a073c0a900523d8c02e8ef101ce370421e8f4b224e3d840bf87f3203a20bc0eb417f80523d8c21e8f4b008a3aac2be8b43024b44a472140e7805211047b140a980523d8c092805d1de20ab478882ab01522e2c7ab40a980523d8c21e91691e9500a602e8ef1005202a415582ad23a63c42054c05d1de205fc6ac804d01ce197c2c280451d5602a47a580310b0606cc2cd88df0bb905fe07380451d56017477880a91e960a443f9901d101200a407a8033101a3c4415684f711a63d440f48f5681cf0114755805d1de202a47a58f6101ce3564249827e81cf168c14887f50f5e1fcc80e8583105e2fac5b640a9a34a00a60228eab037e3d2c2c1829103a200a43fa80df0f5e151424c84a108b6190432f8f51149a) (ReplayFast.packedGroup 6 0x3f7c10d8d79079e3b6410180c30a8a07747cf84c9099e3f440278cab1ef61bdc204840520fa169422784571e0a127452a886b10d20184174911d11ba22741cf80dd0f2a1b7429e89d713c50f3e34381d3199a00f41d443cda2d23ee41d68fdf078f045c2618e82878b45a47dc83ad1fbe045c74180f701e20e1666684c3097e3fa47f28687070a14121e0c3c10a4a147427884ab0f26330c57843c18a4a1d0c39c84ab0419045e666803b03b20f0409e8115822e045465843c183b200ec6668076877b496476c43b7812e2d6a1d6c47712aa45a413843a981762ae404b8894874b020c03c91e484e309c42238dec84e309c46f8416782ce30ba117c167045d0bd62ba8a4c8593059c2a942b987c20cea110c771059108661b58a8483ef0ae40fb40d581aa3b7a0d1c1a305e9037610c85390441018603080dc839b20340bfc07902fd07060e6816703810e764cc852486cb04dc52f435b869e37e2104c48f0c621e8423684730412035438088d909a249ea1a9d03d220a185219dce0d00f23542193c66d023219aa192c0ab0a8508ce060866c82ff05fc4c6823302fe19fc19283df0bf22bd4105807f019e08d419382b9124a32e2119c33b02fe186433f8232867718640bf8083064a12ac0678049058a09bc12c824b01161bfc31b4233846605fa152d1bf01c9093e57a828684670f7c19285f900d60a1c13e8585177105fe30c817f0bf20a9405188ed22e905f6127817c82ff1d3c19380830bf24934152917517161ccc119817f046a3ea44004233a49a17e415289bf09b212341198d50864f020c30c924d0a3212ac44443258b1a06c2184c11922e102de31c880701aa11b42d785bb153240e41848d5b1a66356c2b38561064a09d401b89511c5e02dc30a83f71bd10c966ad831f86d60a12184c63908da16bc5d1416d863e28343f1406fa47a14042b588db09722e7429b406380de3a340b68e990c9a018c4f9406f80de39cc0b68e9900c62e7c224843d1b4a3a1c629809d0a8a4a7447a8d3d037239fc1848e970eee16cc947430982da3a640378e7300c606420dcc45b0931064601286490e4e20cc1c6416d82da39540dc806303221862154c0f503d105b60378e730372385c2c1803100c62e7c12087f30f5640740b6806b04de0c9c7118e8d01ea369421f92c11d0e095c73f80570611095e22d8c3882db05b40608e8c83d318642508519017906e60318b9f037207a40dd836b0922356a0f4c1b9064a34f46d280e30bc6244a0dcc1b900c62e7c5828049193906e62c8806f1ce6018c0f481b91b4907a61928591007a06ec142806f1ce6018c5cf86192582185c71785f71ab63a1c21b8e8d01ee1d3c4df87b10d3e0cec15441b9887e185c2fb8e8683230d2470f416d80de39cc0318445086e18646d28e871dae02f2037d0c900de467c69e406f80de45a46d2406f9d2e01bc0df8e9880df0dbc73f844708820d947464063832234f41a98e9900c636940378e970cd20dbc0dc8e7e80df018c6d283531d32432412b406380de3a1c1a98e9900c610f4739406380c62d5c70b406f80c6385c5ab83531d32018c70b807900de19a46698e310bce314c33387a1013a3a5c2b881911a7a1904739816d1cfe29341c685a1116e113c3f887ab085e48e428084a71d2505b622d80e480df018c70b9127072d018e03191691ce5018e1a98e99032234f42218e8d14b2008c120843d1d0e314c04e87f3203a1eac03c8b9f11ea05b474b8663041a0d6c711804d061239fc037919b00c607a2184c5a9162e20b4184435b973e0d4c52c8e99032234f40118241087a3a1c04e84431d1a23d4629816d1d2e198c10687fb0f8601e40f8806f1cfe33a40b18545095505b60c88d3d0c82071c0b688ef1cfd0d4e08c81911a7a01e41a98e1706b6120c746435b83220d6c69e435386a60e746d28079037609a405e847b1c190d4e08c81911a7a0a041428353018203ac746439d832234f4071862c86a73a5c0c88d3d0c82388c142804d0b460d4c15582ad1c6247448ba80a307a906468cf81911ce507a660688a8832307a474b83251c2e15dc1f8839d1cfe264c02f83a51b4a11242228e991d1a19840c843a5864a385c01881e91d2e017c03c8641173e00cc4c4907f0fea1ebc2e4859b082e055455c439d864a385c73981e91d2e19041c9c0310aee2fbc83f438d8aea20748188a4c870f02740198a170436053c6064191973e10fc74385a70bee116c44b819086b708ec036835a86cb164c743432783d2329474b432584d600dc0f48e97064e2574192880d013631ac03c8ca51d190c967438da5087e0c92193c26b1c46012471882c118ad0c962cb8e7283d307a413c8e168613113c19241e9a44e39cc0f48e8d04e6388c14887f30f5640741848c331cfe015c2d48bab105a3a1c192d0411c610c269138e7304e6388c14887f3203a20245cf91bf064a3a6408c83271b4a474c71882ad09ee234c73f8e871b6e16bc2fb8308864f489c73981e9088a3a32192d2271ce607a42218e8c85e3119c606876c83d307a49138e7283d3022c13c827304f6385c7118e5505221fcc80e82f119c22f2c0f48e7f00ae16a427b89ff105a0aac19283271c62001c506888683d30bc4045805f03d22624743843f1b490c262c28bbc85e309e470b82731c460a443f9901d04f60bc404581e50612))))) (q (q (q (ReplayFast.packedGroup 6 0x39bc03882751a5e0dbc0dc8e6680e30074185860724b2260a00ecb5704ee01c4186830b00c601d4179801d05d6042c33b872d0af2056c7348e2910fe0dfc08a841f1182233c4188f3082b710f471585e7022a230409ec6491e610456404881b0cee0e2a085ccd324ba1242038c071013a00f4186827503ae02ea038c30b061a0c14179813d00c6045425e807116ba01bc7164071861a0c2c0318115097a027403a810b0cee496401e85790bce0dfc0ad923d0a0215ac85088db24f612e4038845b0c3a2e740918207012a16a45bb415b861a0c2c03180750e5a15e42a281b91cf20b6c50285a10c9235d208ac30b061a0c1403a82f3027a042c92c80630af2014c71485e706fe15140dc806f1cce39b440185a105b62812085c30b061a0bcc92c8e3502162d8403782fc8217496471a84431c7501d6186830b00c60c1417980750216396c13b8e61022a2d5c72b413d8c0624dc55741159c6619dc08a85df0bce424c713846b155d045608a81178886397208ac5790c9206e472c85a123620bd2085c5e5061a0c2c031830505e638cc33b857904d209dc70d8e610c922dba03ac3050616496403a8e568213496472b4075860a0c2c2248d9480e30d5c08384b880cf11ac28e40478a8a07741c240238c4e0fe400880130a1d007608b843d088200246ef827105c600748948da0803b0fcc8cf91ff07ea217c24c85651a4637f40098df7089e12dc44d84c9099e1fcc6f287ab1f0d0026171823b022e10f48b48053001200cc011820b00120074171857d022e10f48b484391f8209143fb88c500463f342f28c891f2e3cc4320928e804745a408b843d008e3f1c1718009007639bc0198d6f08723f0400e857d0bca008c2a280670a4a1c942cf834680cf15140d682e91471011e08b843d22d2002401d803308723f04009802300a6258c1d885030a8a133c25080e50c620a7c1028474804745a408b843d08723f041718009007639bc11d803300ce1fec3e180b512ee012404180df1ade003c029857d02b604ac0388b15074a013c77e8739050e3ec428f820d0faa1f72004c117087a0b8c8b484391f8204547e680090afa008c07a80bd1e46024c029857d0bca07640ee8e6f1f2e00b41c48ab919f609147a387f30d12202409382b306fa3bf419c82ee804703d4029809b15aa3fc40d681c903a639bc299802d0036091408387fb0fb204b40b1821a8013045c21e916908723f040298009004601d4737402380120b8c2be8117087a45a46b78023048a1fdc46287fb0f861fcc42881151f9a10e47e085450a4a14740ad8739021215146b78083027a011a084c0b9010e0c42023c5451ade014c06f808301ee01c4023804f02963ec426d84e880130b8c2be8117087a45a46b78023048a045421c8fc103b239bc6b781ad0ff61f0c7e68c93191e1514174824314720024084810b098a01c444280e901c21ee2174c163027b05ac6378f70822b045c21e916908720b8c08a8e6f027a0ba2188c5e50a4a147439284f30c1a127c21242e98d2e08ec1748053041602f2174c69700a608ec0e981dd1f2e082c8868053101a0ea47918693075a3d1a09ecfc100a603d410d817b1571045608b843d087245a47e0805303b204540ec805300ee04f215ec11505790b8e08b8441087210f41718ecb1bbe014c7e0803d052e39bc0ec80759656045403a4297822e10f42208ddf08723f041748f970c0e0c446698f23077a3dc414b8595078a1c9430583011e8e28fc1bf8fc7073e49b45188e0907c6291a1e2cf7119a63c8c1f183c506fe0c047a343c5a18211341d94297822e10f42208ddf08723f041748f971f9a1cb418883bd1ee2334c30383e3078a35bc0b58545078e24cc1f38296878f483c4f4842b09410a5e4998f7f0eb2241c14b896c878b3e5c6698f231f9a17941e282b304d63bf21e2c80911823cc4320929c877b0c347cb8cd31e463f341d682f31e8d0eb60868677103d0c4621e84411bbe10e47e080f51ade03c407b808305d23e5c01e80530f62012467583ad016618741de8fcd09823f1c29b84bb003601948e0831102d63dc42a28cc4877b28ac18685f11ee10eb6024803d12ee24940958311874a42dc3b142e9807a014c0ee8313191202fc07a80f701e2026c6b7804905860c4473782e902d60c147b842e9874a1d8c3a3806b212d0b8e08b8441087a45a46d583f2822f181c08b8deb0fca0ef41748f7b022e37ac30387e522520fcc8cf8e8307ea217c2b28d7902d60b8a174c2e9022e37ac30387e5075a3f7c666885f1fca467c2a283f323fe12641fa8565002612e4281829f00d61282174c1171bd6181c3f2919f1af2058c08b8deb0c0e1f9492c8ed907e60fd442f856505c7004c7f284b7099e3f44027858e82b7152c3a18524822f0ba40b191691f720eb47ef81171d0600bc2a283c5035a056c76c82910fe61fec3d587d9098604b47f484bf0012041c7f289630d0e0ec428b850305c613247e88405089e12620adc0831f720f1c7f485451f72045c741860709321284318815b097e3f920adc5950d0e056c33343c581e60ba61e282e901790e163a6852485d345a47dc81d3035a0f141d68fdf022e3a0c017857b199a181c2a283cd1fd2086c6bc84bf070a3f9434383cf1db20a443f987fb0f561f6417484eb096e1bdc0838f7b02d604b2174cfe9199a) (ReplayFast.packedGroup 6 0x21c261823d011e13047e58c9b192e06d4010810d009e0a9c3db87ad0f66132441188530fae01c46078c2d103a04b47e186ab029a0e0422981690f8d023e611808f0b323eea038c23d0a8a02c47d98fcb00a606d401086d900e201ac2758163194604b44cd87d3093a1eac47040719f9615140588fb30b42013c02986cd06ba1bec3758cad03c201c41b38fbb032a07dc0478eff0f6e22ec48f40b1899e0802043c4c31bc1011608580030e5a4964138801d008a021c0da847d0882130c8868f230b323ee2043c4c31bbd011608580030e5a01d418692590aaa09c4066801d060a0c2c0228087098636e4058837f0bce04546ec897d040e23040d68f310a021474323854503ad02c61d68db8810f1cb4010810d036a130423e84c31e42021c2208f1e810f19dc28080910356021c26486e7096600642b58432810f16841539239010e214c45584328123133c11d40458216000c3968271003a01140da820706fa434c92c8003003a130c048826912d5024692c8075061a155408580030e5a0114048801d04e206d4103837d019a013459082ab04e2000c33b801d019a008408682a30542177c043905681230074001810b04e206d4103837d019a0084182830b100a1f341348977196e2eec04380e301610116085800300ea0c3492c855504e219dc00e830b098625f42cc8dd90bca011445688c5027901162d085a31bae2a446da4003800601d418680e1003a042c04880451bfd0386085830d00ea000c0488271060a0bcc92c80e1149e24dc86940e19e6a28ec94f4091861a000c03a809119a63cd401e801d019a0084138810d1bde3fac13482771e1a3fd40268254812b124405e4091861a01d40018d130921000e13b8091007a409c0018913061a033400180910566124404a80531a1a2d5460f4091800609d4186815b1225000e08580cd04e201d400e830d01d6038c92c80911bc637d42bd82771bfa192452781b91bce000c1c689591b75024613b9259019a03ac186830b012234347f78fcd087a3fa40378d8c8123033403a830d24b2155406f8cd301d6042c138801d0122000c1b5833b05da3ed4618843d1fa902467938f33087a3cbc24c928f18a644240d2833a8007179c1bf864901c203a40758021009e293445b800310121eac0488165024e0a4c40e83d7056221c2085d25902160c1418680751f5e3e6c63a830b0886112421e8fa71baa3e840378e6482170c1400e92590986042c13b8f9682170c1400e80cd0216496416d84c3040a111c7c942059a7e06e410242dba4b201d400e830505b5042e03a83050216374c01e9027060a01d4085801d05b7130c7cc410b84e2007406683050216077c175827724b2373c7cb8f9324b2179c2bc8677004204342608f9505f23e4416d8ef508ca2fd217cc09d0a021a642178f8f089e013c2d0840685d709dc92c85790216179c0ef82710cee00740668021021a0c146e78f9705d63e4416d82691de90bae01e83051f2e014c13a830d0c920bac66b8f8e85d701ac04e845b0172039428a842e85b7024c82b424788b63f820efc4c30039042e00e84c3060a0c3492c8dcf02163c62066c305019a09d492c830d03be0072066c2eb24b200741388275061a0c2c06682471ae6112469382db1a39091e92c84c30e5a19dc0868d4d06fe0eb468e84a9040e35a42808d1f035a091c28e40cda4b209d403a830d061634742cc82b301990bae186807504ea362c00e9259098635c2174c37f040d0b8e01e883485b72c04221843d1b0601bc6be42b3861a042a14bc04f0b5220b2138c27705e60c3403a801d052e49641388f48852f4964179830d05b600741598f47052e11246df4297986a001c14b806f09823d72159c2f3061a001c171872d0af20b6c13a801d0566014c03584c11e8a2a6c324805319a601bc787887f0c1a23044618809203a1ebc4ad8eef1522293479f42e385e60c34003801d060a49642618f3a85b70bcc03a82b305b649647a442db85e60acc92c8f431e8e10e47a08a9b0c8e0bcc18292591e7609d46a9830d000e00740858f0f0bce3cc446087ab09823d1416d90a1013a113c34c881d1e7d0b6e28084391e810ace00e82f3061a09c62618006848f00f4850809d03f602e211dc6e700321a62103c3151859049e1bf8093024d08161b78f8e84032b3c27341ab9f663c740d58dd683af376c0da8f9280eb09d40608591060a0bcc186836b04d201d40eb826306a633b20efcd670986358a0ebcc910921058603c82f882b734a4248407584ee164418282f30b72104406080a3124245d410083a080e3140452d8478803b01d45ab830b04ea00740388e71061a2e640358075007a018c1ac8371097a3a4455c84d302c101d6186830b00c6007413b80711d2a15cc13a8d3b1732368c00f80e300ea01ac2a2925911ae06e473e804f05ca232c3de86410f564a5c24e40758cd203fc6d3891880e3164413a824707ee0dac13b8071018209343ba87670ede077c4da407184ee0c3418580df092205fc04a805316ba2e445aa8ac8803b056c224830b003a056c03884431b3901c618582f3003a36440ad83f100e20c3403180750e5a075c6c785e706fe04544be883b076a15142808ba683af0c2c00e815b07e201c418680550a0225f20adc15b0616007492c8d9682b74964185815b088e39aa0adc30b04ee)) (q (ReplayFast.packedGroup 6 0x7b603881ec83cb01c445f41e380e220820f0c0710ef5077e038872e83af01c43b941cf80e2094a0e3c0711fb506d60388764835701c438941a780e21c020d2c071205505d60388174832b01c42f4418b80e2062a0bec0710b6905a603888e482cb01c423f415b80e2427a0a6c07105b9051e038820c827b269c48982cb13e504b610189c680a30144730412780e21dda08bc07105790456108844a821b01c465a8382819b32bc31582d70d2e0332085c071044a2ca2043c2171142237431288a5113a14a43c3834f0c3e1ad40a28979072a489480c8087027e168c2e18705132904260388b3481d305fc05e40cd8642000c18e40b1a3fe018a028c0511cc6033472e80b1088e3652066c0511cc619240288e63019a396c05884411b2902c605891691cad03360748d2d019a381c0588e570b26071c72c40e98162467c72b40cd821202c60288e63022e033469680b104d6381c0748e610162033469680511cc619241c98e590b76095c08a40e9819a34b413980b19c36014473180e91cc2168c0858e590162381c148843d0fe61fd472d8809203a1ebc4ad8ad71c4e48ec72e40b180a2398c0748e610c92386c2bd80b11c4e078c45b8809203a256a058c0b100a2398c2248cd31b29042e0288e630c92015c07082f5055a22dc71387ab117210f4227810a81d30334696827b01d1042e8208e5a81d3386c0668d2d01d2381c14887f3203a042c0868e0705221fcc72c80570b5240744168e2700a2049c731410d819a34b470d80e91c0e0a443f9901d0216014473181730c9604341568e27024f2e2c08ac43d1cb5043673d85af1c8a2dec0588051039e0d32085ce1b055646fc27b8c331cb103a606682791a5903360668e0701620144731843d0892396c6188d94819b014473184431cba03340288e630886397414887fb0f861fcc3d5843d1cb6012401280510a8a06e40728e59089e013c674840502c6132434884ee819b4a3c058c0710106037c0288e63009203a4696810b019a381c0588e57087a112472d8d95013a00f43d888f519d6187480a810d1cc2000c722816f0eee149a086c02500a2398c2bd86490e4e2b7472c89871c3502c60748d2d019a02c2074c079011601fc08680e91cb904360288e6301ea365422483f51cad033606f806d019a042e03880511cc6397407f88450dbe10e42218e5b1cae2f2427d8420819b0144731857d019a396402788ea819b014473180cd1cae164c72d844122d23652066c0511cc610f40dc8e5a8163496470340ad809239dc89d833a80a301440588d2d153e4b0406680ad01d3329473040cd80a202c46968dcb04f2424470380cd0dc9014608c807100a2012430787950c2202c46968dcb00f2318433680e90dca2b0c0858ee50a61042e03880e508be2d3c0be40e980e200cc55c80bd0366088428c80e480a301c40588d2d00a2381c01b80e90c321ec403c83b7017503a60288e070b2202c46968dcb06aa1b92070c65305e901460588d2d1b96395c02880cd1b2a1b9422285f7109a3972066c071016234b40458dcb1cae00cc13981cd1c36389c14882ad0fe6202480e88d309ee396c72c92ab08ce0e1a028c0b11a5a398402886410ca2223c34680ad9cba4a740588d2d1b961b9438780ad00c5014673080b11a5a372c72b83931cb201446ca86e5088a06e472e405180e202c46968dcb1cc2395c01880cd1cba10dc0288e5b0b3617dc9558da905e103360388545093203d427f8463169e086a058c1bf0162164406681bb000630a419d40cd9cae365437284450bee397447b86170372126473086411cb2113c1c640b19cae381c14887fb0f8602c46ca86e501c611141728e5d03723962058c07100da033472e80eb122605dc05840cd80e211dc03681770a8a02c40f480bd0cbe45fc14383491ce902c6038804900f24b0430c820b0e763262056c0711cae1b9425e82e11cbd0256090804a81271d3c7bf408f96ea2bba043c3d7116501d603e8081034d01c61ef83d90675014e3439234800b15148ff849908c2001427384e90c8a1bcc37786f703ca057492285610ace051c3334005893211840dc8545099e135c26a840d00a629dc00284f10de601c427d882109421ce428d841b0b1a3ada038c76f19a21672002c5450372133c24c846109aa014c53b840f08c647fc04184a117e61dbc5ef859d0e921d34038815d061e3254055800504ee3212038c76701064a6464380ab0ce60012029c1ff09fd01363b885450932118465e4045899e0ec200ec0490349000e13b8071003a000c261804d035a014c022830d0129013600e800304e2042c026808712ee01d4038801d000613042618f2100a6011401e830d011e080c2488ab8811f01140e981c900e2007400184c300a63034056853709a612d428a837309d5021e39682e880eb0acc022407196ae0112026c045007a409c02681df0005013603a830d0aaa01141388003003a0c2c7e58087185a208c11e8071003a03340108271021a01d43db804d009e3bfc5488fb280e30c2c1868075047a000c00e8271010e30b44118859019a01c47d985a1103a26542ef8423247a3eea038c07501223eec0498070810f042c138807506fe01c61598f24808b01d4022801d04ea09c4066810b0006496418684c3010e043418282f3061608f40478fb30122133c0388de8811f) (q (ReplayFast.packedGroup 6 0x14a469840d5992603062c2865f168a047437492c1099a0592050c007014203040df8ac0818317dc06a8745097a03045528a9f0a02069c318842c81ab2a9c060c4c3097a00e41418aa4814315140508619009214a4250817f2276477416c40a18a5202844f840a58d3a28440608f2a814314bc24789ea811b14bc295852913f6123c504405787322bca01bc1af045a141c33785030b76097a013c057003e009c30c91a50106023402480372276190c5b991dd02c1023602b808d000e007c01380f101ee2a7c30c80830a52028432183c90a3228cc16c40a1898612f45c687450092031412a408da34a2b0402b8083000e12f42618aa51a2200e202bc0270c3202f401bc52b0a520b3a013c02700f2007c294803701ca442405e819b0a7500de013848f00f2001c297852b0a5a02f44fd89f90a2e137c4324027863a007c03c852f0a5201244fe9109061214ea00fc17f0a52007c0138a0f122e0b3407486190792278a013cd6101d1007e024852f0a5227ac4f8848f0f420c9a003c52b0a52009c68a8007169a007c074887313e1007e0038b4d004e34548d28ca11546007c3208037160614bc32f8d0f071a330404f857518420bb402b8c4306762f6460082690eb1007e55180271a2a001c5a6801f03d21864024913b23ba0cea02bcaa3004e34540038b4d234a328401b8b030b06091c1488cc10fe60bec428867519b5007e0bf81e8800f015c66d80271a2a2a8c00380a11981003607288970a96082a003c0a517b2015c66d80371606007c0138d15009e0d3442d80e71842023400680d51a06043c089806305fe001a073c5910bee05fc0258af70c35029602b8cdb006e2c0c0528ca10b06035468184bf062200dc58180271a2a2a8c477814908b6300400a90d9066a343a06ac0271a2a0b8455140a5804e06fc68a4057804e345421f81bf194100de0738aa3004e345402b80d51a1e029466d8dcb194200dc5ec803106da308433a927110c5039e5a680271a2a029466d8dcb087e328206ac5af0116197c0b984a109be3ba2052c057004e345455180a18292116c05080a501cd00de02b805f1546009c68a803701aa336c2fb814908b638dc05080e78476039202bccc100ae2f6406a8cdb04d614bc2968c01094a257461040d5804e34545518dcb1942000c01b852d0a5210fc5a6809f01ea33d416e80bd037630a40aa81110576277a02bccc1004e34546e58ca10a5e14b406a8d0f04e6300402b85a90816039c42d40d59982009c68a8aa31b9632847c6885510c2035466d843f0cea2d341b68c2081ab009c68a8aa31b963284295852d0a5206a424c854505c2117422f8a791502340c10680d5097e13c4031803502650c461238cc0804f0cdc551833919b6116c1a38bd90c0e14bc294802716061efc13c8d0f14de19241888a70804f2a8c19b833919b6164c650835715460cdc19c8cdb0b2632841a3802717b10ce61a38bd9087a0d4a19bccc106722c0c1aa922719420cdc1abc44916990d561a38bd906aa1eac45b835686ab14b41aa433786720cdc5814355a0fa3e34600826d1a1d0ce61a38bd906aa2d3401e835d087a336c19c913486bb0d545a6852f0a5a013c20287ab116e328489383579126343a1aac34717b211241a9d25919410d36297852d1f0d0d1e551834d194210f466d83470afa091c0dc8cc0869b3e941a690c91a1d0d361a38aa30a5e49843f987ab103a1104660859319b50d1e5818347169a467c2248ca0868f0cdc8b48ca0867f03d40d94337954603d421e8cdb013a3fc419b4247806214bc296804f04822c1c2024027954600f404e83390172037c07b833f1982116c12385090ace086c013861d08310cfe012852f0a5a013c202885b0f8a01ca19ccaa303b20cde031806f1fad097e33d825e86431cec308860f0c62051c0d786b909cd094e19e833702b908861bf80008017013c00541a58116362411041a1834208940aa81a50562118c0de4157834204441128379197a105c23381a48223151428a811102f608940418315063a14640888081026e01f430c854702f6042c0fe919f09c2139419085670ad60ad412980a102ae006a190c619067e0ad2088c515063a04dc27080831cee1e941dd836102210c763d08304862b00cc08443118f42199a085c08100fa042a185c46300be042a182c049064d09c61388c108477154411d42fd8a3e0adc2b690c70c09085602482c31ab5084e4bb821504262442038c071078101be038806e85c301c4170422d80e208b214fc071053d0be60388e0e85e701c45ad42f180e20bc2115c07104550476038811c84cb01c4132407780e201da0e1c07103850bae038848c85d301c41cd417780e205da11bc071046d08c6038823080d701c4035423f80e208fa126c0710499097e038825e85cb01c41b442dd80e22ae216dc0710ea907ae03881ea859701c434540c580e2031215ec07109110ace0388364838b01c40e242b180e22512153c07117f10a8e0388be8854301c4606429380e20e7213bc07111b109d60388a1a84e301c47ee425780e217f212ac071198d094e03885fa847b01c44df41af80e206ba11dc071171d08860388d86843701c4675421180e2319a106c071169d082e03886c6840f01c4678420580e22fca100c071176d07fe0388c60805701c4015402780e2009a0fbc07110b9) (ReplayFast.packedGroup 6 0x28d42ab824506022ed2016c04d0226028400c8047184e043c297852d02c6020c0b28bb501aa00b412282430fe606b43d5885110f6005451a91cf0ab62b84027840a81ab2b042be857701aa326a0b2c3010001011e02680011582006408980a1008e31940878681014e220c43e88250ffa214c16f837d06fe302c4098c9b023a020c6698bb5005a31a208ecac10a8a0064000852d022e2b8491c8c930de613c208bc0f519e9044e026801900ee2b02050c01908de0002026c4bf09460134053888310fa1ff44298116809b0ff400c80a1069a216c3fe804d023a044c01e926116a5044e01c854507fa0064089816510ee056424c4165807215141a687ab0b4222dc00085250e922f945cd415982a2074c0de82b1013a1872089c1130071047600c811d0001052e0b28000809b0064000804d023b01dc0b2404d800214ac2948039172608fc2c386f30a8a126439c8743009a11c45408151035d02860ac811d0fe61eac7c680a0823b05641fe8019000214a408b87ab116e052c2ba85a1023a00e407a8545008e4a3c1a08cf508e219045b483eb0cf628dc2e2416586062ada0acc019157e01dc565414b8002052c050c01902b200e45c98037067e02820acc00102b20c0c61b415980320004379808b0455052e565830315b10476000831706060a445d641179f1a03a400c8001022e04743798273011608ac5ac411d80322e4c55e8bfb01ea1fb208bc34d159602fc0008abf006e0c5c57e8ad1006231a2073cabb04e62af201bc0e70001006600c8545006d039e379865f04ca0472046c4d1028d00de000808d0e92146c000808d0b1a056400c8471167e19840f286310296045c01b408d90ee023407383f102ca10fc2248cd5173614041ff415981ca0062046c01902b203940ac808d00020594073843f089233543a484ff0a4a062c00c84710b1a004c20d840d0379062e295852902b22a020b9c55f086105a62c687410cc2184a046c0190a8a00640b4845f107a084422e808c82d3006407281598a8a0062089c52d0a52151453c401982ca039c0b48019154a0564000803906062adc073852b0a5a044c34084ad11061ff418b8291156505660b280e702b205a62248aaa82b30564552801981ce00040b28019087e2aa200cc5f7253600644634159897e039a0a5c7490cba195c37982da822f17d43a481e30d5d003622d805f0019039e073800123fe2b02079c317000102fe7c6834d15f1029e340811314690236000852b0a522a04278850703c501c68ff800080b713443a1827680271514343874903d61c34752865903c5001e00280018a5e001c000801300e2016c58492592192467c5878b41158a49843f987ab103a2cb41fa83f3001e158420b84c1099e2cea038d1690025016e894801280af016c02c81c0804f2cac5c94015813a026c0464013800e009c0538c9b00ae00540ee8c650e5a004c2a2852b0a52282428b8a12802b029c009805700ee2dcc2a28007004e326c2bc8015001e00f45da85250e4a01c43f987f710a223142608c8b00de31fc2f28675181618343208649192648cc24c84a1143e1c1c52140719136001a00ac05701e6004c2a2851d0a4a1c5402b8071017e00540a580bd0a5a14a407b816909a6280a05fc0bf00ad01c600980570a8a009c6298070814f015c00980a700ef00ec0ec8077022d029e0538056820b00cc07a80af99ea05ec16e40a7800e12f400980a7098601bc5c640a7800e009c26180a1973610f45c0402f804a00bc565405780022c9c02b8b090986001a02bc001004e2d1c00980a7167615140508501172e015a053c4bd000d028621e8b3280af000459180130a5614a4280859910160a0c52d8b19073e2c740d3837f0a962942009c001000e2ac402b8aa500262b04261822f0071015e25e91691581004e00091691561000600080271556004c55284411552008c2248ac08027112442f8ac08003001c05780130142151407281050002322c2608b73015e15140728001004e015c0dc845f08ba20f4108927d09e212ac03884dd02b205cc05382bc82e7076c632867b0a52302c509852b0a521e4c28b83c303ae088452840018a8a14ac29480570a02202c2cc845f0a36147400084551816073c52881d506fe3192082c449015d03a6297852d135101a603481831796070c3ad40a18a8a02bc392852d0a52126428d80a10a021174283842714061c942a285250a36126429481a103160412050c013015e015e220844918fd004e00380af00ae128c92c912907e6432401183f5233e159400984b7099e02840b980e88143110405041738a5e226c22087f3199e329c4718aea80af02bc0039259225214b40b984c1178e432444d83f5233e33dc22087f300ae33243d58593247232ca0b9c85f171903a62208b80815f009c0578c9b004e49645e9852f07e643241fa919f10be1594684801315fa33f425b9261099e1fcc4718cba815f009c003843f097a335467e80a58a5614a42a28501150102865df8023178d0236605867518fd009e0df80a11582023432f8026811b06fc05080e91581009e0df80a11582001c0138b2702921514296852900f202340578a030a2e029450940a1814210fc0b940e98a8a128404180e882e7009c0b2c0e7156105862a281830b9a299a0a4c6610e8a1862074c4ab047902860508aa901cf)))) (q (q (ReplayFast.packedGroup 6 0x2400f83c91ab614643ca83cb00320124193832101c900860ba824e803f002401083cb003d0086024802107960cc41e48027064600a40ec81370f261d148d7852703a100a6191831b1dd604ec0e2817d058a0b0c0328259057d009e010800900520f2c92c8027049237a462081b1058500a63ca8633064d009e01e8cfb0376334c88983750585008628b8af722121f2200fc51921a203940b880199d6a266a009cec902a600cc16e40098012004c05a80b301e20a8430e808324f9004e113851909ea004c0ed80090a32022c00c87450e92058200cc08309e200561b98c248027089c28c84f500fe01ec1e582f68013004c11380090202032c06880830a32145c21780491bd212ac0f04013801203fc03f83f48013002406780b5240e004c91f82e708a9004e1e4807901590026113810300f602cc05a815b01061464274400791fe087400388a10a7d001e00386b5069e05143c487df105223748f68333072a01b412585bf063d001e488834f028a213c77d813f074e2284094882911ba0332000c0010032004c004800700ba009a003c009000e004c00480010b0e16bc37985dd023236a400c8a7d15560c14024843d0a8e1e542af84f109ce2aa47f08875013a17341788a97052500260048019002626ac8938c7900021bcc2c38077047e2de401084bf1965004e00480190002004c00a921518f100560048013135600640008077008d004e0038abd002601c4560802f156615dc00a8ab5003200040168aa500a6011401c810702d600a412180df003d00b625f803902960a4444080a6802b00540388027800e2b0200ac001000e1bdc00a8039097e2a9434380910e1a2aa421e8aaa802b0c3c0004013802a004c01b8001005a01340138aa50dee063426784ec809b00b400c8033001200044d58cb301ea1bdc0c6808509e213b402c85510a9e0124062402d8012006401689ab031a045a016c001004e0c3c25f8038804f006407a8027030e05e40d5802c8027004c01bcabf0012001c5734013803200cc00a802f0012000400989ab00be00dc01c84bf154a49ac26780450d9e047c09180b708ce071c1068084806f00640c1929901de02cc0b340138012006401b801316f24ad40c18057032d004e0048015006e006400084bf19660cfc0094037806e006200ac02f00120064000804d245e2b0463c8bb500be005495a886316e61ff456d8c92809b0064000921515c100be004804d005e2b040038c78809b002400080f3009a26ac01c84bf154a1a1c267927b155210f40bb8aaa809b00040048019000e011e5bc84bf196601bc009c013194e10f465d403f8bee25a46f7403781ea0094016402f8002006401e9022805b03d4013803300590056560801901ea009c0198015005b053c8e7811106160392013c05f1311008600086870a8a126439c8743007e139a00fc1ad196100260168071004200640048c8b004e332421e8cfd003e00dc60b8cf70cea40b47c64027803200240108027178e01c46458583048e2bcc19f802c804f0084004802d07fa006401e80271992151400c852f0a5614b42949135141227f40ac8a02804f008400480711916000421e817719f900260388009005a009c570834d10b61eec42a8861005e326c3d588b700021a1c29685291126324c2c3823f0a8a126439c874314f200fe265808c805f01c400086870032007c60582970cea2f9c63f8ad30bee1c3c28681690a3d009e0168105003100260168019020a0022012c09701320bca004c02f0002002405f8af910b61f143fe8025052231641868bce80130004004802f004e49b4016852b0a5200fc278847115020a5404184d10e2a12843318146807f1514016402780021bdc3798c59017e2be442d87c5004b013c012801900e62b3406f8026805f00bc7c687ab116e168400480010d0e00b41fe8019006600fa017c04d005e3e3442d87fd000200b400c926100de004c5df843d17a500be7c6885b10821f142ba85bf0012000400c852d06260c3418b8301008e00bc026804f00b62da40288b630fde1b340398ce924da037c1a8872519a60ecc1bf8b5e80b73e3442d87c5000200b400c8acd00de004c626843d18b90136000802d003201bc0098aeb087a2bf2023c019007a3e343d588b70b4200240008687005a0ff401fc0f505ea433432086cd0942126c9368519099623e405c4009805a00247c6902d007d002600085870b1a0064684806f001100fe00085950b1a00b47c6885b0ffa011c5e9804d007e3352026c0190cea307404d926118d62bf2023cf8d10b61ff40008595087a00fc1488bbe807f0294016c071004200640008ac1154a00b42b1858d155610f491e8aa8805b011c55f803f0f5622dc0108aa500e22b040268abd0b42433436680010d0e49b4016870d155500b60008687003210f4016404d80020064379808b24da0994555843d03662aa2023c00100422a940388ac107fa00642958529008e2af4379926d04ca2aac21e8aa9013a1ce43a18501036a2a04104842e808f01c4560834d0f5622dc42d87fd0f8a009400085a119d243340b186cd24c213b42788ab306260c342a690bd0a4e2ad201fc0e91f1a039a016caa9013a140402d927a80430064010803f20460002010c04d1582006400081130142043c0238c27005a045c08e8ae110b6215c01087fd0f6a) (ReplayFast.packedGroup 6 0x26e416689c4806f00244d0403186d605ba00fc0190066007c3a2874900621514250808314cd00c60df80310066007c3a28749007a299c0418485006d00f60198a9f0e92144c01e856f017a33fc04184b914d900f63a790bd0a2617dc8498ac300aa0caa018c01f0e8a1d2405580311e5600640258083037e00f427885490ab217dc4a68100807b1d243a2801f0032012c041854514cd00c600c803d007e007c3a287490062299a01fc163012900f600c8143009500de05e8dc88067183c00f861101260cec4a581710931007e3a2873b032a161400f81270cae1332018c74f217a14640198031017a012c6e18c0707b639da019c1bf0a321d2428984df0f262bbc0af854509ca152415382cb0d82190c2b740318e921cec03c8a9f011e049a013c0331635008e2c287c0803f00242ee400d8e3e049a005cd011279001600580051ca5002e00581bf1c8d002e0058e4d000a394c006865f0046364c21f90911c950036728800d000a394c0118d93087e392c2fb87cb001639340028e5307e20b84360400d8046364c0028e53001a34ac0058e4d0c82038c21f8c7d003d008e01180051ca6003414380051ca6002c0608e4c80470014729809f1c8a002c726800d07e200f42c881bb039a1ec40248149185238940ff87690746008c70c828502ba0ab423489a5003207e2011c7690f62008c07b821b067a081a011c76903e20b746ad8253056d007e72481b91c95002e0058d93004645a4723400b801634ac00680268017008c723800b24b23812005c0231c8e002c2c080b08017007c72880231c8e002c21d8e491c9607b4013c4471ca5007e0118e470b7e007a011c023088a364a011c023004e394a011c64d0045009e1f884371c9617dc91e8bff0d81008e0118e050062160c2218e53001a34ac07580450481008e2228d93007a110c21b8e531c96164401f400d809200342c2808b04e600240d882c1027900366e58e471ca200347268497004500367288dcb1c8e0134320802704d6386401b8d93087e392c4ae800d1c4a392415680e0804f394402680790c82372c7238e0504fe0e4c72488ef1c9610fc0138d92809b372c72386190552364c21f8e4b0bee185c2c88e1e8047111421b8d930366392a00fc06d07a1001601180630162391c224843d0886364c7258e4d013a23d4629800503c6151419f8e491a56007c72886070c9206441c68d55089e05ca00fc009003d008e34b804d10be393c0118e4b088245a46c9404d9c8e1b04224843d0886364c725806f1c99011e1d58d0080570d2423d802b0a4e0024063834908f60cea015c02b069200242b2856b0ad231da015c047005600641474047801200ac1a480fd0cb2043435e927c807315142ce402b80120d24704402982fe44ea012c0090501006e003890c8013009486483970036175c2ed81190ba2013400480e500521e54182402981ca29f403c8be109e2058c27385250a3613fc1128205005604b428084af24da06dc6b5818f0afe0184609855c801301342ed84e70bae04642e88631008e198c01c8147035e135401481510012146a026c5d70ba219bc745851a808f18c427384f114fa3a7482788750f2a149428d8157099e140451240458fee206416982d505560ae200dc119008a29f4139827b0bb601e400d864b0bc20d142778203009d006e03c802704f6013400d82790646011c2ed827b009a1d6408c8527008a499c6e6404d80f2011c08c804514fa09cc13d85db009a4a6403480591b6213bc027d09d145101360238045003609cc13d82790bb604642e88a7d00f2012418287a30f4213bc70682c1237e41240b6812c808f489c022827b02f6062490f80810232176c03c810903de3732022c27b0bb6011419d82730a8a0a92022c8a7243e13c201cc4e709a2069c0fb8ea5028d00de03c8026805f24d44fa89bb17ee27c2016c9cd22aa27da014c0e502a21472013c033015d006e00d80258f421514182401b8ba209e4139827b0de6161c27384f102aa02046e2801b158e0124151926d0ec232f44a98c390a4a072c59b82748037006c2e886f30b0e1e540fb82310d0e264c65e401b8de61d843b882a318e604643a681250e861ce419384990a8a006c14f401f8de616ac1f68905046d006e3688e8b1336161c86482e906e2007c0128dc502ba0c6403e808100ea0b9c00d86a70419009600f86d10f2a3a2c0a38535133615142e384d10b0e00641b886a5032a09cc033830321e62f6c87b8a76803f1b443ca8e8b028e14d44cd85450b8e1364364858705d21a940ca8025003e04e40988181004e06dc17581df04b617b2013c60319c620f4103401f8da214d4745899b0f2a051c2a285c70d920dc400f40258da21e5474581470a6a266c2a285c70d920dc46e2801f8632075c3ca86d1026200645ea8079042614d42ea85bf028e151427383710d920c64173889e803300643a48008800300048d94013800222ba004c0190d5210a409b800900321d340f98cb702160dc45c3400980321ce43a1801f0b0e065400481250d521772004c009165608941b8801300321d0c39c801f032a161c0e48cfb004a1a2467382ef0ada203414d803305c9009662f8018803f0dc400f803307dd007e0048b2b044a004c00c898b0e721d0c40680bb013a007c2ca86a505fa0094142401f801202ec01282868033)) (q (ReplayFast.packedGroup 6 0x28ac009813d090a27c44fb8977237e442400c8289146247ec41c801b1399004e43c915b06ee45b43cc801312a20ee44bb813d090a27c44fb89cd144e4422009d15b0f321df48b6887906f60ee409e89f313d627c448989f713ea27341af86230a820f4c3848013137500864fb883913990066125813d04b200ba009c6b500250046018800e801b087c1118916800f098c008800d06d6001a008c01900221614126401180321634035817f0021006659f80190362004403540198c321e5c96080a9099a051c3758b450499005e125832e802b030c1928cb6802309bc1b58c190675003e002833a801b0dac0bf80ac8007000c007800300121fb413f40038c32000c00c8d5b001a0054625825d0022005c209824c802f1d2457140159ab6012400685f90c2e2a7c57a86ad018e09340118017057d00466ad8049001a04c41b8871d0d6e47042fc825b0bda028c01040039ab601240068591000604c40d886b6800716440d8804900060c5c0208b2b002200946ad82150d6e310408d81a3003e0052012c0111656012417f8003062e0104623803306760b0c35b8c41023600563478a2f18d90046024859105fe000c18b80110bee00546ad8c4b0c2a46b412e82010a4d00562fb80490b220024524852714e6098430d40119656164417f8003062e010400a802b0012004430785f5207a1a3c01280c718b60ca43f5891b1b661b5a012c02b0082149c064890f007100560248003062e010400a8d5b042a312c884825b235a1adc0fe80d304da097401485270236068c1a58c1b0a221054099890080230d0c5248526801f00241434007800e356a006c00d030a009c1a480250022003c09483591d420dcc4bb80350b7e00244af8015005201346549051022900d60068373001e00447508307030a009c1a480250092010401a81290502092c01d8233007a1e543d085c0807700341b98359004e00944af803b005100f6109897706e60d641a4804904661e543d0849515160114145832d139100ee0128011001e04a42f68ea1002a084c1ad4027801a00d4187806a801b00d401d8027001a151407f400d804e00d4020828704fa16c400480250092010c01d80111ab600f42ec800d024e44243418435056900f601a8041050e0024012827d1ab60964014824b0b7e257c02688e702720052013c03500820a1c13e8027027213c2013c5b100921764093866f2132146a012c025026a456c8b687990a49009601288cd0b9e0d8a012c03500820dac143827d0b620124008800f04ce23348fd81f5001a0b0a00dc3b90471004e009889c801727d401e80090c820d2400282ab00920dac1ac8003046603743be801b074e009c012800a804f270c68089b8804b24243c189e305a2012c5fb8c2b1029006e4f88359007a006c824824b004a2fdc4dd4025849600f41ac8045125d006e01e80490012001411987950ebe0dac1ac834901b6009c01f80250035009e0fe824b0c5e0e8c5298027009e270c4e989e2809f2fdc4dc89b707561c0a013ca191425009601e804900120014119879500060d64012806d007e009c4e491e11285009e002803d007e000c012806d01ae080c0fa80c30092002411987950ebe0dac06e8359009e009c6a491e1114626e43e783af075603b44bb89b701562522013c75f125624c44a480272009013e002803d007e000c012806d06b20dac1a4804b0017002c499404ba3c21c0c4dc403f86b2270c025893c807b0dac003c005000e0dcc4af4007809a0014550834906e20d6400180dd002a00a4003803d074e24244f2848b0caa25e443688a1049601b446e82810b7e0e5201ec005007e066412591bf200100a601e890c802b342c49f4005809221bc481824b000a18dc041804912060054137806b0d2e0014027801912ee014403c8e9f126a27d40268bd6802b0014027801912ee01440248903049621bc0418d6d0a4e24d44fa814523ea20ac3f08250800b0124014886f009e00149018083058e015473a83a70029001602780190092240c12e825b2276033c4378029010608d4029893500fe0be400240538032240c12e913b00b2014c0354059a27608d46c482e317520034143405384ae1a82027c38f009221bc481824b009e18dc0298121009e01440248903049621bc041807903f627d44f989f7111a27ac8fa89671056145420e89ee80a7013c090804910de1004481825b049644ec0678029010601e4045807f04de27cc4ed89f7111a18dc70583a70756259c11a80f5139a0bdc14c8052809f013c090400d801a472c093405792ce39d202ac0791a2d013e90180491206097412d913b019e21bc041804f06e60154113813b05663a84164918904e20a740d2810109be01b435184771e561df41638ea880ab0124067913b1206096c02780830c76014c11a852480a70534164900f01f5013e90180491206097412d913b10de00a4041800500a625dc09582c7009d014e02488fb0a8a033c481825b04e22502002d203010601e4135808b00fe09bc4f982c7000a382c09580f901ea467c4bb82f707223052028c04910de26ea00ac6a907ba0052027c373000901363c5878713c9012e1b580490006002401282330f421e5429d904903ea080c02583151881012e4f18a8b12110116024800904661e844f8807906e2000c1a48007126a00fe4ec8198807b) (q (ReplayFast.packedGroup 4 0x1e44f98d4b0ec20e9c10b8087113a26ec1dc89cd0e12001c0c982af0001000e00180131ced001e4d984fc8007004c19d80090006001c1b883730cd200dc23b800a80070024009833b018e18cc0018d55011207bc00f400380260cec00480030a8a0a32001c00900260cec06386330006276c489896713e225dc4fb8785001a121c0f38d01003a01b416380e51afe0364142400d801219a434884770035000e00c820f033e0efc00480130676031c4ed891313e227dc3c2800d090e45e44508829002e0a3c2288287000601b4191801512f5005e4dd833b0c66002440886690d22401407281ef13ea0b5c00b91be8033008400c80130676008c07291bf04b6036c4ed89f113ee273442383ab033a3404097802a8047008400480130676031c70989db03de27c44fb804713990086009833b08ee008200cc0130676006400e8021a37637ea00ec00900260cec70980c70035006600480130676031c23b8019003707bc02b401980260cec4c7860713b627c44fb888b1399004e0098009003a001c23d821912ee004c004801d000e42743d1830508ee38bc489802d13e1004e0098e9f13e1004e00d80190a724004009813d126a27d4005835f0281006e00c8539200247ec114879f03ea012409e8977058638bc2638289004100661b5909d1c5e) (ReplayFast.packedGroup 1 0x60044001800f000228ac4bb40018006020c49a836b213a27c410e8005134e3b844fa8d6d13ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34818 : (runProg 6 (evenMask 217) (s34818,get4 s34818 0) p34818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h84 h86 h88 h90 h100 h102 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4273 u22 22) u36 36) u86 86) u100 100)
  have u81 := (R (R (R (R Z4274 u22 22) u36 36) u86 86) u100 100)
  have u33 := (R (R (R (R Z4275 u22 22) u36 36) u86 86) u100 100)
  have u97 := (R (R (R (R Z4276 u22 22) u36 36) u86 86) u100 100)
  have u38 := (R (R (R (R (R Z5373 u22 22) u36 36) u86 86) u100 100) u102 102)
  have u42 := (R (R (R (R (R Z5375 u22 22) u36 36) u86 86) u100 100) u106 106)
  have good : Claims4 f s34818 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),(R (R Z5396 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1783,Z6291,Z1783,Z1783⟩,⟨(R u113 Z2744 113),Z7037,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3704,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1019 84) u88 88),(R (R Z5779 u36 36) u100 100),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z2039,Z6540,Z2039,Z2039⟩,⟨(R u49 Z2932 49),Z7145,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z403 u88 88),Z4740,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1323 90),Z6026,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u110 Z2326 110),Z6670,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3124,Z7361,Z3124,Z3124⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z5086 u22 22) u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1453,Z6139,Z1453,Z1453⟩,⟨(R u49 Z2550 49),Z6867,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3266 63),Z7670,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),Z5460,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1875 38),Z6347,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u63 Z2808 63),Z7066,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3760,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5861,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6567,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2992,Z7217,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z449 65),Z4855,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1339 90),Z6058,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u110 (R Z2398 u102 102) 110),Z6723,(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨(R u127 Z3166 127),Z7447,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5314 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1496,Z6167,Z1496,Z1496⟩,⟨(R u49 Z2597 49),Z6898,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3298 127),Z7711,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3604,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),(R (R Z5653 u36 36) u100 100),(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨(R u38 Z1934 38),Z6448,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2859,Z7105,Z2859,Z2859⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3810,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1177 u88 88),Z5947,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2146 42),Z6599,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3056 127),Z7245,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4950 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1389,Z6091,Z1389,Z1389⟩,⟨(R Z2478 u46 46),Z6751,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3214,Z7589,Z3214,Z3214⟩⟩,⟨⟨Z702,(R (R Z5347 u22 22) u86 86),Z702,Z702⟩,⟨(R u90 Z1533 90),Z6206,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2652,Z6970,Z2652,Z2652⟩,⟨Z3355,Z7751,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z952 84),Z5726,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2009,Z6492,Z2009,Z2009⟩,⟨Z2899,Z7125,Z2899,Z2899⟩⟩,⟨⟨(R u24 Z359 24),Z3863,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u90 Z1262 90),Z5991,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2275 108),Z6631,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3097 u44 44),Z7276,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z562,Z5030,Z562,Z562⟩,⟨Z1426,Z6118,Z1426,Z1426⟩,⟨(R u113 Z2525 113),Z6827,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),Z7631,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5368 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1606,Z6246,Z1606,Z1606⟩,⟨(R u49 Z2701 49),Z6999,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3437,Z7801,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z754 79),(R (R Z5408 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6310,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u38 Z2756 38),Z7043,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1023,(R (R Z5783 u36 36) u100 100),Z1023,Z1023⟩,⟨(R u38 Z2046 38),Z6546,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2947 113),Z7155,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4752 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1327 90),Z6031,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u110 Z2330 110),Z6703,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3128 63),Z7381,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z5128 u36 36) u100 100),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1464,Z6144,Z1464,Z1464⟩,⟨(R u113 Z2570 113),Z6882,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3270 63),Z7685,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z787 79),Z5597,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1912,Z6412,Z1912,Z1912⟩,⟨(R u63 Z2824 63),Z7072,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z244,Z3764,Z244,Z244⟩,⟨(R Z1075 u81 81),Z5879,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u42 Z2089 42),Z6572,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u90 Z3004 90),Z7225,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z459,(R (R Z4865 u36 36) u100 100),Z459,Z459⟩,⟨Z1345,Z6064,Z1345,Z1345⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6731,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3184,Z7458,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5319 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,Z6174,Z1503,Z1503⟩,⟨(R u49 Z2610 49),Z6906,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3317,Z7722,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 (R u84 Z905 84) 90),Z5661,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u38 Z1943 38),Z6458,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u24 Z2872 24),Z7109,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z320 15),Z3828,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1191 24),Z5958,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2189,Z6607,Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z7251,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4979,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1394,Z6096,Z1394,Z1394⟩,⟨(R u110 (R u108 Z2493 108) 110),Z6763,(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,⟨(R u110 Z3220 110),Z7595,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z5351 u22 22) u86 86),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1542,Z6212,Z1542,Z1542⟩,⟨(R (R Z2670 u20 20) u36 36),Z6975,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3372,Z7757,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z998 84),Z5751,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2019,Z6498,Z2019,Z2019⟩,⟨(R Z2908 u88 88),Z7129,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u24 Z370 24),Z3873,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u90 Z1268 90),Z5998,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 (R (R Z2290 u100 100) u106 106) 108),Z6646,(R u108 (R (R Z2290 u100 100) u106 106) 108),(R u108 (R (R Z2290 u100 100) u106 106) 108)⟩,⟨(R u108 Z3105 108),Z7290,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z576,Z5044,Z576,Z576⟩,⟨Z1430,Z6123,Z1430,Z1430⟩,⟨(R u113 Z2531 113),Z6840,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),Z7642,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5372 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1654 u88 88),Z6256,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2712 49),Z7009,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3458,Z7816,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),(R (R Z5413 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6318,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2790,Z7047,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z211 1),Z3722,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1044 u17 17) u22 22),Z5824,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2065,Z6558,Z2065,Z2065⟩,⟨(R u113 Z2956 113),Z7161,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4788 u22 22) u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1331 90),Z6036,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2347,Z6708,Z2347,Z2347⟩,⟨(R u127 Z3151 127),Z7422,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,(R (R Z5151 u36 36) u100 100),Z618,Z618⟩,⟨Z1478,Z6158,Z1478,Z1478⟩,⟨(R u113 Z2574 113),Z6888,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3274 63),Z7689,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z791 79),(R (R Z5609 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6423,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u127 Z2840 127),Z7081,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3771,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u24 Z1133 24),Z5903,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2125,Z6578,Z2125,Z2125⟩,⟨Z3018,Z7230,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4940 u22 22) u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1364,Z6070,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6739,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3200 u46 46),Z7471,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z682,(R (R Z5324 u22 22) u86 86),Z682,Z682⟩,⟨(R (R Z1521 u22 22) u26 26),Z6190,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2624 113),Z6915,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3321,Z7738,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z938 u17 17) u20 20),Z5698,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z1978,Z6467,Z1978,Z1978⟩,⟨(R u24 Z2878 24),Z7115,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3843,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),Z5963,(R u24 (R (R Z1204 u20 20) u22 22) 24),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨(R u108 Z2218 108),Z6620,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3075,Z7262,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z543 79),Z5004,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1413,Z6102,Z1413,Z1413⟩,⟨(R u108 Z2498 108),Z6791,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3225,Z7604,Z3225,Z3225⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z5358 u22 22) u86 86),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6226,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u84 Z2680 84),Z6989,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3397,Z7773,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3688,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1005 84),(R (R Z5765 u36 36) u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2027,Z6522,Z2027,Z2027⟩,⟨Z2912,Z7135,Z2912,Z2912⟩⟩,⟨⟨Z383,Z3879,Z383,Z383⟩,⟨(R u90 Z1315 90),Z6006,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 (R (R Z2294 u100 100) u106 106) 108),Z6651,(R u108 (R (R Z2294 u100 100) u106 106) 108),(R u108 (R (R Z2294 u100 100) u106 106) 108)⟩,⟨Z3110,Z7331,Z3110,Z3110⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5075 u22 22) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u90 (R u84 Z1434 84) 90),Z6130,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u49 Z2542 49),Z6846,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3257 127),Z7649,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z5378 u22 22) u36 36) u86 86) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,Z6266,Z1712,Z1712⟩,⟨Z2724,Z7019,Z2724,Z2724⟩,⟨Z3467,Z7832,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3547,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),(R (R Z5417 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1817 u97 97),Z6338,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7056,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3739,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1063,Z5837,Z1063,Z1063⟩,⟨(R (R Z2078 u100 100) u102 102),Z6562,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u42 Z2968 42),Z7172,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4796 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1335 90),Z6043,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u110 Z2390 110),Z6713,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3162 127),Z7434,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5166,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,Z6162,Z1490,Z1490⟩,⟨Z2593,Z6892,Z2593,Z2593⟩,⟨(R u127 Z3294 127),Z7695,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z810,(R (R Z5614 u36 36) u100 100),Z810,Z810⟩,⟨(R u38 Z1927 38),Z6442,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2849 127),Z7099,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3794,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1168,Z5919,Z1168,Z1168⟩,⟨(R (R Z2134 u97 97) u106 106),Z6594,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u127 Z3045 127),Z7237,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4946 u22 22) u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1381,Z6078,Z1381,Z1381⟩,⟨Z2454,Z6745,Z2454,Z2454⟩,⟨(R u110 Z3209 110),Z7577,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z5341 u22 22) u86 86),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u90 Z1527 90),Z6198,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2635 113),Z6936,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3327,Z7745,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z948 84),(R (R Z5713 u36 36) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2002,Z6483,Z2002,Z2002⟩,⟨Z2888,Z7119,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z344 79),Z3858,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1256 u17 17) u26 26),Z5979,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R u108 Z2225 108),Z6626,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3093,Z7269,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5013 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z6107,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u49 Z2514 49),Z6817,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3239 63),Z7612,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z5362 u22 22) u86 86),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6231,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u84 Z2688 84),Z6993,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3418,Z7780,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3696,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z1012 84),(R (R Z5775 u36 36) u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u38 Z2032 38),Z6535,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2926 49),Z7139,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z397,Z3883,Z397,Z397⟩,⟨(R u90 Z1319 90),Z6019,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2315,Z6664,Z2315,Z2315⟩,⟨(R u108 Z3114 108),Z7354,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z599,(R (R Z5080 u22 22) u86 86),Z599,Z599⟩,⟨(R u84 Z1438 84),Z6135,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2546 49),Z6860,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3261 127),Z7660,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5391 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1762 u97 97) u100 100) u106 106),Z6282,(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106)⟩,⟨(R u113 Z2733 113),Z7026,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),(R (R Z5404 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6292,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2745 113),Z7040,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3706,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1020 84),(R (R Z5780 u36 36) u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2040,Z6542,Z2040,Z2040⟩,⟨(R u113 Z2940 113),Z7149,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4745,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1324 90),Z6027,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u110 Z2327 110),Z6671,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3125 63),Z7363,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z5087 u22 22) u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1454,Z6140,Z1454,Z1454⟩,⟨(R u49 Z2551 49),Z6868,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3267 63),Z7671,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z768 15),(R (R Z5472 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1887,Z6402,Z1887,Z1887⟩,⟨(R u63 Z2814 63),Z7067,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3761,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5863,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2083,Z6568,Z2083,Z2083⟩,⟨(R u90 Z2995 90),Z7219,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4860 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1340 90),Z6059,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u110 (R (R Z2399 u102 102) u106 106) 110),Z6728,(R u110 (R (R Z2399 u102 102) u106 106) 110),(R u110 (R (R Z2399 u102 102) u106 106) 110)⟩,⟨Z3175,Z7450,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5315 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1497,Z6168,Z1497,Z1497⟩,⟨(R u49 Z2598 49),Z6899,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3299 127),Z7715,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),Z5655,(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨(R u38 Z1936 38),Z6450,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2860,Z7106,Z2860,Z2860⟩⟩,⟨⟨Z300,Z3811,Z300,Z300⟩,⟨(R Z1179 u88 88),Z5954,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2156 42),Z6600,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3057 127),Z7246,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4951 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1390,Z6092,Z1390,Z1390⟩,⟨(R Z2479 u44 44),Z6757,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u110 Z3215 110),Z7590,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z703,(R (R Z5348 u22 22) u86 86),Z703,Z703⟩,⟨Z1536,Z6207,Z1536,Z1536⟩,⟨Z2658,Z6971,Z2658,Z2658⟩,⟨Z3357,Z7752,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z953 84),Z5731,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2010,Z6494,Z2010,Z2010⟩,⟨Z2902,Z7126,Z2902,Z2902⟩⟩,⟨⟨(R u24 Z365 24),Z3864,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u90 Z1264 90),Z5992,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2278 108),Z6632,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3099,Z7277,Z3099,Z3099⟩⟩,⟨⟨Z565,Z5034,Z565,Z565⟩,⟨Z1427,Z6119,Z1427,Z1427⟩,⟨(R u113 Z2526 113),Z6829,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),Z7632,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5369 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u24 Z1617 24),Z6250,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2705 49),Z7000,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3451,Z7802,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),(R (R Z5409 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1791 u33 33),Z6311,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u38 Z2767 38),Z7044,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z199 1),Z3718,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1037,(R (R Z5785 u36 36) u100 100),Z1037,Z1037⟩,⟨Z2050,Z6547,Z2050,Z2050⟩,⟨(R u113 Z2952 113),Z7156,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4784 u22 22) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1328 90),Z6032,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u110 Z2331 110),Z6704,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u63 Z3138 63),Z7387,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z5138 u36 36) u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1465,Z6146,Z1465,Z1465⟩,⟨(R u113 Z2571 113),Z6883,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3271 63),Z7686,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z788 79),(R (R Z5598 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1913,Z6414,Z1913,Z1913⟩,⟨(R u63 Z2826 63),Z7074,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z247,Z3765,Z247,Z247⟩,⟨Z1129,Z5883,Z1129,Z1129⟩,⟨(R u42 Z2090 42),Z6574,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u90 Z3006 90),Z7226,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4905 u22 22) u86 86),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1355,Z6066,Z1355,Z1355⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6736,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3186,Z7459,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5321 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,Z6182,Z1504,Z1504⟩,⟨(R u113 Z2621 113),Z6907,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3318,Z7730,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z917,(R (R Z5667 u36 36) u100 100),Z917,Z917⟩,⟨(R (R u38 Z1948 38) u46 46),Z6462,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u24 Z2874 24),Z7110,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3829,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1192 24),Z5959,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2212 u44 44),Z6608,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3068,Z7254,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z525 15),Z4983,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1400,Z6098,Z1400,Z1400⟩,⟨(R u110 Z2494 110),Z6777,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨Z3221,Z7596,Z3221,Z3221⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z5352 u22 22) u86 86),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u90 Z1545 90),Z6221,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6979,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3375,Z7766,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3683,Z139,Z139⟩,⟨(R u84 Z999 84),(R (R Z5762 u36 36) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2022,Z6502,Z2022,Z2022⟩,⟨(R Z2909 u88 88),Z7130,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u24 Z372 24),Z3874,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1271 90),Z5999,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6647,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u108 Z3107 108),Z7291,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z579,Z5046,Z579,Z579⟩,⟨(R u90 (R u84 Z1431 84) 90),Z6124,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u113 Z2534 113),Z6841,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3254 127),Z7644,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R (R Z5374 u22 22) u36 36) u86 86) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1655,Z6258,Z1655,Z1655⟩,⟨(R u49 Z2717 49),Z7013,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3460,Z7817,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R (R Z5414 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6322,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R Z2800 u102 102),Z7050,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3724,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5826,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2066,Z6559,Z2066,Z2066⟩,⟨(R u113 Z2958 113),Z7162,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z4789 u22 22) u36 36) u86 86) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1332 90),Z6038,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u110 Z2377 110),Z6710,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3152 127),Z7427,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5152 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1479,Z6159,Z1479,Z1479⟩,⟨(R u113 Z2575 113),Z6889,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),Z7690,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3587,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z792 79),(R (R Z5611 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6426,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u127 Z2841 127),Z7096,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z275,Z3773,Z275,Z275⟩,⟨Z1141,Z5907,Z1141,Z1141⟩,⟨(R (R Z2130 u97 97) u106 106),Z6579,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u63 Z3024 63),Z7231,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4941 u22 22) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1366,Z6071,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6740,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3201 u46 46),Z7473,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z683,(R (R Z5325 u22 22) u86 86),Z683,Z683⟩,⟨(R (R Z1522 u22 22) u26 26),Z6194,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2632 113),Z6916,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3323,Z7739,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z939 u17 17) u20 20),(R (R Z5709 u36 36) u100 100),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z1984,Z6470,Z1984,Z1984⟩,⟨(R u24 Z2879 24),Z7116,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u79 Z340 79),Z3847,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),Z5966,(R u24 (R (R Z1205 u20 20) u22 22) 24),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨(R u108 Z2219 108),Z6622,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3082,Z7263,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z544 79),Z5006,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1415 u20 20) u26 26),Z6103,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2509 49),Z6808,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3233 63),Z7606,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z5359 u22 22) u86 86),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6227,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u84 Z2682 84),Z6990,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3412,Z7774,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3690,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1006 84),(R (R Z5766 u36 36) u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2028,Z6526,Z2028,Z2028⟩,⟨(R u49 Z2917 49),Z7136,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z390,Z3880,Z390,Z390⟩,⟨(R u90 Z1316 90),Z6007,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2295,Z6652,Z2295,Z2295⟩,⟨(R u108 Z3111 108),Z7336,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5076 u22 22) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z6131,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u49 Z2543 49),Z6847,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3258 127),Z7650,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5379 u22 22) u36 36) u86 86) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R (R Z1759 u97 97) u100 100) u102 102) u106 106),Z6267,(R (R (R (R Z1759 u97 97) u100 100) u102 102) u106 106),(R (R (R (R Z1759 u97 97) u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2727 113),Z7020,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3488,Z7841,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3553,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u15 Z764 15),Z5431,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,Z6342,Z1871,Z1871⟩,⟨(R (R Z2804 u86 86) u102 102),Z7057,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1064,Z5854,Z1064,Z1064⟩,⟨(R (R Z2079 u100 100) u102 102),Z6563,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2976,Z7185,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4797 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1336 90),Z6050,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u110 (R (R Z2395 u102 102) u106 106) 110),Z6714,(R u110 (R (R Z2395 u102 102) u106 106) 110),(R u110 (R (R Z2395 u102 102) u106 106) 110)⟩,⟨(R u127 Z3163 127),Z7443,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5178,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1491,Z6163,Z1491,Z1491⟩,⟨Z2594,Z6893,Z2594,Z2594⟩,⟨(R u127 Z3295 127),Z7696,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3598,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z864,Z5626,Z864,Z864⟩,⟨(R u38 Z1928 38),Z6445,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2850 127),Z7100,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3799,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1171,Z5923,Z1171,Z1171⟩,⟨(R Z2135 u97 97),Z6595,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3049 127),Z7238,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4947 u22 22) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1382,Z6079,Z1382,Z1382⟩,⟨(R (R Z2475 u44 44) u46 46),Z6746,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨(R u110 Z3211 110),Z7578,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R Z695 u46 46),(R (R (R (R Z5342 u22 22) u36 36) u86 86) u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1529,Z6200,Z1529,Z1529⟩,⟨(R u113 Z2636 113),Z6945,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3328,Z7746,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z949 84),(R (R Z5714 u36 36) u100 100),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2004,Z6486,Z2004,Z2004⟩,⟨Z2891,Z7120,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z346 79),Z3859,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1257 u17 17) u26 26),Z5982,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2229,Z6627,Z2229,Z2229⟩,⟨(R Z3094 u44 44),Z7270,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5015 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1423 90),Z6108,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2515 49),Z6819,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3242 63),Z7617,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u110 Z716 110),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u100 100),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6232,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2691 84),Z6994,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3432,Z7795,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3697,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1016 84),(R (R Z5776 u36 36) u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u38 Z2033 38),Z6536,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2927 49),Z7142,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3885,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1320 90),Z6022,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2317 u46 46),Z6666,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u108 Z3116 108),Z7356,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z5083 u22 22) u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1439,Z6136,Z1439,Z1439⟩,⟨(R u49 Z2547 49),Z6861,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3263 127),Z7664,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5392 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),Z6283,(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,⟨(R u113 Z2738 113),Z7034,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z752 79),(R (R Z5405 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6302,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2750,Z7041,Z2750,Z2750⟩⟩,⟨⟨(R Z189 u100 100),Z3707,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R u84 Z1021 84) u88 88),(R (R Z5781 u36 36) u100 100),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u38 Z2044 38),Z6543,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2943 113),Z7150,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z405 u88 88),Z4747,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1325 90),Z6028,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u110 Z2328 110),Z6672,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3126 63),Z7374,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u108 Z607 108),Z5115,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1455,Z6142,Z1455,Z1455⟩,⟨(R u113 Z2568 113),Z6873,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3268 63),Z7672,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z785 79),Z5587,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1897 u33 33),Z6410,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u63 Z2815 63),Z7070,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3762,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5864,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u42 Z2084 42),Z6570,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u90 Z2998 90),Z7221,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4863 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,Z6062,Z1341,Z1341⟩,⟨(R u110 (R (R Z2400 u102 102) u106 106) 110),Z6729,(R u110 (R (R Z2400 u102 102) u106 106) 110),(R u110 (R (R Z2400 u102 102) u106 106) 110)⟩,⟨Z3177,Z7451,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5316 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1499,Z6170,Z1499,Z1499⟩,⟨(R u49 Z2606 49),Z6900,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3300 127),Z7716,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),Z5657,(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R u38 Z1937 38),Z6454,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2870,Z7107,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z308 15),Z3813,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),Z5955,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R (R u42 Z2157 42) u44 44) u46 46),Z6602,(R (R (R u42 Z2157 42) u44 44) u46 46),(R (R (R u42 Z2157 42) u44 44) u46 46)⟩,⟨(R u127 Z3061 127),Z7247,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4955,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1392,Z6094,Z1392,Z1392⟩,⟨(R u110 (R u108 Z2491 108) 110),Z6761,(R u110 (R u108 Z2491 108) 110),(R u110 (R u108 Z2491 108) 110)⟩,⟨(R u110 Z3217 110),Z7591,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u110 Z704 110),(R (R Z5349 u22 22) u86 86),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u90 Z1538 90),Z6210,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2668 u36 36),Z6972,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3359,Z7753,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z960,Z5738,Z960,Z960⟩,⟨Z2015,Z6495,Z2015,Z2015⟩,⟨Z2906,Z7127,Z2906,Z2906⟩⟩,⟨⟨Z366,Z3866,Z366,Z366⟩,⟨(R u90 Z1265 90),Z5994,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2287 108),Z6642,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3100 108),Z7281,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z567,Z5035,Z567,Z567⟩,⟨(R u84 Z1428 84),Z6120,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2527 113),Z6837,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),Z7633,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5370 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1629,Z6254,Z1629,Z1629⟩,⟨(R u49 Z2706 49),Z7006,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3452,Z7805,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3521,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z757 79),(R (R Z5410 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,Z6312,Z1808,Z1808⟩,⟨(R Z2775 u22 22),Z7045,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3719,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1038,(R (R Z5786 u36 36) u100 100),Z1038,Z1038⟩,⟨(R Z2055 u36 36),Z6548,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2953 113),Z7157,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4786 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1329 90),Z6034,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2338,Z6706,Z2338,Z2338⟩,⟨(R u63 Z3139 63),Z7397,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u108 Z611 108),Z5140,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1470,Z6147,Z1470,Z1470⟩,⟨(R u113 Z2572 113),Z6884,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3272 63),Z7687,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z789 79),Z5603,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6418,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u127 Z2834 127),Z7076,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u38 Z251 38),Z3767,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u24 Z1130 24),Z5887,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2109 u33 33),Z6575,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u90 Z3009 90),Z7227,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4937 u22 22) u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1356,Z6067,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6737,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3195,Z7465,Z3195,Z3195⟩⟩,⟨⟨Z671,(R (R Z5322 u22 22) u86 86),Z671,Z671⟩,⟨Z1510,Z6183,Z1510,Z1510⟩,⟨(R u113 Z2622 113),Z6909,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3319,Z7731,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z935,(R (R Z5669 u36 36) u100 100),Z935,Z935⟩,⟨(R (R u38 Z1950 38) u46 46),Z6463,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u24 Z2875 24),Z7111,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z331 79),Z3830,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1202 24),Z5960,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2214 u44 44),Z6618,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,Z7255,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),Z4986,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1401,Z6099,Z1401,Z1401⟩,⟨(R u110 Z2495 110),Z6783,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R u110 Z3222 110),Z7597,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨Z708,(R (R (R (R Z5353 u22 22) u36 36) u86 86) u100 100),Z708,Z708⟩,⟨(R Z1550 u86 86),Z6222,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6980,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3378,Z7767,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z141,Z141⟩,⟨(R u84 Z1000 84),(R (R Z5763 u36 36) u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2024,Z6506,Z2024,Z2024⟩,⟨(R Z2910 u88 88),Z7131,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z375,Z3875,Z375,Z375⟩,⟨Z1280,Z6002,Z1280,Z1280⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),Z6648,(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,⟨Z3108,Z7292,Z3108,Z3108⟩⟩,⟨⟨Z582,Z5055,Z582,Z582⟩,⟨(R u90 Z1432 90),Z6126,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6842,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u127 Z3255 127),Z7645,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R (R Z5376 u22 22) u36 36) u86 86) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1656 u88 88),Z6260,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2718 49),Z7014,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3463,Z7830,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R (R Z5415 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6326,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R Z2801 u86 86),Z7051,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z218,Z3733,Z218,Z218⟩,⟨(R (R Z1046 u17 17) u22 22),Z5827,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2076,Z6560,Z2076,Z2076⟩,⟨Z2961,Z7170,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4791 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1333 90),Z6040,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u110 Z2378 110),Z6711,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3153 127),Z7431,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5154 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,Z6160,Z1481,Z1481⟩,⟨(R u113 Z2576 113),Z6890,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3292 127),Z7691,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z793 79),(R (R Z5612 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1923 u97 97),Z6438,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2846 127),Z7097,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z284,Z3774,Z284,Z284⟩,⟨Z1142,Z5911,Z1142,Z1142⟩,⟨(R (R Z2131 u97 97) u106 106),Z6580,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u63 Z3025 63),Z7235,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z496,(R (R (R (R Z4942 u22 22) u36 36) u86 86) u100 100),Z496,Z496⟩,⟨Z1369,Z6072,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6741,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3203 u46 46),Z7488,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z688,(R (R Z5326 u22 22) u86 86),Z688,Z688⟩,⟨(R (R Z1525 u22 22) u26 26),Z6195,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2633 113),Z6922,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3324,Z7740,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3645,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z5711 u36 36) u100 100),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1998,Z6472,Z1998,Z1998⟩,⟨Z2880,Z7117,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z341 79),Z3849,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),Z5970,(R u24 (R (R Z1208 u20 20) u22 22) 24),(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨(R u108 Z2223 108),Z6623,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3084,Z7264,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z545 79),Z5007,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1416 u20 20) u26 26),Z6104,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2510 49),Z6810,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3235 63),Z7609,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z5360 u22 22) u86 86),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6228,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2684,Z6991,Z2684,Z2684⟩,⟨Z3415,Z7775,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3691,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1010 84),(R (R Z5767 u36 36) u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2029,Z6530,Z2029,Z2029⟩,⟨(R u49 Z2920 49),Z7137,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z392,Z3881,Z392,Z392⟩,⟨(R u90 Z1317 90),Z6008,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2312,Z6662,Z2312,Z2312⟩,⟨Z3112,Z7343,Z3112,Z3112⟩⟩,⟨⟨Z593,(R (R Z5077 u22 22) u86 86),Z593,Z593⟩,⟨(R u90 Z1436 90),Z6132,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2544 49),Z6855,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3259 127),Z7651,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z5380 u22 22) u36 36) u86 86) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R (R Z1760 u97 97) u100 100) u102 102) u106 106),Z6270,(R (R (R (R Z1760 u97 97) u100 100) u102 102) u106 106),(R (R (R (R Z1760 u97 97) u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2731 113),Z7021,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3489,Z7852,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3555,Z35,Z35⟩,⟨(R u15 Z765 15),Z5432,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1873 38),Z6343,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7058,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1065,Z5855,Z1065,Z1065⟩,⟨(R Z2080 u102 102),Z6564,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u42 Z2977 42),Z7186,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4798 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1337 90),Z6051,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u110 (R (R Z2396 u102 102) u106 106) 110),Z6719,(R u110 (R (R Z2396 u102 102) u106 106) 110),(R u110 (R (R Z2396 u102 102) u106 106) 110)⟩,⟨(R u127 Z3164 127),Z7444,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5180,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1494,Z6164,Z1494,Z1494⟩,⟨(R u49 Z2595 49),Z6894,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3296 127),Z7703,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3601,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),Z5629,(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1930 38),Z6446,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2852 127),Z7101,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3800,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1174,Z5931,Z1174,Z1174⟩,⟨(R u42 Z2144 42),Z6596,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3050 127),Z7240,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4948 u22 22) u86 86),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1387,Z6080,Z1387,Z1387⟩,⟨(R (R Z2476 u44 44) u46 46),Z6747,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3212,Z7587,Z3212,Z3212⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z5344 u22 22) u86 86),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1530,Z6202,Z1530,Z1530⟩,⟨Z2645,Z6961,Z2645,Z2645⟩,⟨Z3351,Z7747,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3661,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z950 84),(R (R Z5715 u36 36) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2006,Z6487,Z2006,Z2006⟩,⟨Z2896,Z7121,Z2896,Z2896⟩⟩,⟨⟨Z349,Z3860,Z349,Z349⟩,⟨(R (R Z1259 u17 17) u26 26),Z5986,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2241,Z6628,Z2241,Z2241⟩,⟨(R Z3095 u44 44),Z7271,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5016 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1424 90),Z6110,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2518 49),Z6821,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),Z7620,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z5365 u22 22) u86 86),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6234,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2694 u100 100),Z6995,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3433,Z7796,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3699,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z5777 u36 36) u100 100),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u38 Z2034 38),Z6538,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2929 49),Z7143,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z401,Z3886,Z401,Z401⟩,⟨(R u90 Z1321 90),Z6023,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2318 u46 46),Z6667,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u108 Z3117 108),Z7359,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z5084 u22 22) u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1447,Z6137,Z1447,Z1447⟩,⟨(R u49 Z2548 49),Z6862,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3264,Z7665,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5393 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,Z6286,Z1765,Z1765⟩,⟨(R u113 Z2739 113),Z7035,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z753 79),(R (R Z5406 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6306,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2753,Z7042,Z2753,Z2753⟩⟩,⟨⟨Z194,Z3708,Z194,Z194⟩,⟨(R (R u84 Z1022 84) u88 88),(R (R Z5782 u36 36) u100 100),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R u38 Z2045 38),Z6544,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2946 113),Z7151,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,Z4750,Z406,Z406⟩,⟨(R u90 Z1326 90),Z6030,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u110 Z2329 110),Z6702,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3127 63),Z7380,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z608,Z5125,Z608,Z608⟩,⟨Z1456,Z6143,Z1456,Z1456⟩,⟨(R u113 Z2569 113),Z6881,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3269 63),Z7677,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),Z5596,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1911,Z6411,Z1911,Z1911⟩,⟨(R u63 Z2820 63),Z7071,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5868,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u42 Z2086 42),Z6571,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z3002,Z7224,Z3002,Z3002⟩⟩,⟨⟨Z455,(R (R Z4864 u36 36) u100 100),Z455,Z455⟩,⟨Z1343,Z6063,Z1343,Z1343⟩,⟨Z2401,Z6730,Z2401,Z2401⟩,⟨Z3182,Z7452,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R (R Z5317 u22 22) u36 36) u86 86) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1500,Z6172,Z1500,Z1500⟩,⟨(R u49 Z2607 49),Z6905,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3316,Z7717,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨(R u90 (R u84 Z904 84) 90),Z5660,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u38 Z1940 38),Z6456,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2871,Z7108,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z309 15),Z3823,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1190 24),Z5956,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u46 46),Z6603,(R (R (R u42 Z2159 42) u44 44) u46 46),(R (R (R u42 Z2159 42) u44 44) u46 46)⟩,⟨(R u127 Z3062 127),Z7250,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4965,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1393,Z6095,Z1393,Z1393⟩,⟨(R u110 (R u108 Z2492 108) 110),Z6762,(R u110 (R u108 Z2492 108) 110),(R u110 (R u108 Z2492 108) 110)⟩,⟨(R u110 Z3219 110),Z7594,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨Z705,(R (R Z5350 u22 22) u86 86),Z705,Z705⟩,⟨(R u90 Z1539 90),Z6211,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2669 u20 20),Z6974,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3370,Z7756,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3677,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z969 u81 81),Z5747,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2016,Z6496,Z2016,Z2016⟩,⟨(R Z2907 u88 88),Z7128,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u24 Z369 24),Z3868,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 Z1267 90),Z5995,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z6643,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨Z3101,Z7282,Z3101,Z3101⟩⟩,⟨⟨Z573,Z5042,Z573,Z573⟩,⟨(R u84 Z1429 84),Z6122,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2530 113),Z6838,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),Z7637,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5371 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1653 u88 88),Z6255,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2707 49),Z7008,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3456,Z7815,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,(R (R Z5412 u22 22) u86 86),Z758,Z758⟩,⟨Z1809,Z6314,Z1809,Z1809⟩,⟨Z2781,Z7046,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z201 1),Z3721,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1043,(R (R Z5787 u36 36) u100 100),Z1043,Z1043⟩,⟨Z2064,Z6557,Z2064,Z2064⟩,⟨(R u113 Z2955 113),Z7160,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4787 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1330 90),Z6035,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2340,Z6707,Z2340,Z2340⟩,⟨(R u63 Z3140 63),Z7413,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z612,(R (R Z5149 u36 36) u100 100),Z612,Z612⟩,⟨Z1471,Z6148,Z1471,Z1471⟩,⟨(R u113 Z2573 113),Z6886,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3273 63),Z7688,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z790 79),Z5606,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6422,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u127 Z2837 127),Z7080,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u38 Z262 38),Z3769,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 Z1132 24),Z5891,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2121,Z6576,Z2121,Z2121⟩,⟨(R Z3012 u106 106),Z7228,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z486,(R (R Z4939 u22 22) u86 86),Z486,Z486⟩,⟨Z1363,Z6068,Z1363,Z1363⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6738,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3198 u46 46),Z7467,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z676,(R (R Z5323 u22 22) u86 86),Z676,Z676⟩,⟨Z1516,Z6186,Z1516,Z1516⟩,⟨(R u113 Z2623 113),Z6914,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3320,Z7732,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z936,Z5693,Z936,Z936⟩,⟨Z1977,Z6466,Z1977,Z1977⟩,⟨(R u24 Z2877 24),Z7112,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u79 Z334 79),Z3842,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 (R (R Z1203 u20 20) u22 22) 24),Z5962,(R u24 (R (R Z1203 u20 20) u22 22) 24),(R u24 (R (R Z1203 u20 20) u22 22) 24)⟩,⟨(R u108 Z2217 108),Z6619,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3073,Z7256,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z5002 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1404,Z6100,Z1404,Z1404⟩,⟨(R u108 Z2497 108),Z6790,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u110 Z3223 110),Z7599,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨Z709,(R (R Z5355 u22 22) u86 86),Z709,Z709⟩,⟨Z1553,Z6223,Z1553,Z1553⟩,⟨Z2678,Z6982,Z2678,Z2678⟩,⟨Z3395,Z7768,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z146,Z3686,Z146,Z146⟩,⟨(R u84 Z1004 84),(R (R Z5764 u36 36) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2025,Z6510,Z2025,Z2025⟩,⟨(R Z2911 u88 88),Z7134,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z380,Z3878,Z380,Z380⟩,⟨(R Z1287 u81 81),Z6003,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6650,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u108 Z3109 108),Z7322,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z5073 u22 22) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u90 Z1433 90),Z6128,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2541,Z6845,Z2541,Z2541⟩,⟨(R u127 Z3256 127),Z7646,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5377 u22 22) u36 36) u86 86) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1657 u88 88),Z6262,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2719 49),Z7015,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3465,Z7831,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R (R Z5416 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6327,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7052,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5832,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6561,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2965,Z7171,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4795 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1334 90),Z6042,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u110 Z2384 110),Z6712,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3154 127),Z7432,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5156 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1482,Z6161,Z1482,Z1482⟩,⟨(R u113 Z2577 113),Z6891,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3293 127),Z7694,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u79 Z794 79),(R (R Z5613 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1925 38),Z6439,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2847 127),Z7098,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3793,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1167,Z5915,Z1167,Z1167⟩,⟨(R (R Z2133 u97 97) u106 106),Z6590,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u63 Z3037 63),Z7236,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4944 u22 22) u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1377,Z6075,Z1377,Z1377⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6742,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3208,Z7568,Z3208,Z3208⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z5340 u22 22) u86 86),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6196,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2634 113),Z6929,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3325,Z7741,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z5712 u36 36) u100 100),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2001,Z6482,Z2001,Z2001⟩,⟨Z2886,Z7118,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z343 79),Z3854,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,Z5978,Z1235,Z1235⟩,⟨(R u108 Z2224 108),Z6624,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3086,Z7265,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),Z5008,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1418 u20 20) u26 26),Z6106,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2511 49),Z6812,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3237 63),Z7611,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z714,(R (R Z5361 u22 22) u86 86),Z714,Z714⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6230,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2686 84),Z6992,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3417,Z7779,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3694,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1011 84),(R (R Z5774 u36 36) u100 100),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2030,Z6534,Z2030,Z2030⟩,⟨(R u49 Z2921 49),Z7138,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z394,Z3882,Z394,Z394⟩,⟨(R u90 Z1318 90),Z6018,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2313,Z6663,Z2313,Z2313⟩,⟨(R u108 Z3113 108),Z7352,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 Z595 108),(R (R (R (R Z5078 u22 22) u36 36) u86 86) u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u84 Z1437 84),Z6134,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2545 49),Z6856,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3260 127),Z7653,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R (R Z5381 u22 22) u36 36) u86 86) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6272,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2732 113),Z7024,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3557,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),Z5441,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1874 38),Z6346,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2806,Z7062,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1069,Z5856,Z1069,Z1069⟩,⟨(R Z2081 u100 100),Z6566,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2987 u26 26),Z7200,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4849 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1338 90),Z6054,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u110 (R Z2397 u106 106) 110),Z6721,(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨(R u127 Z3165 127),Z7445,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5182,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1495,Z6166,Z1495,Z1495⟩,⟨(R u49 Z2596 49),Z6895,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3297 127),Z7709,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3602,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),Z5638,(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1931 38),Z6447,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2855,Z7104,Z2855,Z2855⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3809,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),Z5943,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2145 42),Z6598,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3051 127),Z7241,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,(R (R Z4949 u22 22) u86 86),Z512,Z512⟩,⟨Z1388,Z6090,Z1388,Z1388⟩,⟨(R (R Z2477 u44 44) u46 46),Z6748,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u110 Z3213 110),Z7588,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z5346 u22 22) u86 86),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u90 Z1532 90),Z6203,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2647,Z6968,Z2647,Z2647⟩,⟨Z3352,Z7748,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3663,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z951 84),(R (R Z5716 u36 36) u100 100),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2007,Z6490,Z2007,Z2007⟩,⟨Z2897,Z7122,Z2897,Z2897⟩⟩,⟨⟨Z353,Z3861,Z353,Z353⟩,⟨(R (R Z1260 u17 17) u26 26),Z5990,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u108 Z2274 108),Z6630,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3096 u44 44),Z7275,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5018 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u84 Z1425 84),Z6111,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6822,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3248 127),Z7622,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z718,(R (R Z5367 u22 22) u86 86),Z718,Z718⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6242,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,Z6998,Z2700,Z2700⟩,⟨Z3434,Z7800,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3703,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1018 84) u88 88),(R (R Z5778 u36 36) u100 100),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z2038,Z6539,Z2038,Z2038⟩,⟨(R u49 Z2930 49),Z7144,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4735 u22 22) u86 86),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1322 90),Z6025,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2319 u46 46),Z6668,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3119,Z7360,Z3119,Z3119⟩⟩,⟨⟨Z602,(R (R Z5085 u22 22) u86 86),Z602,Z602⟩,⟨Z1452,Z6138,Z1452,Z1452⟩,⟨(R u49 Z2549 49),Z6866,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3265 63),Z7667,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5395 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1782,Z6290,Z1782,Z1782⟩,⟨(R u113 Z2743 113),Z7036,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34818 ok34818)
