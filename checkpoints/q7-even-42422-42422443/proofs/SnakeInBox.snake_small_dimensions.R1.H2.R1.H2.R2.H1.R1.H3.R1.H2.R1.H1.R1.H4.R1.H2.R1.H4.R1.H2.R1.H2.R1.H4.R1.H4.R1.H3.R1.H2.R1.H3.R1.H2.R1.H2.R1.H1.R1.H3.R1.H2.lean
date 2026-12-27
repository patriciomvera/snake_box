import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s21646 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100059182235664) (lf 90117) (lf 90117)) (node (lf 96218744414351) (lf 131953475846228) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003542139091) (lf 1044950569250971730) (lf 138003542139091) (lf 138003542139091)) (lf 136905775554745)) (node (node (lf 1409162) (lf 131948911853596) (lf 1409162) (lf 1409162)) (node (lf 106115288719541) (lf 113255335444556) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876131) (lf 8560172030501967134728) (lf 1876131) (lf 1876131)) (lf 9445859000902036996286)) (node (node (lf 101165808402568) (lf 1116988373152940072) (lf 101165808402568) (lf 101165808402568)) (node (lf 13222035588) (lf 860280997248581652) (lf 13222035588) (lf 13222035588)) (node (lf 15906726091) (lf 7305793448880598712356) (lf 15906726091) (lf 15906726091)) (lf 3359023)) (node (node (lf 1026919682631049378) (lf 98967589912620) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 50033618231379) (lf 945860936517435434) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255348851) (lf 990899676335603772) (lf 8255348851) (lf 8255348851)) (lf 3342681))) (node (node (node (lf 1089541) (lf 136347495235600) (lf 1089541) (lf 1089541)) (node (lf 11289920813158002606098) (lf 864791189650931766) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718605909) (lf 1099008064269221996) (lf 68725718605909) (lf 68725718605909)) (lf 16980599027)) (node (node (lf 149535729000462) (lf 138550545711132) (lf 149535729000462) (lf 149535729000462)) (node (lf 138001260044443) (lf 1080981565829988436) (lf 138001260044443) (lf 138001260044443)) (node (lf 6778560549) (lf 8560280116893024223240) (lf 6778560549) (lf 6778560549)) (lf 17249018081)) (node (node (lf 85837127663781805736280084) (lf 864793387331960872) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4765294601) (lf 1062954525352886292) (lf 4765294601) (lf 4765294601)) (node (lf 110016824881924623630630956) (lf 8707854084876131860516) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3350935)) (node (node (lf 57727112241189) (lf 1135006073821823022) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933972369429) (lf 882810542673657912) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306159701) (lf 891820484265033796) (lf 66528306159701) (lf 66528306159701)) (lf 3162467))) (node (node (node (lf 13221798021) (lf 102260219002896) (lf 13221798021) (lf 13221798021)) (node (lf 134702322573461) (lf 1080966172667117626) (lf 134702322573461) (lf 134702322573461)) (node (lf 139103322218715) (lf 8707601867903835865096) (lf 139103322218715) (lf 139103322218715)) (lf 68726792364093)) (node (node (lf 14161436819) (lf 1008911876090232860) (lf 14161436819) (lf 14161436819)) (node (lf 11658900736126696767532) (lf 9298276025712291807322) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16577798375) (lf 882786896731209748) (lf 16577798375) (lf 16577798375)) (lf 3408145)) (node (node (lf 1269903) (lf 119852807847976) (lf 1269903) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 909817291058266148) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 1044928579018129450) (lf 7584211023) (lf 7584211023)) (lf 3408201)) (node (node (lf 102816082665643) (lf 100067638411318) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135043605) (lf 909834889686761540) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863540) (lf 8560280149878373056580) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3178869))) (node (node (node (lf 9195012228) (lf 136347495596048) (lf 9195012228) (lf 9195012228)) (node (lf 135802102669491) (lf 963875879145603136) (lf 135802102669491) (lf 135802102669491)) (node (lf 106390194929471084095537184) (lf 828737104132898824) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 1056879)) (node (node (lf 12282159251) (lf 1117010363385823260) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705568800) (lf 882810539452432392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803303) (lf 6272640672762163413028) (lf 136905372803303) (lf 136905372803303)) (lf 3490079)) (node (node (lf 303139) (lf 1117010363385823272) (lf 303139) (lf 303139)) (node (lf 1495254456089550916) (lf 882796792805621798) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 1657395039200723048) (lf 9002893914660080746552) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3457359)) (node (node (lf 1417387) (lf 105565196550208) (lf 1417387) (lf 1417387)) (node (lf 53332287348821) (lf 945864779774967878) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 1044956066809086040) (lf 16577781943) (lf 16577781943)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113254932381712) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174817455) (lf 1117012566435889242) (lf 16174817455) (lf 16174817455)) (node (lf 138003542139035) (lf 120959097602136) (lf 138003542139035) (lf 138003542139035)) (lf 136905641238713)) (node (node (lf 3154255887) (lf 94563100622876) (lf 3154255887) (lf 3154255887)) (node (lf 16711622839) (lf 131948912214092) (lf 16711622839) (lf 16711622839)) (node (lf 1990851) (lf 891787498916200456) (lf 1990851) (lf 1990851)) (lf 8658067521)) (node (node (lf 6107144219) (lf 12080218152) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 882786897200971796) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 8117450188125295378468) (lf 16846250187) (lf 16846250187)) (lf 3227955)) (node (node (lf 30239724216359) (lf 6863008545114027376684) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438020455122562727954) (lf 1098983323848310826) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332403) (lf 1044943972181000252) (lf 8255332403) (lf 8255332403)) (lf 3473755))) (node (node (node (lf 2483200005) (lf 95663149137936) (lf 2483200005) (lf 2483200005)) (node (lf 133602945179827) (lf 1080963973643927606) (lf 133602945179827) (lf 133602945179827)) (node (lf 68725718605853) (lf 666607517547266056) (lf 68725718605853) (lf 68725718605853)) (lf 16846315739)) (node (node (lf 3422724115) (lf 100061195714588) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998013082) (lf 1135026961187029076) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15638241445) (lf 738671708655091732) (lf 15638241445) (lf 15638241445)) (lf 17248821441)) (node (node (lf 270363) (lf 1116994970222805032) (lf 270363) (lf 270363)) (node (lf 7047159877) (lf 860280998322323492) (lf 7047159877) (lf 7047159877)) (node (lf 110016824881924623227781164) (lf 8560118003799113007142) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3473729)) (node (node (lf 31338833158153) (lf 9297996778346138517550) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327135158341) (lf 122607895248952) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681428) (lf 8117477227315245695044) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3211625))) (node (node (node (lf 9597689991) (lf 105558753935376) (lf 9597689991) (lf 9597689991)) (node (lf 134702322458773) (lf 1116994970223018042) (lf 134702322458773) (lf 134702322458773)) (node (lf 16913244378) (lf 7453232278088559411208) (lf 16913244378) (lf 16913244378)) (lf 139105067245789)) (node (node (lf 1243039678052057092) (lf 5637767196) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 516155) (lf 105014367084580) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 9002893894868871446548) (lf 16040911015) (lf 16040911015)) (lf 3522833)) (node (node (lf 1564823) (lf 138546787221544) (lf 1564823) (lf 1564823)) (node (lf 120410416439435) (lf 990896932388569124) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 97862440943666) (lf 16175194343) (lf 16175194343)) (lf 3162443)) (node (node (lf 129204227498123) (lf 1135007173736103990) (lf 129204227498123) (lf 129204227498123)) (node (lf 48934106587159) (lf 107764958036036) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 8560199086184591867974) (lf 2023543) (lf 2023543)) (lf 3342709))) (node (node (node (lf 9814001136677396004875) (lf 1117012562409111568) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 135801968320663) (lf 1135012667535818816) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304993) (lf 891787497708158984) (lf 15101304993) (lf 15101304993)) (lf 115457138689183988937637950)) (node (node (lf 14429905047) (lf 1135030259721961500) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 909801897895477256) (lf 565315) (lf 565315)) (node (lf 131957033582820) (lf 7453232293481722200100) (lf 131957033582820) (lf 131957033582820)) (lf 3260709)) (node (node (lf 1351843) (lf 1080987063388209192) (lf 1351843) (lf 1351843)) (node (lf 13893198023) (lf 945860936248999974) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 945857082723811384) (lf 16175194345) (lf 16175194345)) (lf 3195219)) (node (node (lf 1417381) (lf 1080969475765698624) (lf 1417381) (lf 1417381)) (node (lf 66526963769431) (lf 1044943972181205062) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926621122649) (lf 1099005860212703320) (lf 70926621122649) (lf 70926621122649)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 123151744991248) (lf 1335429) (lf 1335429)) (node (lf 16107552940) (lf 1135039059573309552) (lf 16107552940) (lf 16107552940)) (node (lf 9224371956933029609626) (lf 129755190755416) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1153058410315284664)) (node (node (lf 11745222795) (lf 105565196386332) (lf 11745222795) (lf 11745222795)) (node (lf 1116998273120780468) (lf 1135026961187029068) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7852597349) (lf 8117477194329896861704) (lf 7852597349) (lf 7852597349)) (lf 8657969249)) (node (node (lf 12550627467) (lf 136351522422824) (lf 12550627467) (lf 12550627467)) (node (lf 118211393151111) (lf 945860935041040404) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 8560181053094384680996) (lf 1941613) (lf 1941613)) (lf 3359031)) (node (node (lf 127005338427527) (lf 94563637755948) (lf 127005338427527) (lf 127005338427527)) (node (lf 1089990970954113218) (lf 891817741525762098) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662547) (lf 1098993765584617532) (lf 16443662547) (lf 16443662547)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 12080218128) (lf 10000343173) (lf 10000343173)) (node (lf 8929061901273753084066) (lf 9298276005921082507318) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725987057741) (lf 6789140484234552836104) (lf 68725987057741) (lf 68725987057741)) (lf 16846119099)) (node (node (lf 10134659219) (lf 102259682131996) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311931) (lf 1117024657037197396) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 9002758786880050085908) (lf 16443547845) (lf 16443547845)) (lf 3219847)) (node (node (lf 221199) (lf 105558753935400) (lf 221199) (lf 221199)) (node (lf 1477229060987322376) (lf 860288694903832612) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 139104396091565) (lf 882796792335859750) (lf 139104396091565) (lf 139104396091565)) (lf 3178821)) (node (node (lf 10920940896786378440712) (lf 927837186387722286) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 64327672078421) (lf 107764957872188) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104933028083) (lf 8117513256112264724548) (lf 139104933028083) (lf 139104933028083)) (lf 3309933))) (node (node (node (lf 11208351879) (lf 1080969471201902608) (lf 11208351879) (lf 11208351879)) (node (lf 1098979476296204436) (lf 927847081589702720) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 778327) (lf 8707610875103090622472) (lf 778327) (lf 778327)) (lf 9445872513900345131228)) (node (node (lf 12147925125) (lf 131948912148508) (lf 12147925125) (lf 12147925125)) (node (lf 1564859) (lf 666607518017028104) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 8707809040083765051412) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326229)) (node (node (lf 4362346525) (lf 1135020364117164072) (lf 4362346525) (lf 4362346525)) (node (lf 1053955576127045770) (lf 1062954526426628132) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 990893079265771576) (lf 16040943791) (lf 16040943791)) (lf 3342667)) (node (node (lf 8633859947400709554314) (lf 963872586918969402) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804116164807) (lf 1044942872669356095) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 990902974870650954) (lf 7986667575) (lf 7986667575)) (lf 3424633))) (node (node (node (lf 1663115) (lf 12079923228) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651826838) (lf 8855419045659984740416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 827459) (lf 990866690986704904) (lf 827459) (lf 827459)) (lf 2105535)) (node (node (lf 10805747849) (lf 837764092583575592) (lf 10805747849) (lf 10805747849)) (node (lf 1614019) (lf 990866691188293640) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 8707610890496253411364) (lf 1925227) (lf 1925227)) (lf 3424553)) (node (node (lf 1351717) (lf 1135039055815114792) (lf 1351717) (lf 1351717)) (node (lf 16040714383) (lf 1062954526560845862) (lf 16040714383) (lf 16040714383)) (node (lf 17248952557) (lf 1062950674377670712) (lf 17248952557) (lf 17248952557)) (lf 3342675)) (node (node (lf 25841409253391) (lf 131953475846220) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120901717) (lf 111057050468426) (lf 8120901717) (lf 8120901717)) (lf 66527500640313) (lf 837764093187670060)))) (node (node (node (node (lf 1204363) (lf 12079923216) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 837769591886659638) (lf 1466419) (lf 1466419)) (node (lf 53332555817037) (lf 1062970465587028060) (lf 53332555817037) (lf 53332555817037)) (lf 2056315)) (node (node (lf 927837190347636870) (lf 119858847760412) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 94905178124558541550665754) (lf 981897974504915022) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 8560235080896750436360) (lf 7315693637) (lf 7315693637)) (lf 17249050865)) (node (node (lf 33537051025429) (lf 100061195714600) (lf 33537051025429) (lf 33537051025429)) (node (lf 1035945575395639430) (lf 990896931314827284) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930637) (lf 8117513238520078680100) (lf 68727060930637) (lf 68727060930637)) (lf 3277113)) (node (node (lf 1035927981061849222) (lf 864790096179101742) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8929206034056095482002) (lf 990896933328093234) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 1044956066809086012) (lf 16846315731) (lf 16846315731)) (lf 3473761))) (node (node (node (lf 1351813) (lf 136351522422800) (lf 1351813) (lf 1351813)) (node (lf 101716973740197) (lf 9150449853951027707962) (lf 101716973740197) (lf 101716973740197)) (node (lf 51132995575837) (lf 7453223270889304653832) (lf 51132995575837) (lf 51132995575837)) (lf 68727732019261)) (node (node (lf 12013723795) (lf 1116994970222805020) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311917) (lf 9150666042126304673878) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274535) (lf 882786895388966932) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 1319063) (lf 1116998268757737512) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 882795693293994020) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135037413930598572) (lf 1098969576328855590) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3162439)) (node (node (lf 90067113590792198824411146) (lf 1116988373153251374) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 64327403610133) (lf 6376063036) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028021) (lf 990899676335767620) (lf 139104933028021) (lf 139104933028021)) (lf 3457393))) (node (node (node (lf 13356032135) (lf 117653516156944) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855638) (lf 1008911876090331200) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 8707628889501600137224) (lf 1827031) (lf 1827031)) (lf 1139548161054703836)) (node (node (lf 1237139) (lf 123151745450012) (lf 1237139) (lf 1237139)) (node (lf 11806208975238779568160) (lf 747672311309844488) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642281) (lf 1062930883168370708) (lf 66528037642281) (lf 66528037642281)) (lf 3490077)) (node (node (lf 6510092321) (lf 136347495596072) (lf 6510092321) (lf 6510092321)) (node (lf 59929625469003) (lf 860285396503117862) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974385) (lf 7305793459875714990136) (lf 1974385) (lf 1974385)) (lf 3490125)) (node (node (lf 59926403964965) (lf 1116994974249844794) (lf 59926403964965) (lf 59926403964965)) (node (lf 999917328870719638) (lf 1062957271447494724) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130743) (lf 1044950569250914386) (lf 16712130743) (lf 16712130743)) (lf 3539321))) (node (node (node (lf 13624500363) (lf 5100601372) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023607) (lf 9298167925027583557696) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 7305793433487435923464) (lf 1892581) (lf 1892581)) (lf 2023663)) (node (node (lf 828750302433935496) (lf 98967723819048) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1613893) (lf 1098953083654496264) (lf 1613893) (lf 1613893)) (node (lf 8255266859) (lf 8560118002699601379364) (lf 8255266859) (lf 8255266859)) (lf 3244331)) (node (node (lf 10773348921001831055364) (lf 819754099771097132) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1966286) (lf 860285396771553322) (lf 1966286) (lf 1966286)) (node (lf 1974505) (lf 9003074058645175894072) (lf 1974505) (lf 1974505)) (lf 3408215)) (node (node (lf 11745452199) (lf 1117005969366122574) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961242) (lf 1098989367538212938) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 113643491687329514818043960) (lf 105558217089088))))) (node (node (node (node (node (lf 155653) (lf 102258473926672) (lf 155653) (lf 155653)) (node (lf 8781505959233624260750) (lf 136351522422868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733439131) (lf 1062964973599031378) (lf 121510733439131) (lf 121510733439131)) (lf 136905775456441)) (node (node (lf 11543855236) (lf 136347495235612) (lf 11543855236) (lf 11543855236)) (node (lf 12416639157) (lf 117653516222540) (lf 12416639157) (lf 12416639157)) (node (lf 1925351) (lf 8707745983091911983112) (lf 1925351) (lf 1925351)) (lf 8658067577)) (node (node (lf 101165808386184) (lf 100067638165544) (lf 101165808386184) (lf 101165808386184)) (node (lf 125357547602052) (lf 860285395295158292) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726059) (lf 7453367401470543560740) (lf 15906726059) (lf 15906726059)) (lf 3506479)) (node (node (lf 1026915284114751620) (lf 1080962878159061036) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 102158438020456222141603906) (lf 105014769680426) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679251) (lf 1044942872669356092) (lf 7852679251) (lf 7852679251)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 138546786926608) (lf 1409359877) (lf 1409359877)) (node (lf 11289920815357025861650) (lf 9150449851752004452406) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398294557) (lf 1099008059235991647) (lf 51133398294557) (lf 51133398294557)) (lf 16980599019)) (node (node (lf 1224996691971784712) (lf 837769590141796380) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 855786745484361882) (lf 1117010363385823316) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15906709733) (lf 8707908112678497615880) (lf 15906709733) (lf 15906709733)) (lf 17249018049)) (node (node (lf 10478164998020239958042) (lf 102259682132008) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 7047159879) (lf 1062930883168428052) (lf 7047159879) (lf 7047159879)) (node (lf 110016382146554406048989228) (lf 8707908128071660404772) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375425)) (node (node (lf 31338833174537) (lf 819750795330633774) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132995625029) (lf 882806688410271800) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 8117459212916736180292) (lf 68727597867093) (lf 68727597867093)) (lf 3260771))) (node (node (node (lf 1105927) (lf 981886979388424208) (lf 1105927) (lf 1105927)) (node (lf 101716973625493) (lf 1116994970222952506) (lf 101716973625493) (lf 101716973625493)) (node (lf 15034196186) (lf 6789149491433807593480) (lf 15034196186) (lf 15034196186)) (lf 114852675792889672658288700)) (node (node (lf 1220629) (lf 1116998268757737500) (lf 1220629) (lf 1220629)) (node (lf 11658900734477227884572) (lf 9150666047623862812768) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15638257863) (lf 8117450179329202356244) (lf 15638257863) (lf 15638257863)) (lf 3440913)) (node (node (lf 1564827) (lf 123151745384488) (lf 1564827) (lf 1564827)) (node (lf 99740291233316286277107722) (lf 945860936114782244) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 8117450191423830261802) (lf 7584210991) (lf 7584210991)) (lf 3424585)) (node (node (lf 96218878664843) (lf 963870387895713846) (lf 96218878664843) (lf 96218878664843)) (node (lf 102762974726248130400632900) (lf 909834883244310596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1117027414004498612) (lf 9003002007648207601732) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3228021))) (node (node (node (lf 1138699) (lf 138546787287056) (lf 1138699) (lf 1138699)) (node (lf 101717107859607) (lf 981890277923520576) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695200) (lf 8117396129536604045320) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1007727)) (node (node (lf 14429642899) (lf 1008926169741606940) (lf 14429642899) (lf 14429642899)) (node (lf 12953526433) (lf 882780300131205128) (lf 12953526433) (lf 12953526433)) (node (lf 136905372803301) (lf 6789149506826970382372) (lf 136905372803301) (lf 136905372803301)) (lf 3178789)) (node (node (lf 319523) (lf 1135024762163740712) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 891817740720455718) (lf 1695823) (lf 1695823)) (node (lf 1657395039200706664) (lf 891813887195267128) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3490127)) (node (node (lf 15906218155) (lf 963875885453852736) (lf 15906218155) (lf 15906218155)) (node (lf 5973401685) (lf 108864469663814) (lf 5973401685) (lf 5973401685)) (node (lf 16577650871) (lf 1062970465587003480) (lf 16577650871) (lf 16577650871)) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 5637373968) (lf 1106053) (lf 1106053)) (node (lf 16174817453) (lf 1117015864970772576) (lf 16174817453) (lf 16174817453)) (node (lf 9224371956933029675210) (lf 120952655151192) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141303956185273)) (node (node (lf 5301739535) (lf 94563637493788) (lf 5301739535) (lf 5301739535)) (node (lf 12953526453) (lf 136347495596108) (lf 12953526453) (lf 12953526453)) (node (lf 8929278100447367282850) (lf 8117459179931387346952) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8658034801)) (node (node (lf 6107389979) (lf 12080283688) (lf 6107389979) (lf 6107389979)) (node (lf 5839118407) (lf 891794096455729172) (lf 5839118407) (lf 5839118407)) (node (lf 16846250155) (lf 8560172045895129923620) (lf 16846250155) (lf 16846250155)) (lf 3277107)) (node (node (lf 56628540153895) (lf 837764093791649836) (lf 56628540153895) (lf 56628540153895)) (node (lf 102158438020456222074355730) (lf 105015306321970) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 990902974870536252) (lf 7718199347) (lf 7718199347)) (lf 3490139))) (node (node (node (lf 4630683653) (lf 100067638165520) (lf 4630683653) (lf 4630683653)) (node (lf 102816485367955) (lf 1116992771199762486) (lf 102816485367955) (lf 102816485367955)) (node (lf 53332555767885) (lf 9002677715489687502856) (lf 53332555767885) (lf 53332555767885)) (lf 16846315707)) (node (node (lf 5570207763) (lf 1116992771199516700) (lf 5570207763) (lf 5570207763)) (node (lf 9224227823600260169882) (lf 1080987063388209236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 8117306064141126238228) (lf 16443613413) (lf 16443613413)) (lf 9482761497348356702400)) (node (node (lf 270359) (lf 1135009369000722472) (lf 270359) (lf 270359)) (node (lf 5973254153) (lf 765702102982148132) (lf 5973254153) (lf 5973254153)) (node (lf 139104396091627) (lf 882796790993616934) (lf 139104396091627) (lf 139104396091627)) (lf 3506497)) (node (node (lf 57728185999397) (lf 864786791067549742) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734814781461) (lf 1044940129259290680) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724918087124272316500) (lf 8560199085085080240196) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3178861))) (node (node (node (lf 10134560903) (lf 963875879145439248) (lf 10134560903) (lf 10134560903)) (node (lf 828761849185206420) (lf 9298167921729048674362) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16913268957) (lf 747672310840082440) (lf 16913268957) (lf 16913268957)) (lf 141304224719085)) (node (node (lf 10182981046450943836164) (lf 117653516156956) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516151) (lf 105014769737770) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 9002902902068126203924) (lf 16577781959) (lf 16577781959)) (lf 3178773)) (node (node (lf 1564815) (lf 113255335444520) (lf 1564815) (lf 1564815)) (node (lf 129206509461643) (lf 990882084351082532) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194319) (lf 8117450195821876772914) (lf 16175194319) (lf 16175194319)) (lf 3195211)) (node (node (lf 129204361715851) (lf 864793395116638266) (lf 129204361715851) (lf 129204361715851)) (node (lf 103367511432038939215151174) (lf 107758515585092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147507) (lf 1044943972181147718) (lf 8121147507) (lf 8121147507)) (lf 3252619))) (node (node (node (lf 1171595) (lf 1117024657037197328) (lf 1171595) (lf 1171595)) (node (lf 7010591510958326464662) (lf 8265105220901695832128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1153045214564941984) (lf 909801896486076424) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2105595)) (node (node (lf 10134659209) (lf 1117024657037197340) (lf 10134659209) (lf 10134659209)) (node (lf 581699) (lf 945830694914506760) (lf 581699) (lf 581699)) (node (lf 136355080093924) (lf 747687704002871332) (lf 136355080093924) (lf 136355080093924)) (lf 3309861)) (node (node (lf 1368227) (lf 1117015860944044072) (lf 1368227) (lf 1368227)) (node (lf 16040714443) (lf 105014501244966) (lf 16040714443) (lf 16040714443)) (node (lf 1974511) (lf 8560235107285029503032) (lf 1974511) (lf 1974511)) (lf 3227987)) (node (node (lf 1941677) (lf 1116998272784728128) (lf 1941677) (lf 1941677)) (node (lf 8120901719) (lf 1062958370959122502) (lf 8120901719) (lf 8120901719)) (lf 66528306077785) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 131948911755280) (lf 1597573) (lf 1597573)) (node (lf 131954281660588) (lf 1135043457619820664) (lf 131954281660588) (lf 131954281660588)) (node (lf 9224371956382669815962) (lf 129749620613208) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1121531563521933496)) (node (node (lf 13892706443) (lf 12080218140) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 1135030259721961548) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 8560199052099731406856) (lf 7047258181) (lf 7047258181)) (lf 8657969217)) (node (node (lf 14698111115) (lf 138550545711144) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575865442498) (lf 945837291984273428) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727060930667) (lf 8117477209723059650596) (lf 68727060930667) (lf 68727060930667)) (lf 3424567)) (node (node (lf 819750800901554310) (lf 1080958476085788716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981902380672499858) (lf 909832140035276850) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662515) (lf 120952453791804) (lf 16443662515) (lf 16443662515)) (lf 3375457))) (node (node (node (lf 11074084997) (lf 12080283664) (lf 11074084997) (lf 11074084997)) (node (lf 8929043885775664726162) (lf 864793388137316410) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332555702301) (lf 738665109706276872) (lf 53332555702301) (lf 53332555702301)) (lf 9298289549712696230074)) (node (node (lf 10403094675) (lf 102260219002908) (lf 10403094675) (lf 10403094675)) (node (lf 33539064438813) (lf 1135039055815114836) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443547813) (lf 7231952420594004721684) (lf 16443547813) (lf 16443547813)) (lf 3252619)) (node (node (lf 188431) (lf 963875879145439272) (lf 188431) (lf 188431)) (node (lf 1477237858288320520) (lf 105014366797860) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 139104127590573) (lf 8560172046994641551398) (lf 139104127590573) (lf 139104127590573)) (lf 3227973)) (node (node (lf 10920940896786378424328) (lf 963865983540953134) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 51133264076821) (lf 107758515421244) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641320629) (lf 8560235113882099269700) (lf 136905641320629) (lf 136905641320629)) (lf 3285391))) (node (node (node (lf 13355835527) (lf 1116998268757737488) (lf 13355835527) (lf 13355835527)) (node (lf 31339772796967) (lf 105558754033728) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 765686707470549000) (lf 778319) (lf 778319)) (lf 1153060609606975724)) (node (node (lf 98966046916740) (lf 136347495530524) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564855) (lf 860277697908342792) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 9002956945263654748180) (lf 1908841) (lf 1908841)) (lf 3375389)) (node (node (lf 6509830173) (lf 117653516222504) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173196812426) (lf 1062939679261450276) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 1044936275599523896) (lf 16040911055) (lf 16040911055)) (lf 3391821)) (node (node (lf 8633913991695749628042) (lf 981886985428484154) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118211661586583) (lf 1044942878508122180) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130803) (lf 1044946171204403274) (lf 16712130803) (lf 16712130803)) (lf 3449251))) (node (node (node (lf 11476787339) (lf 100059182333980) (lf 11476787339) (lf 11476787339)) (node (lf 9076653868811560468630) (lf 9150566950839874437184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 1044909887320457224) (lf 942183) (lf 942183)) (lf 2056439)) (node (node (lf 12416458901) (lf 864785690750451752) (lf 12416458901) (lf 12416458901)) (node (lf 1630403) (lf 1044940126038065160) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 8560054952304818077732) (lf 7315742795) (lf 7315742795)) (lf 3457321)) (node (node (lf 10773096719422698307588) (lf 1135043453861691432) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8781650092016033906830) (lf 1062940778773078054) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974509) (lf 1098979471933505592) (lf 1974509) (lf 1974509)) (lf 3391829)) (node (node (lf 61026049810471) (lf 136351522422860) (lf 61026049810471) (lf 61026049810471)) (node (lf 8120967257) (lf 990902975072010314) (lf 8120967257) (lf 8120967257)) (lf 113643749955258445950943320) (lf 138550545711171)))) (node (node (node (node (lf 1335435) (lf 105557411561488) (lf 1335435) (lf 1335435)) (node (lf 63225878470707) (lf 9150422830154240180278) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725987057755) (lf 1062977068226936936) (lf 68725987057755) (lf 68725987057755)) (lf 8389615707)) (node (node (lf 1224996691971784712) (lf 123157382692892) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 94905178124558541550600218) (lf 1008919572671791182) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693605) (lf 1044909887320686600) (lf 7315693605) (lf 7315693605)) (lf 17249050849)) (node (node (lf 33537319477269) (lf 1008906378532012072) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466157489704943750) (lf 990873288258060308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 1044925280483475492) (lf 68727060930605) (lf 68727060930605)) (lf 3359035)) (node (node (lf 8486322024707295297670) (lf 98967724130350) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51133264076883) (lf 1044940128856637490) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315699) (lf 1062970465587003452) (lf 16846315699) (lf 16846315699)) (lf 3490145))) (node (node (node (lf 1613957) (lf 138550545711120) (lf 1613957) (lf 1613957)) (node (lf 101716973740181) (lf 9298023806540972556346) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718556701) (lf 738665111585325064) (lf 68725718556701) (lf 68725718556701)) (lf 68727329366109)) (node (node (lf 14161207443) (lf 1135009369000722460) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311901) (lf 9298276023513268551766) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986798631) (lf 891794094777925652) (lf 7986798631) (lf 7986798631)) (lf 3482023)) (node (node (lf 1319055) (lf 1135012667535654952) (lf 1319055) (lf 1319055)) (node (lf 58829040082955) (lf 891817740586237988) (lf 58829040082955) (lf 58829040082955)) (node (lf 1957999) (lf 8560280133385698639910) (lf 1957999) (lf 1957999)) (lf 3211591)) (node (node (lf 90068884532267570048622626) (lf 1135002771931168814) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 64327672045637) (lf 134153237332028) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641205941) (lf 1044942872669519940) (lf 136905641205941) (lf 136905641205941)) (lf 3482023))) (node (node (node (lf 1122313) (lf 981897974504865808) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407757334) (lf 1080969471202000960) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 8117369107938839773192) (lf 1827023) (lf 1827023)) (lf 1153060609204256988)) (node (node (lf 1237127) (lf 131948912214044) (lf 1237127) (lf 1237127)) (node (lf 11806492703664705601592) (lf 765686709819359240) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584161833) (lf 1098959680724205588) (lf 7584161833) (lf 7584161833)) (lf 3522845)) (node (node (lf 1581217) (lf 138546787287080) (lf 1581217) (lf 1581217)) (node (lf 59929625468997) (lf 860288695038050342) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129856946281) (lf 882806687940509752) (lf 62129856946281) (lf 62129856946281)) (lf 3539277)) (node (node (lf 59927477723179) (lf 1135009372759359546) (lf 59927477723179) (lf 59927477723179)) (node (lf 1108007568553951382) (lf 1098986074036666436) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880279) (lf 1062964968028831826) (lf 16577880279) (lf 16577880279)) (lf 3187075))) (node (node (node (lf 11543855236) (lf 5637472284) (lf 11543855236) (lf 11543855236)) (node (lf 66524279136297) (lf 9150666030031676768320) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925349) (lf 7453367386077380771848) (lf 1925349) (lf 1925349)) (lf 2023615)) (node (node (lf 87970997764232) (lf 864786790262095912) (lf 87970997764232) (lf 87970997764232)) (node (lf 5704884293) (lf 860277698713649172) (lf 5704884293) (lf 5704884293)) (node (lf 7181262891) (lf 882795691481989156) (lf 7181262891) (lf 7181262891)) (lf 3260715)) (node (node (lf 10773348923200854310916) (lf 837768498280611884) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16107962574) (lf 93464864194602) (lf 16107962574) (lf 16107962574)) (node (lf 2105585) (lf 891820483057057852) (lf 2105585) (lf 2105585)) (lf 3424599)) (node (node (lf 16040452267) (lf 117659824472148) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357895706) (lf 115461539430482) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 113643749955258445145505848) (lf 131948912214083))))) (node (node (node (node (node (lf 286725) (lf 105557411463184) (lf 286725) (lf 286725)) (node (lf 12953444525) (lf 138550545711188) (lf 12953444525) (lf 12953444525)) (node (lf 138003542139083) (lf 1062964968028889170) (lf 138003542139083) (lf 138003542139083)) (lf 141303956283625)) (node (node (lf 1409156) (lf 138546786926620) (lf 1409156) (lf 1409156)) (node (lf 136901614297269) (lf 119852807913548) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990887) (lf 9002893888271801679880) (lf 1990887) (lf 1990887)) (lf 8658067569)) (node (node (lf 1269787) (lf 102266661453864) (lf 1269787) (lf 1269787)) (node (lf 125357547602052) (lf 105013293056020) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943819) (lf 7748515306650433257508) (lf 16040943819) (lf 16040943819)) (lf 3522863)) (node (node (lf 1026919682161262724) (lf 1116991675178090540) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 102157552558725185994768402) (lf 93464864423978) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679219) (lf 1062957271447273532) (lf 7852679219) (lf 7852679219)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 864785690750451728) (lf 2483101701) (lf 2483101701)) (node (lf 102816619602099) (lf 100061195894838) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725718605901) (lf 666607515668217864) (lf 68725718605901) (lf 68725718605901)) (lf 16980599003)) (node (node (lf 149535729000456) (lf 864791188308672540) (lf 149535729000456) (lf 149535729000456)) (node (lf 1126004372998078634) (lf 1008926169741606996) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443580645) (lf 7231862348601457147924) (lf 16443580645) (lf 16443580645)) (lf 17248952545)) (node (node (lf 10478164998020038606868) (lf 102260219002920) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 5973270537) (lf 1098983322371915796) (lf 5973270537) (lf 5973270537)) (node (lf 110016824881924623630434348) (lf 8560054953404329705510) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3408193)) (node (node (lf 57728185999399) (lf 837765193303277614) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327672045651) (lf 891813887665029176) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 8560181070686570725444) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3309923))) (node (node (node (lf 4764803079) (lf 1135009369000722448) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025317) (lf 1135009369000869946) (lf 134702591025317) (lf 134702591025317)) (node (lf 138553499295962) (lf 747672308961034248) (lf 138553499295962) (lf 138553499295962)) (lf 114852675792889672121417788)) (node (node (lf 1243008891726479364) (lf 1135012667535654940) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1564735) (lf 9298276037806919712880) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 8560172037099036901396) (lf 15638257831) (lf 15638257831)) (lf 3457297)) (node (node (lf 1826971) (lf 131948912148520) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 105014367027236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 8560172049193664806954) (lf 7449731119) (lf 7449731119)) (lf 3457353)) (node (node (lf 102815948431499) (lf 1080963978207559734) (lf 102815948431499) (lf 102815948431499)) (node (lf 102762974726248130400518164) (lf 945863686705791044) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135041812513980596) (lf 8707908145663846449220) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3277173))) (node (node (node (lf 2885902347) (lf 1117010363385823248) (lf 2885902347) (lf 2885902347)) (node (lf 135802102669479) (lf 1080969471202066496) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450662432) (lf 8560117987306438590472) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 974959)) (node (node (lf 12282159239) (lf 1117012562409111580) (lf 12282159239) (lf 12282159239)) (node (lf 17248559289) (lf 891817738707189768) (lf 17248559289) (lf 17248559289)) (node (lf 1117024664621465828) (lf 747687702123823140) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3195173)) (node (node (lf 352291) (lf 1080983764853276712) (lf 352291) (lf 352291)) (node (lf 12322920488879339945998) (lf 891803992060379174) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192107241) (lf 8560181064089500958776) (lf 132507192107241) (lf 132507192107241)) (lf 3539279)) (node (node (lf 11611234469) (lf 981890283963367488) (lf 11611234469) (lf 11611234469)) (node (lf 66526426882133) (lf 108858027212870) (lf 66526426882133) (lf 66526426882133)) (node (lf 9150697582724241866934) (lf 1098999263142838360) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 117653515763728) (lf 1138821) (lf 1138821)) (node (lf 12886327468) (lf 1135030263480287328) (lf 12886327468) (lf 12886327468)) (node (lf 8191345281055680184474) (lf 127556167467096) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1153058410315284712)) (node (node (lf 3154239499) (lf 95662612267036) (lf 3154239499) (lf 3154239499)) (node (lf 16711622837) (lf 138546787287116) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 8560181037701221892104) (lf 1876069) (lf 1876069)) (lf 8658034785)) (node (node (lf 12550627475) (lf 123157382692904) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821735768159698950) (lf 909832138022010900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 8707745998485074772004) (lf 15772246187) (lf 15772246187)) (lf 3309875)) (node (node (lf 30239724199943) (lf 837764094328520748) (lf 30239724199943) (lf 30239724199943)) (node (lf 133605361377491) (lf 882810542271004722) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 1062960569982206012) (lf 16577896691) (lf 16577896691)) (lf 3178845))) (node (node (node (lf 4630814725) (lf 102266661453840) (lf 4630814725) (lf 4630814725)) (node (lf 133603213615283) (lf 9150548930943806783542) (lf 133603213615283) (lf 133603213615283)) (node (lf 68725987057749) (lf 6125057697579801018376) (lf 68725987057749) (lf 68725987057749)) (lf 16846250203)) (node (node (lf 3422773267) (lf 1135007169977434140) (lf 3422773267) (lf 3422773267)) (node (lf 35738222026797) (lf 1117015860944044116) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676933) (lf 7231871355800711905300) (lf 15906676933) (lf 15906676933)) (lf 3162371)) (node (node (lf 270351) (lf 105558217064488) (lf 270351) (lf 270351)) (node (lf 7046995977) (lf 860285396368900132) (lf 7046995977) (lf 7046995977)) (node (lf 139104127639725) (lf 91265371176998) (lf 139104127639725) (lf 139104127639725)) (lf 3522881)) (node (node (lf 57727112224777) (lf 864786791604420654) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158293) (lf 1062950674377728056) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936101522781798484) (lf 8707773037675025088580) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3244397))) (node (node (node (lf 11208302727) (lf 981890277923356688) (lf 11208302727) (lf 11208302727)) (node (lf 1098979476296319140) (lf 9298239979323086733370) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 794719) (lf 8117315064743311228936) (lf 794719) (lf 794719)) (lf 141304224719069)) (node (node (lf 1243039678521843716) (lf 119852807847964) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 516143) (lf 107764958093380) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 945837291514511380) (lf 16577781927) (lf 16577781927)) (lf 3277077)) (node (node (lf 8191210140627507527822) (lf 1080977167783411752) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 1044940127917113380) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194287) (lf 8560172053591711318066) (lf 16175194287) (lf 16175194287)) (lf 3244363)) (node (node (lf 6862972516324592599178) (lf 102266661601338) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 103367511432038939215151126) (lf 990899682979577924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 1098987168514900038) (lf 8121147479) (lf 8121147479)) (lf 3375481))) (node (node (node (lf 1269899) (lf 1135039055815114768) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925158) (lf 8855401031261475225664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876645) (lf 945830694041911304) (lf 876645) (lf 876645)) (lf 2105591)) (node (node (lf 12416376981) (lf 1135039055815114780) (lf 12416376981) (lf 12416376981)) (node (lf 614467) (lf 105012487979016) (lf 614467) (lf 614467)) (node (lf 136355549880550) (lf 8117315080136474017828) (lf 136355549880550) (lf 136355549880550)) (lf 3326245)) (node (node (lf 1400995) (lf 1135030259721961512) (lf 1400995) (lf 1400995)) (node (lf 13893197967) (lf 91265841168422) (lf 13893197967) (lf 13893197967)) (node (lf 16175177961) (lf 990893079266000952) (lf 16175177961) (lf 16175177961)) (lf 3277139)) (node (node (lf 15906218149) (lf 1135012671294242880) (lf 15906218149) (lf 15906218149)) (node (lf 6510288981) (lf 1098987168514957382) (lf 6510288981) (lf 6510288981)) (lf 66528306077753) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 136347495137296) (lf 1138823) (lf 1138823)) (node (lf 16107700398) (lf 7084387493895012302902) (lf 16107700398) (lf 16107700398)) (node (lf 1810525) (lf 134153237332056) (lf 1810525) (lf 1810525)) (lf 1153058410315186360)) (node (node (lf 11745222791) (lf 12080283676) (lf 11745222791) (lf 11745222791)) (node (lf 33539064487979) (lf 1135039055815114828) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258149) (lf 8707773004689676255240) (lf 7047258149) (lf 7047258149)) (lf 8657838145)) (node (node (lf 14698373275) (lf 864791188308672552) (lf 14698373275) (lf 14698373275)) (node (lf 963883583311200390) (lf 105013293285396) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129722712141) (lf 8560199067492894195748) (lf 62129722712141) (lf 62129722712141)) (lf 3506487)) (node (node (lf 1035927981531652258) (lf 819754099905314862) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089988771729391762) (lf 105015306551346) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 127550328864828) (lf 16577880275) (lf 16577880275)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 123157382692880) (lf 13221568645) (lf 13221568645)) (node (lf 8929061900174174208146) (lf 864793388674187322) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725987057693) (lf 7231862342004387381256) (lf 68725987057693) (lf 68725987057693)) (lf 2072701)) (node (node (lf 12013707411) (lf 1008908577555300380) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860061) (lf 1135043453861691476) (lf 68723570860061) (lf 68723570860061)) (node (lf 15369543845) (lf 828743701202665492) (lf 15369543845) (lf 15369543845)) (lf 3285391)) (node (node (lf 86441664369572614215221262) (lf 1008911876090232872) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477237858288304136) (lf 90166329311268) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 1135039063399416036) (lf 9002893904764476096550) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293509)) (node (node (lf 1400875) (lf 1008901980485746734) (lf 1400875) (lf 1400875)) (node (lf 64327403610181) (lf 111057050353724) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576181) (lf 8707809066472044118084) (lf 139104664576181) (lf 139104664576181)) (lf 3375473))) (node (node (node (lf 11208417415) (lf 1135012667535654928) (lf 11208417415) (lf 11208417415)) (node (lf 30239992635415) (lf 963875879145537600) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843423) (lf 7231889363602151653384) (lf 1843423) (lf 1843423)) (lf 1153060609606975708)) (node (node (lf 1237015) (lf 138546787221532) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 738665112055087112) (lf 1564847) (lf 1564847)) (node (lf 8121032807) (lf 990873288056700948) (lf 8121032807) (lf 8121032807)) (lf 3391773)) (node (node (lf 4362346513) (lf 123151745450024) (lf 4362346513) (lf 4362346513)) (node (lf 51132458688581) (lf 1098983323445657636) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911023) (lf 1062950674377441336) (lf 16040911023) (lf 16040911023)) (lf 3440973)) (node (node (lf 1417261) (lf 1008908583192756282) (lf 1417261) (lf 1417261)) (node (lf 135804116066455) (lf 1044942872669577284) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 1062960569982320714) (lf 16712130791) (lf 16712130791)) (lf 3473785))) (node (node (node (lf 13624270987) (lf 102258474024988) (lf 13624270987) (lf 13624270987)) (node (lf 1515577) (lf 8855446067257749012544) (lf 1515577) (lf 1515577)) (node (lf 942187) (lf 1062924286098374664) (lf 942187) (lf 942187)) (lf 2056431)) (node (node (lf 12416360585) (lf 1080958476085461032) (lf 12416360585) (lf 12416360585)) (node (lf 1663171) (lf 1044909887320743944) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 828752495416639524) (lf 7315742763) (lf 7315742763)) (lf 3506473)) (node (node (lf 10773348923201055662114) (lf 6862972516317008347180) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 16175079631) (lf 1098983323579875366) (lf 16175079631) (lf 16175079631)) (node (lf 17248952553) (lf 8707854095871248138296) (lf 17248952553) (lf 17248952553)) (lf 3424597)) (node (node (lf 11142328850567594852366) (lf 138550545711180) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12691900407449987498068) (lf 1062960569982378058) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 113643749955258445950943288) (lf 1135009369000796218)))) (node (node (node (node (lf 1597579) (lf 5637472272) (lf 1597579) (lf 1597579)) (node (lf 11289668611578869858322) (lf 9297996782744185028662) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332555816989) (lf 1062977062656868447) (lf 53332555816989) (lf 53332555816989)) (lf 8389615675)) (node (node (lf 1224996691971784712) (lf 131953475846172) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 102816351084699) (lf 1135020364117213262) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 1062924286098604040) (lf 7852564549) (lf 7852564549)) (lf 17249050817)) (node (node (lf 51131384569877) (lf 1080963973643681832) (lf 51131384569877) (lf 51131384569877)) (node (lf 5973270597) (lf 1044940126843371540) (lf 5973270597) (lf 5973270597)) (node (lf 62129722466349) (lf 1098968476817227812) (lf 62129722466349) (lf 62129722466349)) (lf 3391803)) (node (node (lf 31338833174565) (lf 1008905284255219758) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933972369477) (lf 1062954527366152242) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 1062977062656868412) (lf 16309182643) (lf 16309182643)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 864793387331960848) (lf 11074183301) (lf 11074183301)) (node (lf 134702591025331) (lf 102260219150394) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725718491165) (lf 8117306057544056471560) (lf 68725718491165) (lf 68725718491165)) (lf 68727329366077)) (node (node (lf 12013756563) (lf 105558217064476) (lf 12013756563) (lf 12013756563)) (node (lf 68723570745373) (lf 9298167939321234718810) (lf 68723570745373) (lf 68723570745373)) (node (lf 6912794663) (lf 81369766526996) (lf 6912794663) (lf 6912794663)) (lf 3457291)) (node (node (lf 1564833) (lf 5637767208) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385855918146) (lf 891802892548751396) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211051) (lf 8707908129171172032550) (lf 7584211051) (lf 7584211051)) (lf 3342663)) (node (node (lf 90068884478223274941366282) (lf 837769598329110582) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995510293) (lf 891820491177246788) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664461493) (lf 1062957271447437380) (lf 139104664461493) (lf 139104664461493)) (lf 3506545))) (node (node (node (lf 22541129293829) (lf 1135020364117164048) (lf 22541129293829) (lf 22541129293829)) (node (lf 101717107957927) (lf 1116998268757835840) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 828737102253850632) (lf 1843297) (lf 1843297)) (lf 1056891)) (node (node (lf 1499287) (lf 136347495596060) (lf 1499287) (lf 1499287)) (node (lf 96718788228421268288241696) (lf 801715506838388744) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121032745) (lf 9003001981259928535060) (lf 8121032745) (lf 8121032745)) (lf 3359007)) (node (node (lf 1843361) (lf 1008923970718318632) (lf 1843361) (lf 1843361)) (node (lf 1495245658989871172) (lf 105014501015590) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 1657386792662171752) (lf 8117450199120411656248) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3359055)) (node (node (lf 59927477723173) (lf 105565196484672) (lf 59927477723173) (lf 59927477723173)) (node (lf 1108007568553853078) (lf 1098986069003329604) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880247) (lf 1098993765584666706) (lf 16577880247) (lf 16577880247)) (lf 3375485))) (node (node (node (lf 1130628) (lf 117653515862044) (lf 1130628) (lf 1130628)) (node (lf 66524816023593) (lf 9298239982621621616704) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990885) (lf 882780299661443080) (lf 1990885) (lf 1990885)) (lf 1958111)) (node (node (lf 101165808402580) (lf 95663149137960) (lf 101165808402580) (lf 101165808402580)) (node (lf 97926681115943859833552900) (lf 738671709124853780) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 90165859549220) (lf 16040960235) (lf 16040960235)) (lf 3309867)) (node (node (lf 125906229502117) (lf 864790096044884012) (lf 125906229502117) (lf 125906229502117)) (node (lf 1966304) (lf 882810541734133802) (lf 1966304) (lf 1966304)) (node (lf 1990771) (lf 909834881834975292) (lf 1990771) (lf 1990771)) (lf 3490135)) (node (node (lf 11745419407) (lf 119858847760468) (lf 11745419407) (lf 11745419407)) (node (lf 104576584825607806998102042) (lf 115455096979538) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 113643749955257345633878072) (lf 2684583952))))) (node (node (node (node (node (lf 155659) (lf 5100503056) (lf 155659) (lf 155659)) (node (lf 16174669997) (lf 1117010367412633686) (lf 16174669997) (lf 16174669997)) (node (lf 121510733373595) (lf 1098993770618060882) (lf 121510733373595) (lf 121510733373595)) (lf 141303956283577)) (node (node (lf 1171471) (lf 837764092583575580) (lf 1171471) (lf 1171471)) (node (lf 12953526455) (lf 123151745450060) (lf 12953526455) (lf 12953526455)) (node (lf 1990891) (lf 7453376393276635529224) (lf 1990891) (lf 1990891)) (lf 8658067553)) (node (node (lf 3959660571) (lf 105565196386344) (lf 3959660571) (lf 3959660571)) (node (lf 125357547602052) (lf 882810540257738772) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943787) (lf 882795692824231972) (lf 16040943787) (lf 16040943787)) (lf 3162419)) (node (node (lf 1368103) (lf 1135006073687605292) (lf 1368103) (lf 1368103)) (node (lf 102158438002440724053245970) (lf 990896932791222314) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896947) (lf 108857557303356) (lf 7986896947) (lf 7986896947)) (lf 3440987))) (node (node (node (lf 4630585349) (lf 98967723819024) (lf 4630585349) (lf 4630585349)) (node (lf 100617462112403) (lf 1116992771199696950) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398229021) (lf 7231790284410349322248) (lf 51133398229021) (lf 51133398229021)) (lf 16980598971)) (node (node (lf 1204243) (lf 100060658843676) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078618) (lf 1080983764853276756) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638241477) (lf 7748371182666264117268) (lf 15638241477) (lf 15638241477)) (lf 17248952513)) (node (node (lf 10478164998020239958036) (lf 1080966172666970152) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 7047012361) (lf 860278799299035172) (lf 7047012361) (lf 7047012361)) (node (lf 110016824868412175078228012) (lf 828753596807315494) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3440961)) (node (node (lf 57727112241161) (lf 837765193840148526) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995624981) (lf 105015709204536) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250681444) (lf 909834882774548548) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3342691))) (node (node (node (lf 4765048839) (lf 105558217064464) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025301) (lf 1080966172667183162) (lf 134702591025301) (lf 134702591025301)) (node (lf 138553499295962) (lf 7231871349203642138632) (lf 138553499295962) (lf 138553499295962)) (lf 139105067245805)) (node (node (lf 1243039678521843730) (lf 113254932774940) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 532543) (lf 105013293342740) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 8707745989688981749780) (lf 16040911047) (lf 16040911047)) (lf 3490065)) (node (node (lf 1237135) (lf 136347495530536) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 90166329540644) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 828760193877082162) (lf 16175194347) (lf 16175194347)) (lf 3490121)) (node (node (lf 129205167038635) (lf 1116992775226589238) (lf 129205167038635) (lf 129205167038635)) (node (lf 1761367) (lf 945863680263340100) (lf 1761367) (lf 1761367)) (node (lf 1135043461982748852) (lf 9003056050843736145988) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3309941))) (node (node (node (lf 5033517067) (lf 1135024762163740688) (lf 5033517067) (lf 5033517067)) (node (lf 135801968418983) (lf 1116998268757901376) (lf 135801968418983) (lf 135801968418983)) (node (lf 17248821469) (lf 882780298319200264) (lf 17248821469) (lf 17248821469)) (lf 909375)) (node (node (lf 14429642887) (lf 1135026961187029020) (lf 14429642887) (lf 14429642887)) (node (lf 1153027620231119008) (lf 891787499385962504) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117024664621465828) (lf 7231871364596804927524) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227941)) (node (node (lf 417827) (lf 1117012562409111592) (lf 417827) (lf 417827)) (node (lf 12322920488879339913230) (lf 909832139229970470) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194345) (lf 909828285704781880) (lf 16175194345) (lf 16175194345)) (lf 3162451)) (node (node (lf 15906218155) (lf 1008911881727639616) (lf 15906218155) (lf 15906218155)) (node (lf 6510288983) (lf 1044943978019749958) (lf 6510288983) (lf 6510288983)) (node (lf 2039929) (lf 1062977062656868440) (lf 2039929) (lf 2039929)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 119852807454736) (lf 1204357) (lf 1204357)) (node (lf 131954281660588) (lf 1117024661063794800) (lf 131954281660588) (lf 131954281660588)) (node (lf 9224371956933029675162) (lf 127550328922200) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445854497302812360888)) (node (node (lf 5301985295) (lf 102266661453852) (lf 5301985295) (lf 5301985295)) (node (lf 16711688377) (lf 1008926169741606988) (lf 16711688377) (lf 16711688377)) (node (lf 7315726437) (lf 909801897425715208) (lf 7315726437) (lf 7315726437)) (lf 8658034753)) (node (node (lf 14698111123) (lf 131953475846184) (lf 14698111123) (lf 14698111123)) (node (lf 127008023109831) (lf 909808494965243924) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 9002893903664964468772) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3326259)) (node (node (lf 56628540203047) (lf 864785691555921964) (lf 56628540203047) (lf 56628540203047)) (node (lf 133605361344659) (lf 882803389875388466) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846332147) (lf 115454627168316) (lf 16846332147) (lf 16846332147)) (lf 3244381))) (node (node (node (lf 1122437) (lf 105565196386320) (lf 1122437) (lf 1122437)) (node (lf 6863008549520194945170) (lf 9150593966940080570422) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332555767837) (lf 6272631650169745866760) (lf 53332555767837) (lf 53332555767837)) (lf 16846250171)) (node (node (lf 5570453523) (lf 864793387331960860) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026781) (lf 1135030259721961556) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676901) (lf 747678907909849108) (lf 15906676901) (lf 15906676901)) (lf 3187075)) (node (node (lf 221207) (lf 927847081589604392) (lf 221207) (lf 221207)) (node (lf 7047159817) (lf 801730900001177636) (lf 7047159817) (lf 7047159817)) (node (lf 139104396091621) (lf 1044926379994873894) (lf 139104396091621) (lf 139104396091621)) (lf 3547567)) (node (node (lf 57728185999369) (lf 95663149383726) (lf 57728185999369) (lf 57728185999369)) (node (lf 51133264076869) (lf 1098983324787834936) (lf 51133264076869) (lf 51133264076869)) (node (lf 13724936103172250566740) (lf 945863679793578052) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3260781))) (node (node (node (lf 13355786375) (lf 1008911876090232848) (lf 13355786375) (lf 13355786375)) (node (lf 1098977826827436180) (lf 9298276008120105762874) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778331) (lf 8560036922513145774088) (lf 778331) (lf 778331)) (lf 139104664527069)) (node (node (lf 12147925139) (lf 123151745384476) (lf 12147925139) (lf 12147925139)) (node (lf 1581247) (lf 12818571352) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 8117513229723985657876) (lf 15503777959) (lf 15503777959)) (lf 3293461)) (node (node (lf 2214830097) (lf 1117005965339246632) (lf 2214830097) (lf 2214830097)) (node (lf 981897982089117834) (lf 1044925280483532836) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 101160975827000) (lf 16040943823) (lf 16040943823)) (lf 3260747)) (node (node (lf 8633913991695816810658) (lf 102266661666874) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 103367511432038939215052822) (lf 990899676537126980) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147447) (lf 8560280150977884684358) (lf 8121147447) (lf 8121147447)) (lf 3408249))) (node (node (node (lf 1400971) (lf 1135043453861691408) (lf 1400971) (lf 1400971)) (node (lf 9076653869361651925142) (lf 9150548936441364922432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942181) (lf 74772696760328) (lf 942181) (lf 942181)) (lf 2105583)) (node (node (lf 12416376969) (lf 1135043453861691420) (lf 12416376969) (lf 12416376969)) (node (lf 680003) (lf 74773166751752) (lf 680003) (lf 680003)) (node (lf 136355549880548) (lf 8560036937906308562980) (lf 136355549880548) (lf 136355549880548)) (lf 3375401)) (node (node (lf 1466531) (lf 1117024657037197352) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 1044940128051331110) (lf 16040714439) (lf 16040714439)) (node (lf 16175177961) (lf 1044936275599753272) (lf 16175177961) (lf 16175177961)) (lf 3293523)) (node (node (lf 1433647) (lf 12080283724) (lf 1433647) (lf 1433647)) (node (lf 66526963769429) (lf 111063492919370) (lf 66526963769429) (lf 66526963769429)) (lf 66528305946681) (lf 10939367452)))) (node (node (node (node (lf 1204359) (lf 138546786828304) (lf 1204359) (lf 1204359)) (node (lf 16107700396) (lf 837769591349788726) (lf 16107700396) (lf 16107700396)) (node (lf 53332555817045) (lf 134148203995224) (lf 53332555817045) (lf 53332555817045)) (lf 1153058410180968632)) (node (node (lf 13892968591) (lf 117659824472092) (lf 13892968591) (lf 13892968591)) (node (lf 67623924949035) (lf 1135043453861691468) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852630117) (lf 8117513223126915891208) (lf 7852630117) (lf 7852630117)) (lf 17249050873)) (node (node (lf 981886983751221386) (lf 100060658843688) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1035941177349128326) (lf 81370236518420) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68726792478797) (lf 8707773020082839044132) (lf 68726792478797) (lf 68726792478797)) (lf 3522871)) (node (node (lf 1035923583015338118) (lf 837768498414829614) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1089990970752647314) (lf 97862910935090) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880243) (lf 134148203937852) (lf 16577880243) (lf 16577880243)) (lf 3440993))) (node (node (node (lf 1220741) (lf 131953475846160) (lf 1220741) (lf 1220741)) (node (lf 8929061901273685835922) (lf 8265006138411358617658) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718556749) (lf 7305649318299359805448) (lf 68725718556749) (lf 68725718556749)) (lf 68727732084845)) (node (node (lf 14161191059) (lf 1080966172666970140) (lf 14161191059) (lf 14161191059)) (node (lf 35738221912093) (lf 9150593984532266614870) (lf 35738221912093) (lf 35738221912093)) (node (lf 9003074085041038983332) (lf 9002839851673342902292) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293443)) (node (node (lf 1319067) (lf 1080969471201902632) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 882810541331480612) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152620) (lf 1044926379995103270) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3342661)) (node (node (lf 32438747504683) (lf 1080959575597416494) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933972254741) (lf 12818513980) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028069) (lf 9002956971651933814852) (lf 139104933028069) (lf 139104933028069)) (lf 3441009))) (node (node (node (lf 13355901063) (lf 5637767184) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258023) (lf 981890277923455040) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827035) (lf 8117333079141820743688) (lf 1827035) (lf 1827035)) (lf 1153060609606910172)) (node (node (lf 5838921751) (lf 119852807913500) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 860278797419986952) (lf 1581121) (lf 1581121)) (node (lf 8121098345) (lf 1044916484390453268) (lf 8121098345) (lf 8121098345)) (lf 3473693)) (node (node (lf 6509830161) (lf 131948912214056) (lf 6509830161) (lf 6509830161)) (node (lf 59928551710789) (lf 860280998456541222) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040714415) (lf 1098979471933276216) (lf 16040714415) (lf 16040714415)) (lf 3457357)) (node (node (lf 33538124898341) (lf 1080966177230815290) (lf 33538124898341) (lf 33538124898341)) (node (lf 1108007568553951430) (lf 1062957277017636932) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130775) (lf 990907372917162066) (lf 16712130775) (lf 16712130775)) (lf 3506553))) (node (node (node (lf 13624369291) (lf 105557411561500) (lf 13624369291) (lf 13624369291)) (node (lf 35737953558569) (lf 9150593972437638709312) (lf 35737953558569) (lf 35737953558569)) (node (lf 106994141370981130044981282) (lf 1098953083654209544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2056383)) (node (node (lf 12416458889) (lf 1116987273641295912) (lf 12416458889) (lf 12416458889)) (node (lf 1728707) (lf 1062924286098661384) (lf 1728707) (lf 1728707)) (node (lf 7449960491) (lf 828752497295687716) (lf 7449960491) (lf 7449960491)) (lf 3162411)) (node (node (lf 88255274378863047984037892) (lf 783720898799976492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1835214) (lf 1098969576328912934) (lf 1835214) (lf 1835214)) (node (lf 17248952553) (lf 9003002001051137835064) (lf 17248952553) (lf 17248952553)) (lf 3359063)) (node (node (lf 11142328850567594819598) (lf 113261777944654) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794139) (lf 1098989372571549770) (lf 1794139) (lf 1794139)) (lf 113643749955258445950812216) (lf 105558217064483)))) (node (node (node (node (lf 7158066364012550996100) (lf 131948911853584) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11289920815357227327522) (lf 864791189114060854) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51133398294605) (lf 1099005865245966440) (lf 51133398294605) (lf 51133398294605)) (lf 8255135803)) (node (node (lf 149534722342920) (lf 136351522422812) (lf 149534722342920) (lf 149534722342920)) (node (lf 138001260109979) (lf 9298239990318203011150) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852564517) (lf 1098953083654438920) (lf 7852564517) (lf 7852564517)) (lf 17249018097)) (node (node (lf 10478164982626875818004) (lf 1135007169977434152) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7047012421) (lf 1044916484390510612) (lf 7047012421) (lf 7047012421)) (node (lf 68726792233005) (lf 8560280132286187012132) (lf 68726792233005) (lf 68726792233005)) (lf 3277117)) (node (node (lf 22542605918217) (lf 1116991675312308270) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327403610195) (lf 105015708975160) (lf 64327403610195) (lf 64327403610195)) (node (lf 2007157) (lf 1099005860212703292) (lf 2007157) (lf 2007157)) (lf 3539297))) (node (node (node (lf 13221666949) (lf 102259682131984) (lf 13221666949) (lf 13221666949)) (node (lf 134702322573477) (lf 1008908577555447866) (lf 134702322573477) (lf 134702322573477)) (node (lf 105181121531399715726983244) (lf 8560027915313891016712) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 68727329235005)) (node (node (lf 14161240211) (lf 105558753935388) (lf 14161240211) (lf 14161240211)) (node (lf 11658630518499585654812) (lf 9150666044325327929434) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 16040927463) (lf 7748515297854340235284) (lf 16040927463) (lf 16040927463)) (lf 3375377)) (node (node (lf 1269911) (lf 117653516156968) (lf 1269911) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 909832139095752740) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211047) (lf 828755795830571050) (lf 7584211047) (lf 7584211047)) (lf 3375433)) (node (node (lf 90068884532266470469812234) (lf 864791196093382710) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045589) (lf 891820484734795844) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863588) (lf 1098986069003272260) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3539313))) (node (node (node (lf 2751602697) (lf 131948912214032) (lf 2751602697) (lf 2751602697)) (node (lf 101717107957911) (lf 1135012667535753280) (lf 101717107957911) (lf 101717107957911)) (node (lf 12986944728738600517664) (lf 7231952413996934955016) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 1056887)) (node (node (lf 1761431) (lf 138546787287068) (lf 1761431) (lf 1761431)) (node (lf 11806492703664705601568) (lf 828737104602660872) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 108807751488355205487820840) (lf 9003056024455457079316) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3473695)) (node (node (lf 15101075617) (lf 1080981565829988392) (lf 15101075617) (lf 15101075617)) (node (lf 1495254456089550922) (lf 882810541465698342) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 1657395039200723052) (lf 8560172056890246201400) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3440975)) (node (node (lf 11611234469) (lf 927847088434823232) (lf 11611234469) (lf 11611234469)) (node (lf 9076798001593970114710) (lf 909835982755938374) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 9003002015344788996178) (lf 16577781975) (lf 16577781975)) (lf 3391869))) (node (node (node (lf 11543855236) (lf 123151745089564) (lf 11543855236) (lf 11543855236)) (node (lf 1405189058732695592) (lf 9298276011418640646208) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1876163) (lf 8117450172732132589576) (lf 1876163) (lf 1876163)) (lf 1958079)) (node (node (lf 101165137297544) (lf 1080959575597105192) (lf 101165137297544) (lf 101165137297544)) (node (lf 15302435010) (lf 860278798225293332) (lf 15302435010) (lf 15302435010)) (node (lf 16846266603) (lf 1044925280483246116) (lf 16846266603) (lf 16846266603)) (lf 3326251)) (node (node (lf 810742502000967812) (lf 98967589847084) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1728595) (lf 882798991828877354) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 107758045659196) (lf 7986913395) (lf 7986913395)) (lf 3293529)) (node (node (lf 16040452263) (lf 123157382692948) (lf 16040452263) (lf 16040452263)) (node (lf 121510733439179) (lf 1044950575089516626) (lf 121510733439179) (lf 121510733439179)) (lf 136905775554793) (lf 12079824912))))))
set_option maxRecDepth 524288 in
private def p21646 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c3e84eb5889a054c21784609d6713142734eb1999236fc1d08db6872b16741ca4eaf8d3214c43294ead82ba03f21cac0c1072907b6226869508c2390416f4183807207b40c14eab83c23862754c45502ba1a6c23542a785a20a9a753c137027e03e2752c15d08d51bfe39086fe9d4702dc1cb411182220aa2750c04d0331346626684c90d0108860b382209493237452482af14cd32ae17b80b70729329e68c8ca7074632aa68cc3bd07563462521ca5d11a60abc52146cd8d321b32173c69d05cd3a7e17b83949d3b03741384e9b82d613140ca4e13859e056c17347019c261c0274cc08903ed0aa616882a89d2f0b4431382a89b9715542a8848a9b43372c6dd83271b41372e19683211b953a56339866b0c293a4e06f83da9d2304dc09f80fa9d1f059403381be9d1b126417e47358f221cd225ac137027e0402020c4b500820612745c0ab00520eb47138e899c460322367c7910d9d05fe01c817e8da31c843684e878906121431946bb899e1aea0c8c6770cea06441014e8587de1182741c2cf0d52057c1734e8182ae02242e34e7f8a860b3404481f49cfb1a2416e4e7b889a1a44231410382d209240814e79892e18f42934e779c221b8a73ac7070d9539ce04286970d0139c6301860b0d0139be1dc80c89cdb019c0de47078fb61c1a081c03d030903fe07f8139020539ae060839884b30b2c12c4d6d858e35b20cbc16b00b207fc0cb4e6980e20d3a733c7e70e0139962268463023e398e3ca86d58fc21b52730c15b1cbf037c08047ad8b9e1eb272ec691089a15041b385611cb7384c3ae40858c4618842454081810200340424e5982d6065a72bc07106a11aee0b586ba9cab0b3c1734e5382620282728c10907f5393e2a185609c9b150c0c481f69c9701c41a94e498a0214da723c44d02b235b42318e418e561e6e3ce879a9c7f12a471dc1e90072060a719c2cb04ee35b60ac82e08f5b0b2c0c4854303ee04cc12d462f85a218bc366c5470d011ae622b82d10c621a02181c03f06051ad62ce80c104651ace2c6848b0baa170a23fc4770d9a149a19fc49502f10c0624683011ade12a467b84a31ae2129c6ad802d067e353c0b0834183ba05ea19fcd4f0dd61ae439a86e90d6a1f1437386b30f5a0c046b784a71ab60ba42548cf7005a12946b984a31ae2123431e81dd06820bf4293833f09e6359a1a0c3011ade12946b984a71ab6128c6b8848d08fe11ec1ab834106b6359c6b6833f06a638dc1ff85831ad10c061808e2f8076196a180c3011c1f383c6304e2982c21b8c0bc4e0f865a356a30bc6270d01184e30b866d0c250cfe1e083bb075232d46b68d69016e38a2180c33f1ae20c040068e0e9c5311fc23e83a91c650cfe1808e2919ee12d419f8d5a9c5314441808e2909a605c471784b69a8f11dc366c7ab0fb61e82357c63b077e16b2180c47f0d5e356c01a83008d5f00bc72386e90d6a1b3471f8cf7005a38ec7148d73090211fc00f80a70d5e32d41e080c88d5f029c37186af0ece0ba47148d73016a02dc6a38d690b0a0ea41c383c71c81391e71f8cf7005a0584246817b03aa3916017807e9c8705840eb817a9c7f07a471f4e4188fe11e418f83191ac538fe019807a9c7b1f2c3d64e3b801601f271bc63d0b5938a671b8e289c7335c40ee8d4e9c6f12c46ad84ab1ae20cfe19f834186ae0d0271ac03700f938a62588d5b094a35bc1968c611a7f00bc03e47498bc603a4137433f867e0d060388d66867f0d04246833f0e6a1ae43758e35002a0034196806118c10d065d38ba90056009c65a8c6101d701b4075433f85d2123423c8063003a005419f8d73095612942598d711ade33dc279831f1a7e358c18b836306821d2435786e30f5605dc26d8522867f0ba424682fd08fa007400c8ba7175212241d48cb51ad20e5c089833f1ac60c84714433f803a11f400c839702260fdc1ca82e9091a11e40318015174e2ea418b83d306c6024c0a6833f0e921abc07886e318c20cb471acd6f0952128c67b8d7102c234fc0bd4e339ad20ffc1cb4e318e921f6c3984d3f83b201bc69f4e2f803a00341804e2d802a00340304e2b8e921f6c3714e2998c203ae03580f101d60532244c49d00560f0417e4307891211f41834e27893e05ea712c5e301d20f6a711c6e91c431ecc3664e1f8bfe18143404e1d8c4a103a70cc06f00f514a617a8e1884c71314131805503311496294846d0a49386e07980ed02993866286807906a102ce03781f903a102c605980b10299385e22d855706e5196e17883008cb31964335865a9c1b01c403e4df382de09046f9421183f2084237bce0d0ded385633485610fca384e3f387b48ed71f6c3a447398d5e1ce2002c00500061daa3abc7bb0ead38463ed86f69c1f07ac04247a981be05323b6c6b50ed91ac635887a88ed70a542c282228e171ad4385473b8d621cea3a6c74d0f961daa706c7db0f55382e2538e0985e20c0a703c2f109620c1a702c57909d1380e05a80d2830705a40c14e018e121be63e586f89bff02dc0694dfd814a37ee3cc86c58f761b126fcc0e301ce007a6fbc0db01b2007a6fac08901451aee02c819885bf0b1c16f45c78f321aec36280a08b83171c23e85c09be702d42c982329be30c7c1968329191105de0b081769bdf00ec1834ded806e034a667c39d075e333a6f5c15905b9) (ReplayFast.packedGroup 6 0x1a2416f86451e271ecc3924f1182aa3bca787c77b079d3c360ac8e8a9e1704c47794f098dda1cda783cdfb08c93c1673386be9e07023c1b34ee59daa1cac36c81511dca27ca780c151086a3a2a77fc63108253bf62e88efb81ae0f3a731c107086a054c7314ef981ba09ba765c5411d953bde0458367064e158277ac0891de70b7c76880a09d1b3bcc39286631d193bce76a87bf0abd3bc632286db8db61f8a777c10b0c3e0a6a751cea301413bb602f8e509dd7042c1fd4ee98276051c07d4ee7809a3962772ca0302453b8e2628e589dc312b417f4edf9da20b7a76ec68905bd3b6e02f80a29db3133c18c4ed7822a18c420845638cf20f722aec5630cc2157276ac1511da71a4c16f4ed18d8e1caa767c69505bd398e73181229d171a547454ecd81ba0a42765c08b06c93b263dc85609d8f18942084ec586160d9a3dfc72d0f7d280e21c8a029d870c2c1994ebd8212186c1c083f89d7715042b04eb18f361ef2752c54503ed05ae262816a9cdb028c73685609d471b1436b4e9d8c360fe274cc14702013a363d986449d170b7c395879b0595012e024804b0299139e25184e69ca7394c0914e85818603e26fecdfd1cd139f609a87a49cdf02842af8e6d8d921efa732c61b0f39394604580a29c8f1a1c21a84609c8703042ce82349c67002c713c01701a5387632184970c8937ae2118eba80f700dc03d4d0585a63a723f6c1531cc91eb613d87ac8fd732bc7584023804639ba3f4c68d1d091abe24b86ae8fcf127c71b47e5858e391a3f0c14f01351f7e2278d048d9b188c36647db859a3a623e9c2c71cf91f2e0b08e8a8f8b0ba474647bb89f639b23cec44f1ca11e460148e268f17127c721433f82c20cfa397c6951c650d160178060816705b4059421d82ce08720b9c16102e50b8616382e083eb0b340fa41bb82ca06ea0dfc165037d06f60b281bc85db0bb41a2446382aa37d2165c44d08c5096e165825a83ef0b340fb417982c205e20bac16102e906e60b281b882f705840bd422382ce088a10fc167043d0e1e1638dea85bb0b1c16e42db858e0b6a16cc2c705b10bf617482fc861b0bbc1c342eb85d60c321c1c2ef07050e2e177838a870b0bbc1c243fb889e0fea1b2c45306c91cb6397872c8e2f1cbc38b47058e5e1c12364c72f0d9104d63ce81348db31e7436c47598f3a1d623b1c79d0ec51d1e3ce878a8d8f1e7436347218f3a1d1a376c7210dd91c3e390870e80131e44004477f8f221dfa3b7c7910edd01a63dd80688f731eec3dc47618f761d823a2c7bb0e891bce3dd86f28eeb1f4c3ba477b8fa61dea3a1c7d30e851ece3f087de8f0b1f843c247738fc21dca3a9c7e10ea51c763f0871c8f431f9c3d046b78fce1ada3c1c7e70f051dde3f387768ebb1f9c3ae471b8fce1c6a388c7e70e211e9e3d987c48e3f1ecc38f47198f661c623c7c7cb0f1d1b863ed86e08d5b1f6c35647678fb61d9a334c7ed0cd11e963f586688f471fa433447a18fca19a223bc7a308ed1b863d084768dbf1e9c23b46dd8f4a11da09ac6e102691af636f81348d6f1b7409a40698d7a01a2004c6b700111ab635680088683058424b834085330b2414c429b85920a6a1fec44f07f90fe622783f8879711441e543cd88a20f321e7c451079d0d9e229836686870bb41a1433d85da0cf21c4c2ef07111186226846088bf113422f4ccf876e333a698c1591a61329e1688ca6860b0bc4182445788ae3872173c2cf05cd3a8622a8ea482d705ac7504e9388b23a4a747c2f71d4505fe1458e1282d305a40bf4e6982ae39ea6b6c6951ad9064627d8e8e812b02540c842f585ea39a2735c59d1cd5392e17a8e4a89130ba42444e5785ea395a183c03b060d0c0e178830284070b54101418582d206120c0c16903010dce22d8372839b05b40e641d182da07420e7c16d039d37be17a8dee8817115c20542ff85e20bfa1a7c2f5069d0d3617a834c84db0b4c136427185a609c2139c2d304e50e4617b839085570b4415542a585a20a92151c2d1054506660b58198832b05ac0ca419b82d6066a117c16f045d08ce0b7823287330bdc1cc439385ee0e4a0c9c16b03250c66179831887bf11641ef43dd88b20f721edc45907b509ae169826a84df0b4c137423782de08da118c16f046108d60b7823483a705b40e9431b85e60c6a18bc2f3062d0c4e1798312862b0bcc18a435185ea0d421a9c2f506a50e5e17b839687af11641eb43d988b20f62235c45508d5104e22b8412881f115c207440d88ae1032208c457082112be1448ebc830712bc0c141038966040a020c1690081389622c8e248d6b05bc35a474985a61d22705c03b1c15098e0b582629a7300fc7034cb180a239620cbc4cf032d32b66568cb11a720edc69a46f18fa61bc23bec79d0ef91c4e3e987128a5f14ac297848a9d830254048801e9d7b0b4c2ec80dd04dd34c6226869508c132be657839f07720ed465f4ccd855e3af2657ccaf075a0ea46604caf999a0f046d7439585ee0e52656ccad1a620f046574cad87720ed46564ebf856e3af621781ec8243041c0904ebb820e114468283810f061e143f387e10da61de4090812b07993ae625184ea8db71cbc36d41ed82b207b2682c10b0c3e0e041fc4ca78c4e0a921d3cca71a0a32941d38d0888cb11342324305806a0c122a4c5490a8e122a75bc7970fa3)) (q (ReplayFast.packedGroup 6 0xb4250817b0dd61dfc39a82fd06ae2dc4251856d09ca0df42f3845d07e92d662468aff007e2d7c1948b6a807f00fc32d448d891a2d647be8b7496d30ffc7254b5d809e0c621a1c06709f60d0a5acc48d16d60edc7a98b5e891b2d64246803d164e00a4744448d96ae00f4593802902f612342508b6916bd2d5e5ab8b5c96d3030c0a4813d060a03ea5acc0ab01522da47bd8b589eff00a40644f7d87722daa7bdc2d105a63de6060859d046d3dde71e85208003000400181bf1c02088a5abc03d164e07540ee81d716ad3c5e0f1817c89670b4416a84b296af2dc40be8b56807b00f47b7417d85a20b5478b403d807a05f471d4f758b2608c27b5c2af13b53d8631a85c49ebf164432785c49ebb224444782b11141388e0648e2302f106de2618318830b162c057830c807b0b44169803d164e06145ac82310d6a3cbc2c98b6915fe06dc5ba81d50f9538860bd85ab132b1e9c374420f83aa08320c2c185036f0b4c16a820f132a0b444de8979036e2d5c259c06f039906161078b5d05a60b444de829503c22d5a01ec4b3030a2d640208b5f041e2dd401e8aff1ed600ac1e0858504421c345adc6cf0191061616882d3046208bc23e800f0309083e7b08f5f164e2d6c5b5820f01ea2bfc7ba8e21092a127c7ae4f75876e0ee45af8b751ee712c41824e2196b6083c07a8aff1ed63d7c5938029019238843748f7182f607547b7c2d5059e08327b5c2d105a6029c054822f16b1083e5b582d3059e2d6c7af8b271ec2179c0a482d1027a0b5456b80fb004a3cbc5ac8f6b16de18245ba849f0b0a3dbc2d587c90dda05ec0ea8579041d3dbe1da8b5f1edb129c1814f6b865e2daa5adcf610ce219ec5ad86109ecb129c1824b5b96b63d7c5938f6503562dbc7b4c2d5059e3d9e2bc82149ecb3d840a48671027a19ec30a8101094a0c144858b5f05f624227b1c5911d1d3d7e2598f610ce219ec01e860d029204f42548f5e9ec30b4c167814505222d6c13c827b120d00f65ba82d3059e00f40c284a916de3d840a282910bda2d6a7b0c6710cf61832259c149027a040c2598f5f830a00cc07d4f5d96de18245ba4f5b85a60b547acc04d032519a639686688b2f166c2cb46458c3a19127abc02902e53d560a781229ea712c417f4f5182ba037c235866d07b93d3e2e683eb0be5227e047889e9e9b037c07d4f4b822a18c42074f498d4218427a3ced105c10a66083861d05313d1634a8f4382ae11927a0c5d101ae096a778c43d056a3bc238bc7170f3d3cfe2a0855e9e7b173c12d4f3b89ae25ca75dc4d91d753ce62e685f69e6f02fc05d814c9e6b10c4219842b11bd3ca614580f89d9f035c794471d8e3a1c92281c06f0a060742501c1591d9d27e60a78685140513be3d089f889db13b423c84ee9ca7053c36386d91ca53c660a785c71e313cce0e082a8940f281c0504f3182a63c623b0c7610f313cbe05a822e9e5b03a41ee4f2b81be0f72794c5d104b13c3e787875e9e4f08d413746db8db6048a778c1070c3a3bc40914f2582120fe237ec3090665002600486fc9e47071c154404b8062012c00f4035806a196a790c4cb06313c7e23d84870b85060625981809e0312942e14ef38f721572772c7850f293b761438e829d4f0b7c73fc1230db21caa737c08b014137f62ac82149427070474b429b820e0ad414d4a0f8b2232aa504c4db00be15743de86c70149281e36286bc940714646fe49f98f6a157a4f9c4db00be39b24f5c30906cd276633686730cad271e34d86270cad0d963ae8364933f176c34049118672227e2a283648b2f165c34041f58a8a07d241cc72b0f3611920a2c839113e27cc0a28a030af615cc2b5837513f224444cf8207010124460a7808b01421b1439486bf0eba399c2a287db03ea0d9c1b2830b0672281c504891113d6098450989858c4a110432b4911841624444c28189036e271c4ec85e30d71280e44f89f31406283c0a28839113e053c7378a131cfe3a344f586931d4e261415b8ef302623b92753c693029e244476e86c10d8a1b543948a0b05c2276413a82770c4e07044e382a902ba03740828ea69dbb053c02f80a49d1b08140404e7f9cde284c5078839113e053c4cf808901421afc36086c51cce1b543948e7f036a3a344f5869314160b844ec82751d2e041409b813f1d4f047c06180fc9d1b267c5078839113e0514741814f0112028435f8e67059a24447268f209cdf283c41c889f13e6053c34285191bfa267c040820513d60aec74682609bfb02242a18e6e9417041c157812284c30aec76e41459072227c4f9814f141610cc6fe8a0f0af615ac0a289eb0d2a3a2c15b82cb130a1e641038f1e828b053c16782090416267c48889850112028435f86c51cce1e6478c82cb142619840fa87db036a06dc0c489d9138e189c74b82a5026e051417382610d0137f6219814f0d2239a46fe87950f32016c36a86c51ca6028409880890fda267c0618f2313d63c043f282b7055e284c13a898513b207047538e969e47053c2198e690f321b140508089133e04cc3ca86d51ca61ee43cb87131bfa1a441028911130a147415e855f0aba284c0ad8665034e06bc173825b1e430a1c4e34f1f933e1b1478d4f1d8e860cca731c2b51cc53c6e04480a09e3310d434382ca9e030aec780429b8c3a0a6a78bc503039d1ea622c87a89e2b) (q (ReplayFast.packedGroup 6 0xb3c5108a1916660abc454408385a20b4c07c833f166e020c5aa8593046e003c00b820f00c22b4a107c32b1689029e01582d1059e0bf439b87330da238f4065852705760ad451a408381f20cfc1078b3708e20b441698237001e0064041848d16a1020e07c8f7b067e2d0c1078b3708e23dd457d82d105a608dc00780a70032005c041823b1665020e1d4858305d21f043e387a70ece0c341e380830a26124429bc1eb16a1144e01e816309e2120c23b8319097a2cea238cf7b16860ea42c182e9090e11f428a8b2908e22d4429b85a50b5a1f043b3838907ee392c59f84fb0a2514de2388b511ef63e0457d848708fa2d0c1d4858305d214dc2d685a58c6a137a29bc7c1006e1454594851309f62cfc038848c8a2700f40b186e109722d342b781eb0a6d11c62438515165211f42428f7b16860ea42c182e9007a058c27a847100062ccc31e81db0b5a144c3e087c30e6a1b8471e82fd097a14841ab8b3b0ab22cfc1b4837888e3121c28a8b2909ea11f42428f7b16860ea42c18b330c7a076c2d685130f861dbc71e838908e239e2248c5830921144e174803d02c61ec43e386dd0a42169425c85590bce13945a6449187561dbc39a8389091211c61fb83571c962cfa19fc2d5059e08fe0f4820c84270794259420f81f2083c248849d17a638fc59b420f81f23dec16882d3041e124c19f8593046e08c411f8241014e2d0c1098afa867f2d5471f8c1e84270eac0158493093211bc238803d02c60b441698593046e08c400b823f169a2d4478b8b2901921b2c3b3830d07120f1c1fb8b57167e019c3568047036e2cea107c219166e2d8c11f8bda81f33dec10c803d01f2128424f849b178a2d8c5ed8bd7047a090478b8ba117622c1c5be819d005216ac0eb8f570dd61b3c06483a1179103e619f821301f200b47bd803d02c60b5416786b11ed22ffc2d38513041d169e7bd8bff075602ac016803d183e169c5d5819d1c45083e107879096bf13d4291407f802a01fa58ec48508fa13aa3bfc7e7132a0d02372c2bb12411ac67b48b1c8b57029c7c245a785a20b4c2c9823d04610cfe10980f917a60cfc5834513875a02ac744433f8a262f5c19f8bb08a270b54167856f0efd0cfe0148f7b178a0b4416981dd02f61ba43d3823b16ce2f6a11dc3ad0b0638da109c0f91ef600f416882d31be63dd4797857d090e08ec19f8bd3178a2e845d88515033a2df40eb81750dd21b9c3d38e3d1762075c5ed82d5059e144c10981eb17ae1f9c1cf8bc88a2715642b78bd70c7a13d4290433f85aa0b3c016833f0f921bb457f433f85a60b44797823b1eea11f42428df31ef60cfc28985e70b4e16ac5cf85ef176d16ae2be85ad0c6a179c3f3847d090a137c2758c1a89bf11f424384de8b4f13ac60f451585a20b545de45139ef60b4c6f9833f05a23cbc11d8f750afa16ac5dd82d10ce219ec167861114910cfe19f83b507522fea26fc1eb0a710cfe603839d18290bbe2bc837c81f33dec01e816305a20b4c0d084b901f20ba401682ef1be63dd4797857d04760cfc37186eb0dd21b9437087350f4e1ac419484d315ae30545af803d0972137c28a85a70752144c601451585fa16ac28a8c2085df03e4177832916290bbe07c802d007a06847bd833f0dd61b3c17783c106522fec05580c885df0bbc5b882d105a62e245b3c59316cd0bbe016803d03420cfc1778ae11f050bbe01e84b905a20b4c05583ab05de2d9e11b8ae1801e006403e42ef8afa164c174803d02c61b8c3b386e1071213d427d83f718422d5c5fb40f99ef62f14177803d0972068410c816305a20b4c16a80f9045e3cbc1188b63014e0064583857d090e00a41d681d3067e2df437187670dc20e2427a84fb07ee2f5c5ab8bc081f300f40d080f902ea07542598b6681f30b5416786e90dca1e9c35880f915c22b5c6fe8bd7007a12e40d082d105a6137c7c48bdb0b2608dc7c7c0191a7d03e607c8ad717ad03e601e81a10972016c37286b10dd21e9c07c84df1f1b15647c540f9829204f47c48bdb048208f407c4f899ef62f142f68583174208ec5d88f89160d3e2e16a82cf04293e261d687e69f0f0a540004b598b223a7a572c29516f900f601e8b5915c93e160558f8385a20b4c7bd82370b26301a7c0c0a901562cb47bd8b429efb120c29a4b6796fa075c5d84ae5807a2d9c5724f7585a20b4c7b6c0b5046d3d6e31f85ac945709dc5154e05876a2d125f3c3ab07820ef45a18b5516921644255864f0b7d2d8e16882d317b63dd45c64ae595ca2f4c7ad8af316c60c845f34bbd80de074a572cbbd15ca3d6c5704ae596c60c7c7ad8ae4977b2d8c193832d17792ebe16882d516eb143403c81d296e301bc16882d503c207325b3c03d05a60b545b3847903292dbe27a86e096d7120c1a84b67807a0b4c16a8e090016064a5b1c2d305aa133c02c819a96bf2d7c5b18c150bda30325b1c5f10bde307a5afcba7175617ac5d74b5985a60b5474d4b578a02392a593c01500f92bfe107817a95af0b5416785730eff07ac109448d83d6020a01ec48d15fe2d645b78f6d16be00f45b1831d16d500f62468aff16b22dbc7b68b5f007a013c56b832b16d500f65ac8b6f0986123457f8f6d16be2dac01e83b516ea15b62528e04807b2d645b784c3062e0da45b3831916d60f1c2468aff16ae00f45938f6d16be) (ReplayFast.packedGroup 6 0x164408cc3ff1d1d03e610f821d08ea001c0df40cb8d1e0b7423885f6818b1c1c37140a782a23a9a046c0af0b160e22004c0a7010600245c58bb1160a00b425080a91ee21bac36780c9160a0edc5db406986ae13cc2934065807a058c16882d5031e063436f86ad09e2018c0e94009814e020c034800901062e3401e82d105a60b545b880f916f900265838029171a2b3412780cb00122f5c24d81dd1ee21b8c37586e90dce384438386cf1c7a023438f80a9007a0a5427a8065043a06ec0c480c4801302a4014803d02c60b4416982d51e2e2df40eb829503d60cec3f8898912ea2f040c6806700120642065cb0705a218d40658bd71e2e193c5be8bcd03ae0a5408e81eb110d032e0148acd093607747b886e30dd21b9c70887070e3e38f4032808d96e22df2032c0a9007a0b1414a84f5037606fc11182c10586087429081f303e201942c385890d26046c12a8e7c80d300b425085ab0496093c7b886e30dd61b9c39a8e3d00d22c0c065808d0d960bf408c82bf173a12ac1e38b03173204740f5888a857f046417484f506ae2e4c03882bf07fa16fc31a8f8d0a410ff623d84a506a22e6c1b4831f17210afe01e81630afa121c3708351097a0da45c841198c122e541948b9a811b00b42508f710dd61cd45bc808d175e3c5c17e8b9306ae2e72065c1d503ae12cc5bc4069805a12847b886e71c7a1ba438f86e30e0e38443768069019604640ea81d709662c0208cc11916e22c0208cc295023206ec0dc8475026b001c1114119852a0ba456b8b2109ea04640df80070439046601e818f04ae09540f881f3052a2b1c0b182c509ea06fc36f80650b12046429082c105861a4c0a88e7c823300f40c48295023204d415f433b83d612ac2808538826b1a2401e818f04ae09540f881f3052a06445868ac702c60b4416284f50c8218e40df86df16321e94032858b0e8e04d458883fd02aa0ffc421411985a20b3c37240cb805a12847b886e90e3e1bac36786e30e0e384401e82d1015202340eb8295043a088c23a81bb037e06240f88065051a032c49580c585a20b3c37280c481970edc13a86350586046c5678536811b2dc41db8b8280d3128401682d5059e1ac437c8aff01520ba401e8163058a0b4c16a82cf0dc61bac367873501960bf408d81190dba0abc51089ad04aa086c0c7818d0dc21ab4278833b011a14540348acb0d791b7601e82d105a60b5436e46f9807a0b4416982d50df11ac601e82d105a60b543588b010df30a5436eca19134e062449246b1894200b45d784b31e2e2c340ea8b2102f60d5c375873505f916ae16885ab0dba2c0c4e782950d611b76250802d05a20b3c4e789e1055a0abc0bd86eb0d9e03322d5c5ab16061b2e1db8b948b5716ac35883ab07820ef41db86f9094200b416882cf0dba30440ee84f306ae05ec3738e3d0d96149c4bd82b112f91be678b8b8917022e1c2558f5e8dbb2e0c5d78bee8d9707845c146b1894200b45808baf09663c5c28a8b0d03aa2c84278847b090e0d5c0bd86e71c7a39e42938f61164916ae01e82d105a60b5407c44718e5a1f6207cc295015b265c05689bc814f0b445998083165a2cdc07c80a716e22ca414a82d3137a00f416a8997015b062448240a796662cc459680a715f6091c5aa849d0b0a38140568b29175e12cc78b8515167e07545a884f106ae18f473c85ad0f4e1eba056cb31048e2d547028585093a2ccc14a8471015a16ac2d687c10e0e087c599829516622b2401e82d105aa0b3c4d38a35116607c40a8828d0a6d16ae16882cf11660aec51a4471852a1614111870d0e121c1c3b786f90f8216b431a863d0c7e2d445a4847103222cfc5ab83f707fe0e245a140a7965a030c053824e8b4f088c38786de814f029c1db8b448b4b1a3c2fb87d90e5a0b8229bc03d058a09540c481350e560b4416789211252137e34782e0891b2624107c975031223c2053cb3305a20b3c05384b316520a5410788b3056e28d2238c2d1059e11c445d82b9115d11c616882cf056e0af451d420f85a22632053c0a9041e11d4237857d0b162d0c29b8b3303aa029c1ad835716922cfc1ff830d95c20e5a107cb33015207541868b29052a00ac174803d02c60b4416982d504461c34384870f0d9e1be410780cb03222d0c08e8b3f16920ffc5ab8e4b1432269c5a884f1031e126436f430d975e3c5c28a8b3f16a213c41ab8499014d083e59982d1059e1cdc3b8830d07120fdc10785b914920fac5a2420f8a6e1f141ad8449169103e607c820f165a00f41298b3316e22ca414a8512841f083c596803d04a609d416882d3059e2ccc238824d0b72286c51182af115511c601e825305a20b4c16789bd137e0a541568b2903c225e2107c5e7091a00dc1078b2d007a094c13a847109be2d0c1ce8b448a270b4416982cf142a287415d88a289bf2d4433b8671028602dc2c8839709be2d242088baf1652195c16882d31666190414a8a1c89bf164405b839716a20ffc59f835716660b4416982cf0923229c50f82af142d1236596803d04a609d416882d315f60eac1e08b4316aa1644599824b137a170c14a847b0a2a2ca2107c5e7041e2f9c57d420f84ea00dc107847196aa0ea45a1824d1bfd083e255820f16860e8c5a483c78c9e137c2df420f895616442df864f16920ebc5a240f9965a00f412982d105a6)))) (q (q (ReplayFast.packedGroup 6 0x30c2621cc43035606746274c4398863192671cce3035e068c0d48cee99c734a467181a719f134a60d6819f1a51124e24c84931a45125624a849b09423712684c1d71a11362e2648e58988706846214ce79a16339c0d38c349a5f34bc6398c3303423112697cd2f19fe069c6724d2f833e06b46974d7d8b7213aa6bbc24701f5349625f8d21894613a268bc927055e22024c5c2af13152926524896e99c3345c0d381ad19c1345e679819f1a49344e6fb8100818316740604d118052309a25bc5bd096d3426033818c9a0719d433786569a031a442c34cd1883a2a124c5c107014d19fe15782b713150ace1598a328cfb19fc33e8cc79e6e0e4a610cb0d09ae161a60fc4d70ac1306e34982e08abf1a4c2af4c079d621572601c8391ad911960ac869508ca39045014bff8b72183a5fbc5b90c21292e3df8ed2879717341e548b594960ac415d88b49497292c15788e8949f186c084842907f122e652782b1057622e2527c8ef055e293a00dc67900352f9e21882ca97a7200c42a4bcd8a0a0dac1a648039006201415a883c955310f421384391551200e15882bb10052f260ac846495ff14cc24546398d1a17341f48638818303041cb46518882194228ec2250a3a0a9a023c04715fd2f060ab8a1494371a3c50d4bbd90760aec3ff401b86de3caa008c011003601f2593c00b164d29e66b18d6f063e356a51bc8c1146e0ad453c4bbb856222c25c9cb9313d129d6346868f14e92eae5d58329065e319a5d5cd83065631ca5cecd951afe0cb46374b9b898e0c4a5c3c5b51d5d298653083eb170d2e6621e8429151d270e2e689c29727227415789d69723373c1908dc0971701b4035814c8a0f141c0e84b89886624f2208c67908223caa5c3c3e314cd298653783f114c1104626384108a3b04fc137451b8a3614744fa4b81807238625aac4bf09d11f4e05a8dec882310445aa4229850608a2136c15105761f4c2388b5a81cb09bc13680e51cb12de611282a696df141c3864b678cea19bc32947dd8fba190a3f2c5530fc92d6e34185a30bed2c66668839d198d08a61148ef88217187c08583f88cbf34441908d0a8bfb022c58c45f98bfa197c2fc4b55934e0c4c18b8e271e992d46158861d1693168c32143d782a62012071c3dd01c60f5a58cc0d70616174458c4b4385f60d8259fc68d08c92cee00c801701312cce1128748965b03a41394b2981ae0f32592c66f0cf21832590c68d12dd2c667878366870f10d415d838681c7038c1cb441180160c5a205c4110816043c74f4b118f661f3a586c69108c9285e6d08a16960b0cb41938d00960700b417e4b018c8218f46bb46378c6e1e8257fc4bd05d51f161ab87c495f70454086839695af03a41384ad3805a05e2567c3f10b4617f2565cf770dcd2b260a882bb0fa504a63c28724824f3cdc1cb4125824a04a40934ac78782185a524c93704f2247251dc055033128563468a14946b045415549bd937a345c68683551a41288e02c8e58943b11c42fd43fd8b9e0ff250bcc9b1be231f24c3c159142d1d7e78e875e8e7f1ddc39f497f930e14644bf4a1b82b2285250cc30b079d0e1e6988e41070d285e34a8839070d28561f986398c721192505c5cf0bf526f64de8d0906b2340a4dec35706b6344a161c04f0585269e0278316932f00540e8425588fa11e412e8255002e08da062c58b01891e8e20b87a287fb1a0c1fe498d82aa3bd244bc4bf112d1f1e0ab87c68c2f128430b497d805205e21c4c2d1071101a624c806892f7056c7944911811e24424bcc1551e3525d60ab8e8a924b108c75e48f1859a393214cc2b5053109860a882608f23057472f450382c21e42059c1e101650e1e34a838683cf079c281417f8d3a05fa45dc0b101a522ce2f18f2c915f12fc260868087fb0fbc1fe48a9838214523b0c2cb0ec20d9a451c0570629225e27e84a30915222e263831680a7014c0a64887807a06840ce8baa9087210c1ad83571b15210e6c083591af91fc6157889a8fd30abc44b47638a82022c39587290d8e1d8c3dc8ef701451f962a7848a8f8f02242e38e688f871a543f247bb811615041b347b182be1aa423547af80ee101c1a94617805a185a3d2c6970c191e8e1f087df1dca117a3b8c15101163a8c505441b883623623b7c1610f2239dc3dd4737805e3aaa39ac0ab01930e84064471f809a0d120c0c1e903011c3e0b085a70dc2000c714470d80de0742384c1d902f5115622a845b06ed1be60b2848f16dd1b96383821e8dbb056434a82e11c8234c2368c08b02ae1b2e78380a28d7b0a540c846b18b2602d4120823481f3128407c46ad8fa21e8a31cceb70bf512b625683028c2f0bf478480f883e307c439b45ab8b2608d20fac08f03e915f62be82e08b131a4473485879d6215822becec90e5114e6789864285ef0bdc7354537887a053c34282bb1e163a9a20dc8df0836235a28ac631022a0aa2278c0591db10ff6226842d0b461fa475b85f6878f1a7c30a43898d32185a19dc0a90b0a032473a82228587130c18b42c18a1a0d4a15fc0ab16b5095612e819883e711246f041f18da203220e9c0df07b106ee339866d0b7a194a07cc02d02f503160578223018a05ea000c00108de05d43718e110e0e03e2000c21f00021c2c3748172831b00a414a80a9037e1bec708870b0dc6088c237817a8237) (q (ReplayFast.packedGroup 6 0x11e423d8acd181a12a45a289970c2d2b361968aed063e2d745f1499f87520eec5fd83ff1811265e16882d503aa07640e78b8288b311644cf49898b2e08da096c1fd1cb102960188f0a813f027c09680a48f971a2c39387290fa21ee471385fa8f571a240848429014d161e23c84850b8913e60ca81930906265a27bcc071cd1049e04b8ec9024d13be0c480890a861f6c78280a2843f161414a821e88eb16e4309446d8bb21852162c5430d22161c735425788020e42107c3811ad506e626c81b082eb11e418c40ad9166169c51140038bb209ba000cbb1041e00040f08b7c8003000414a800280030004001c0831719000610781d5067e2cdc01e81b900062e840ce825302ea11b40004003837202b410781d5067e0b5416780030f5600240f5824717ae08545ed84f50ab23bd2001c20f03aa0cfc59b8707058a11b423a817b0006088a0dcc20f03aa0cfc59b803d0dc6384438384ef17420b1412b84750446087c0038189037113be12986e50006087212bc6e304ae0b163838e11015a083c0ea833f037e002400382471b6a088a12bc6e30e0e00f423a84f709f213d410f8257059e0b444908bd7159a0b142778573124d13be34984ee815b00f416882d305aa02b43e5820f03c22b923e5c20f03aa0cfc59b82d105a62e345b18f791e5e2f143e58b06841f083c0418b8d09662b92107c989007a0b4416a8f61041d262616982d113123d865d8833f166e07740eb8bd702fa2df2572cae517610b0e1b482c29bb70ad45194db58b0a2f6a66cc03111752c6658c8cd91b7a0eac6ed4b1996320edc1d08db49eaf2bfc3294d738b723d5a6b4c8c9151a10d45434cb5860235cc6b483a9075a356c1818cb49e4b00ec03e4e419cd6390460d4a0788463c923c2c089140d1de63c287788aab0b542aa86809e2f164474944578882115a089c1131ec11b6e0178f1686a301d41a846438db6190a7c4c2751d053e1608a8631054d384e1478e129f07130c5ae4f8188e217d2588cb110be53dde25285be9ed30a3c10a4f61821e007a7afc28d01fd3d5e34b828d0c213d1e0a084129dff045477f4f2d8c5218b42454f298982176c2454f1d8776302a3c0c6ed0f0113ee229844f00ce13ec1764f0f9e263c3c21f4f1b8d3e175c306443f889e113421f4383889e11442c183829e2f01c400f443f8c7610fa789c453089e13cc19e4385889e114405583849e1f1dac3c64f0b816e007a110c58b04413c1e20183970726176c7954f038bce168c2e08de89def1a847504ef58c7a125c29046e5833a094c0b980010dc611d43724edf8b6216dc3f24c3785a6176434042c18d2627ca03cc07905812c1602c8ede89c3138c270848a8cbf30dc582865e9dbf133c18b4c37987e30d418f8c369db7177c1ee44eb890611ec2754ed98b2e08c2710c49f1c413b4e2d181449d9316642ca86809d7b176c340859907bd3ac626281988b1b163c2c68680857b053c15e81229d4b055415cc2b905bd2ea60aa8eda811f023c7524ba797522e9c0a64ea78a8a06243ed4c038d2a300a751c15d0d361d24712846b08820302601c15918053a2e2ea85d309152bfe2968afe8a5f1a7c29785d30b62183a73ac1551ce93a2606e815d0bb212bc14480fd0d623d2273cc28d09d939de1448d049ceb3d1c0514e6b8d223d0a478c34906e51c0626c868b0112393c38088f09c9b175c0af828f01be3cac3c88e3781fa00c46954e298d163d0c3cb87990fa21ee42f98e278cca1582711c03d168a06846064e0587a6015c18c4dff8bae0f726fec38f082527ce2a1808913e537c61898b9b1bc3132c3404dcf8a86307a6e6c15505bd1d8e0aa86930ec60b7a0fbc54303ee1c0460fc68b183d36867a380a08137055476f809a9afb16441c84d3d890a139269dc4d70bf534b676f80a499e733cc0ed8cfe8bfb15042fe4d2b809e0182694c95909ae255a50eca1d05c10d36284834c98431a2c6104d2582b60b9a691c5b90cb1347e33986490f4920e634781591ada0fcc41c40cd89c6138404240c7819a000c0634d179bd20c9c6e64875856221d2680c36b0a510bce1798d16946f21dc49d82b5124123b615888ec916b22d451b4b8789b6157211dc95907c625820e2c497047504460e28110892712842494a758d1629d256bc621170d289e2a28f02845317741144a238bc62b5a2d3c4cf1445059e0b385a6897f19d433784bf0aca34043294917922e289c68f8a5c944f09dc13e8a269a3f09ec50f4d018b7a35f2586cd011619222e1b7888a8acb15946924d17898e122a520c68d08c1263e0d886f10e4d222644488789247296c52082af11a1222649182af125919fe4c7867f1111334e3f58caf076e0e74669478f9b2a34b40d08cfc8e671e3c3994aa5884e10cc5524d1594a60adc4644cf99a5633ec0d08d82923309e448c4a2f84ee09f45174a3f855e28fa626cc4d189f313c0d6819f1a75132626481948abf157c60d4cf19a2e24da48bc947125a09e448b4cef882a195a628cc9b1896068461d4c31986234f4691819f194530c66188c4103423142618c1ad18612e765d58b9c99db157c769491b926a246c13c896a99d3137426d8ab08abf1efc2af4ce38772309a626cc4d187a06846504c4f9a3e069c6764c439a2a069c6744c3199e2069c691425d84a209741274c2d99c6310c61f8c2d034a) (ReplayFast.packedGroup 6 0x1f7a353c6250ca905be3538e5482db05bc0b68ca696fb1a3c73a4a198bae3cac06f815b051e38dc730470b8ce619b438582a68eef0c2c3ae877706ce199450c4b15962a3d12386c50b0e191fae0d381ad19d51f762ea84d08a7332bc3f58cd30fb90b6e344853905b52dd634a8e7496e301f471a802f1e992d8e1da839f1b610e6e1d883af073636da5abc423087610bc55e4b45856a27b2427c15302a2053c427440d88261034312844a967f281415d88948afb1a4c2be4ae58ba22b9259bc69717fd04e609c8e54965b118c78287da9653160c1d48e20962b37ec23141ed857607b2583c541183d04be1c083cd025e3a72576c6271d5d210e4218d8d1b0a0d546cd4ae587022ca2569c36306f52b3663f8c8b063e3282526c4dd04f62f02090c2b50241276e6678cc3074236c24e4c39b197d1eae15d87aa932b162c4ca49bf827e03f24d4c4d91c29267e1858a268e3b0ce473242998e3a0a624cbc4a115a526560578223852a088c70081908a27361c18f8d9487171144227838a8a03144c28048ed9d020882291c4f306ae148a45bc4a102ed1fd6339866b0c211fce34b8bf68fbb336c1d58ddc8f1719cc32945c782ae171c1654461886a054c34383e1124a3b94230475f8d16022c2a084d91cd91cc6132819885cf056c14382e68e1f0a2c741470b826e3952384c6c701451bee1f98c208df31ef437bc6c7013d191615a86448dcb11041bd401d9bae36e41d48de480270074009807c8dc30c9c6d146a3812e385a001c2250005149e30d89250d06168c3c187dc8a270aec7ae45019ed63d7227ec43b119d12ee25d896b07e2255225dc3f307da256225cc625072d12ce2dd8612895b09c426585e316b912563af8a2689270a1c511448f8562191220cc419086610ac46b448d8996175c5ae448989fa13fc340438791b6299455583871565120634b861488ef11dc45b82bb149911de15788ec80eb16441cb407380e601d4287434d8cf219bc30a4341892a124c686848f1a150cfe2d885b709150c1e09d80fc860733241d88cc285e333141dc8dc6857f29641f78a52852f0e8415f4135852a04d40df425381be09262eb83da848b054c20e82ca848709ec4df422182ae2cfa10fc5e316590876284840506a5084e764839683e301d41b6834e83cf121423e84e4838b10141a6418f8af213b20c2c369062d060e2ec8e768303055415b8d2c82fb3b4404f41639d120894257414b8b9a0fac69d414383b6149c37b8190811b041c15a812280d31a8c709406588f6121c2e240419756285a002cbb7000a00047a9808d162a01a416882d305aa30540208b450052127c0a18f710dc61ba437687a702fa304431e81c513b61fcc4e489a117f63dec5ca80a90b0a0a540324143800a000433b86711dc2194a020c069000a0104000408d800a000469c808c80cb01945c1408d982a0b440348005000219dc33882cf095a3044329863d13b627b415788a080d32edc0a58c15011a2e547bd8bfb000a00040a4813d02fa304431e8163162a01a42c183ad028505f60028ee1000101a60348b4482c73dd423e8302829702345ca800500020b441698593046e003c7034143893e00a42d689951ee102360468219000a00040b881430296058c7a9824e82c72edc5c1829502e2001400082f1007a19dc1688671095a304417f8307093613d47a984790902129c7ab8c15181a388c2c2863d09721fd4387414b83c2050e0a184b31705050e5db8143007a0b4416982d5052a12320a1c1dd03ae30440be8b8280d308e407e4005800a30440c18b4515ca2e545db8069005a12840028c1105f200f40a4814b027a050c16a800903ce2e0c14a81d7018a1b945fd8ba7016e046e1238dec80d330545a28bb7000a304416a81e717062b945ca8585005a12840eb878b052a1b8c37480c51c221e9c5fd819117de14045ab8b69133e3d6c604400585f200140418b94800b001460a8b71170601a437d870b02362d145db8295007a05240a5813d028606041248245162a2e9c05482530439046e0348e110dc62dc45c18499005a1c22034c069011b0cfc5a2406996e22e0c0ec8499005a05ec3738e3d05f205c40048037000a305404680691c1a2fba046c1d9176e0a5432080c5032230245fd811b17dd00165db808d168a00b400283a917f63dec5ca85850b3e126428882e9007a058c33b82d10ce20b5431e81dd0682194c37186e70e0e38f40348bef175e2e0c27a8295043e1b840c789a8811b00141d48bfb1ef62e541e08b15016e167c288803d029219dc0a58671027a050c3298bb7042637b45c18243052a2e9c1298512800b0b4416a800517062dd45f783570966084c0ea861716890016046800517f6265c1ab8bef02cf00dc706408d962a13d424c82f905d200f40418b950b0a02a40f8848906ae0d6c0b38bfb011a1f040e28bb6811b058c38387670dc20884111808d030a12f425d82971dd61de477d41f1815200ac0f841678152161427a849905d200f41ab835b17de302403883ff069e0da45f184bd15da059a002c0b7000a0d5c1ad8bef18120ffc5b48487072d00167bd8b950b0a13d424c82e9007a058c5668c0d09721be423b87310e160bf40028bb695db0a545db4acd959a38fc5a24997959a2d141bf89971c752b9617c8082959b076430b499797f60ea40a4867b07b6))) (q (ReplayFast.packedGroup 6 0x1a02297c52f1ce11fae62887eb1a6e067c68d4c45988a06a40d18ce4988b30cc0ce8c44835733d40d58cff035231ca0d5c1ab035e30ca67acd5319ea06b462e4caf8ce632ba7b5c0d1019e007a59bcc73064631a2256c5a7095914be29785d5166d3b660c381951a3300f468c45ad8ef23bca10fc5ad043d165e7208eb8855b0ab415b88b085530aa4086859705492cc61128ed8951f10645478a870846233a20cc419166110ae5c48879085621ea5c4c42f1711372e6e58edb0915350600880130ca533ce67981dd19e607646a04c419ed6310245dc03711753dd62d189309ee3220c439827910ed0c6e20b88e680af015c06f831a9ed73dac62c4c2f9ee230bc0ed8c329ee307640ee8c529887310c61c45bf88f212142df4f379e6e307a7b5c1d718e9115610f8b051165090e22a814504fa090a48fc91f127609e44b94f618d32194a7adc59b04993d5e2ee8ef8860f051c1834f4b87a21a027a3c50f09153d163e887869e6f00dc07f4f2f8d1617ea66ecea519b93cb603883729bab0d546ea4f298bae1fca790c6790cde1842785c4c31db5177e16886810c5e177a657c50f195d3c26339850f0bb93c1605c8596946b18c451a4efb9b6e3a7a779c05306313bae2c685c308f21792773cd3d0325080611282009dcb121474f4edf8d2e30da76cc2831df13b2668c81988bbf18ac245445988b2177c2454ec19b6e3af66d18e9e9d6b0f041df8db89d4b0edc1dc83b31b853a763bc83168bbb17842ee848a8a1314243404e8b9c0e184a61dc4870bc917c630086070d0117b661d8d1b065a341a1eac05707a917ae2f585ed1b3e17bc6ca45ed8bda17c46cb4e7b9cf6360c1918d7a9cf70c741948d889cef333c6c983bd197939ce34f85b31a9f322c30745eb9aae354c2f58d4e9ce339ac3398b368e6313343984e6d881a110a735c5b91ccb1a5c3294e618ce619ac3074e1980763862720cc8b182138de67f832d186503be07b80ef1715389e07b80ef0299388e1e386130956322a70fc67b0ce218422cbc5970465386e2b48b54828713d40a1498f931e0b8270bcbef116d0f561ea8f209b0f31bc1908d869c27179c76983ef085a37925f7c27703122fba706c2d301ba0532700c515018118b61a3862d1e8e0dca09cc225027137f634d844108d535de6bb81009bef0f4420084031bed37e601a803f01f537de340805311152d2621d8b489be3057406f80fc9bc310441014d3d80aa01440a649039a7a16fa22ac903028a09e4483420188aa0802029c45500a51de622a87789baf115476c448988aa1222109c4550425262622a89888aab11542aa4cd988aa3362663c455198d372e22a8ebc971711545c54db788aa3b222c6c4550b1936d622a8df0986f115461b48bb88aa22ea457c455115d0e2622a83888b2f11542cb4da388aa3cda025c45500951b3622a86cc9a33115468c4d9b88aa39c2608c4551821363622a8e1e8c5f115431740eb88aa03aa6c2c4551c3502c622a80b08d031154340414d88aa05325a4c6831691190e083861d0c8535ae64586109a7709f45354d2d890a11f42744aa387ce2a8a0b4c1e902d1349e24285c281a7278c18589de806300c40694295898a13a2062c29501892c0e26b84db1105265e4cb84a11e122c0a515c27d1455344e0c381829353173434589a880ff00bc03f806099a3107421a8a9096632cc42178cd09663233420b88c8910f0fbc75a470b851217640c18615098a3b9c72c8e3301fd19561cb85910c421952383c27104e60a0c11a445b88621f0a093c55708b60b5409345538cf219bc2a9854f0b66184228ec887166104e6140870b0a3a09bc33581388b6716ec2d9848a8b5b169c45941358b0a125c31e84f50b5a1f0470887070269343635a8efe99d7175c3084cd380b603fa094c429025102360a7843d01191f1e21987c6857b1b5415e4cb1894a1712029c05700a52de608a863116f10a9e08a86311e960e5415343658116055478883390143028433083650d7d0aae15b8f0c83772bfc0e381bb09150806155814d040232c2094c1091d3a04a45644cc38c4a194a572c3e108c91de62638de0867f1de4572401380260cfa57fc01315fd029600980a48db7004c36d4cbf80263cb2657c0131e51044e0098112819b004c066452f802614ba645c0131d1530860098ede89c3004c2704c1f8026344a3f2c0130fc9225e0098896982b004c6e5404b8026012a2a4c0130a9130460098e728d67004c359408580260212606c0131bed30260098df8803f004c00f448b8026122a603c4d71e9d2d3601485851c4112561858494966300f45a681a516612ffe0aa82e097071a245c14b6387622d8a38ec4250e39123e344848e949b173c526450185ae14020a5c68b02952ea60ac8e408583055416048b781162ea200dc15d00350a1601688b680070a140014bc98d2a2f2212bc59904ad2fee0388f24821f043c6fe441180260044760401b803610425a8c68916a12b3e3418ace831b075c0c64aa588722a925fbcbe31ad92fbe0aa86bf0d8a399c39487db0cc20b824c2c69b13092f8e39586c712f12f6e0a98e7a97af037413940c58b163e1c0624bc582a23c525e0c0df1bfd2ede3448ea49763022c73a4baf9a4e06846b74ba782aa306a5d0cef30fa92e5613e84d90af92e3621187de97070ac46e647798ef2) (q (ReplayFast.packedGroup 6 0xe6e1cd83a307760e921d1c39b074636fa547c20304291efe3df8c1a91b32e8479745998832236454742a584a6389414842a38a2a0304151401d803a2d8c6e1839d1bbd0a8e15282a30b322bea55bc4d91c9d238e547841f0872238a474c8e90842238a1dfc3bf1ad12a966878c85033e34d23c2c2cd0f091efe3df855c947f27844198a0102fb05f45d344598ce619e433d84589443073c35d86a2874b0e946d749199c023de2455c225166219cc15248a594b228fc46745dd8bba3dc2159ca2112310ab615682b311791776452827d04ee22aa2d7caa5002a005c2d744fd9a3613f454940cf8ae6033a1a3c3470bb92ab60448f18945f12a41284a2d8bba3412515cefd126506962ea81a492db0db40a64943960235e431f8d74923730bc62048a38a0a392a25bcf5b155912ce0358f2c881b30a41e08c9e871b2ef4417430f90361ff415d882283472f8c5ff414992da300c49d40cf819e15e404082070b4e285c1878579019e020410381490416061c01e84b50276068c517430f8af2033c04082070b4e0c120d1c15d1c1a3b9a0a4c69f069a3a5461b8ed88207081c2d340cf8af2020410580cf0d3e3e1c3098e950c2a175c07f813b020630b40a4837502ba36d40588a1701fe12d46f6869f0af218542ea8e95002202042598e7313b63c8c43a8baa829315e434f86150bae17540a4830e819f02041058579019e068c3c884b5027605741ba8e0d0202228c50b8a61071a24641f8823a871b288413b827d07c628b20d1c94318c9033e04082070af2317c25a80ff027a34ec0d180cf1a0a02b42f0830f956e285a067c3770af615ac1058243122e246c48c8a17019e0bec21583691b7231e4221844b03c207a4187840d071a189425b8a2a9a7702041058207145d317e2bc8c6518be12ea5c4c87b126225545c487c298bf317c0404c659c1e35ba62fc1e91859250e4a18d5f065e317a4a1c329065631924a0c943125a21e44a0841d0f8534de5c5807c999f232452982af147932ce6db8390956f2c9c18c41c9839201f2556c24d1eda0942551cd871afd072603881c90a1d28be25d8a2f015a2a8c5308ab704fa0f8c5564ab79a762ada63cc4431df61032565c1e904a105de5658176918722e44614b57807e03fa582c01716ad158e2bc895284e32c1413842f381be11642b186791e2e0bca625c32f18f10f561ea837282df056c0b7495380d2085a0a4c14912ba0f8c4aa414987ce0fb44a9413d827a0524080413b82763a6253bc4c31de528be51083ed07e228bc53b41cb8396080a561ce630c59288e5618cb307723582138ca230626228c26582708347068c6678c4a839f155c0e741a58bae0c620d1c1a50346326a667c1af034634da51bc3571ba1073e04b8202839b07e427c820d0272073c51b81cc89f307e427c4cb78d021de42f24b57802a045c69e40e581ca3a6a561c3b5076e32da3f9c0b9046d16be08b80528b531fcc34b85b90f1511be2d7846f0b51141e79f8e5b0f7507ee03781fb0a0d163e2c786491961039e05681930b4e06540738eda94ff130c2744a75817208d251cce3919ed10b660d82e114ea2b0a18dcb57085a0c6a461c8c314720ad453f49db8b72377473549c9999e276c1d989c89cef39dc6bf43af875e0c0a522ca4514be0abc46a4aa59e120c6246ccaa511b11bce0dc84d90de61f5479749f593ba224c15d89f4918722e44614f099d0e1de2209cf850889044e089841293ab19e478440b9817227527c3c67b0ce21852236c6a108d9391e2ec860c8c1f19ec338860e9ab3391c7c343059ab20c12628c9071806243234ec6970c1d142634e8c508a0b14142844f7d80ea09226e5cc371d91359623c8f7c8ac7158c6e54d599ab2357c18e8d649ab30c8c1948d589c8f13747238a7a9f0f391c49b4f158cc63c527a3c6971a9d2dae64587f2934f0da45b589a69e0f1a843064f059d3e14e275dc48308f613a275acdbb19ae0f046f44ddd8ce619ac30643a387463772581c93112b60aec43d48eb960623ac26e88809c8f136c26b893899a3234426c88d2952f2a5c52e82bb11a525fe521892309b22222383c0dd0e0d12e631084b88a37146c4bf4aaf88662aba603c3b91d692e060a48f04910f10cc668462b8d16301a116c62b045907960f28b808c5b054c723454f8a9e18b2314c68d110d043e314810e9a33061c68c4bc585762f12752c68b1d75149e2118526817f02fc7834cdd935624b40c48a1e9983297452f85a314a5299e21b88e8877f346c55788d8875f0ebc66e4303877e3a9418143bf9b7236fc1df8cc0945700447a34a219456288413d8a6699bb0ed466e4a0d941a279c15d889a946f120c00a8e588b3b167457d8e42913f277c44f89989233256448c8930930f250c4c3892c93ab02f40a6422d845a0a92452c8c304f62292495c0cf01f921d649588748fe3279c3f889d4925728dc15d82af125521d6442887510ed2abe21c843d155d08ae11582a29ef719646618442968b2d144e54b3f967e278238ec9dd13da1c744f24c0998120f6a7a3c5491e8d3d8600880cd0c123aba79ac0cd1ec1346e22e8f351a352a8e1f683f31545368e6d182129a3735a4216842f11a929e62eb8480860b35bc6b1830114f20c9c1828c6088b31164340434f8d32195a03bc077069d33d60a882e099cb09f40a24c518c4a) (ReplayFast.packedGroup 6 0x8cc00885650a6614b42aa8b6a8acb22f436584f9148a12fc44485650b511b2e27c8a45097e16e411980110e1a348c3c586cb1ce11c3634b85b90a6614b42aa8d4e8c5322f425f84f9148a08cc298862911a616e47328d230bf61e2c73086cb882a3c1c13a87c3114918a611988bd040e2234444808904fa017c5be45fb802216e479a4565917a055426982750bf6248c2be8543111a22f429f856511a517ee25f8555117a0554269827509f229141198f6114861a3c17087270e560a0c3e8879b114e173c2fa859f0e1a196445284150595159627c8a45097e08cc2dc82d500220a346b985a90c261754299852d0ac914fe29f83f1199d1686444827d0b13017c0be453f8bce19943498559111225fc13e85fb08e22e9a29eca43111209f441c44bf93ba224c15789cc87b30f64156c4bf055a229225fc4f9148a27742dc801109ee30a429e80cd097d14f64ee84f913b6291227bc1eb046512fe27c8a4513ba16e411984bf051a16a470f8c56855b13e4522845d0d2e27742dc823303d63dea0a9c1530559125e044847f8d1a11fa0a9c8a50d1a22244238233117a054c10389ab011211fe1f9805f0d950ab6314859f0bce25fc49188a50fee1fe427c8a4504660ab442381eb0cb210542c484f70a7a14fc24b847f0b42333a314c5e712fe248c42388a5057e38a2198c415117a13e452283d908820cc21ecc8891486333c42388bd114a18a43cc86c5066b017c04f4331908e28cc4ee810714ae333c44484f9148a08cc0a78ae10662248c26d805f013e1b0c35f86c10e861e0c36a810b023e0e841d583348663053c52b844f020e0b241ba8ad714a20e5c02f808b013a1b0c35f86c10e861e0c35b86d502161f7c06a811f07420eac52a83d906120cc2386c27506ea231c02f808b16fa234c7b089da89f313e45dd88bc89f30aec6ed43b39d2a0d346e541cd83c207e405981cd09f21c345b780651dbe3c7a063c3b3023a031a24fc0cf09d905e624f8025035205e24bec19d12f933a61b18378981307a404046b390e20aec48345c39e3e170c3598591181128de51b8de2995f033c10a4c9f83c22a3a3c5c66d0f15210634785f481c7038c4204177893605da443c8870d45129e25382948e67150c4d442fd8e660bf21eac4e11bb9051e0a383d4992f3a7c00e4c9182ae37d2646c0331a55321e2008da288d711ac352837898f30ce435f875d1d95319617d83f10669317e3e58ba698b70ce47654b8385f60e046d74b218e5a2e0a3bbc08b1ca21ddc35f469198b61a445904c5b92d21a2c4b541bf89ea06fa14cc29904c1240e252890298af13b429984e909821a5c34086470c2131560ea80808aeb37ec04f4185898606122b3c5750ace1662626ce9f195602ec07e4c41865631022aac57303d61552620c31d19192b1613281949457053c08f4a159456245236ec9370dba25a2285c4db1589074628581d093ab199450a48d786b2369a212c4251552235a0bac1751c11236628c88d88bcb36646c9832f18e10d1e1a389d48b2b0f4426585950bc924ae5008a050a3227ba06cc0d9125530be3138c298d36194a5e9c613090217125cfccb10c92363205fcf51017e074a3bcc77906312e6e1958329187d19fe33f8882973333a46944b379cb228b623c8d2688171894205429d81720a744c4414386ae050a49fcc55032231ea203c35b1ba901de2038076920b30d41978d0a910f13c410181cf17351f2e26b87ca908b251c1f5893e8c6f2cdc19783251b11156e2ad86368db70d5c62145558516085a04cc06b013111660098c8b0aa90c6e32586470a5a12ac7ab8a2d0b2611620cdcd190335076e0ed831a81db03cc01b80ed1a6d165e1218b9e875b365c6c783ad19790ac62b78e2283af241448982b1120d03160eb80c48a132c9c36d41db910e211209ac1db02690ae6167850883971a2415c40918122072a2b2c5650b2d08061698200952719b477549a988a226a20ddc679195d05b60b681ba91d318d4781452f8d2e350220dc0110a5d0c6e20d831b11d119fe4b3841d12d5176e2ed8e8e84670ab433f423183d6020205ec233046202f474b46a78d36110435343d782ae0f5a422cb991525200e5e98803108a0abc40b4abf9d9a278a55ccabf07022ae25ffce530e55132635d86a309912f5e1d083b91b21278e0ae80fa93a305747a647e993a21fa44f14a9188462a425decd17193d144e73d85131afd1b6e0088ae10db508be34d8397045d107e17d841e9387173c4e14ba1960a396255ecc8719260c7c63d4a939526109c55e4b639a1a08c2471c97312d610d44414841872214e22cccdb71081106620c88e30b31236626b88d88993169c0c984c900a20dca5a2c7c3120d14062808b451eb92bfe4e48e7695e72f5c148496d8d76313222ccd1915fd0016000800506560ca457943db8f5e25b2117c45907b5043e087822e95f72cfc1f68a0c90833a3c2008f4b15f5202e424880b055e2102431c84910c60aec4054b0185620b6a48cc24f123214e253ac37306f10a7e0a6829f14e9252e44a89ef084e27f240ec1cf04291d8e4a5876310392bee6db8caa944331c46c0832d1b31252664b8c5b18e2315c4ca8c9091cf3cec4b8441f9a96350c6d889951b510e6e1cd843b087225221cdc885086e21e200ec39b00390e9621b8439083e239a1d1ca210429))))) (q (q (q (ReplayFast.packedGroup 6 0x3261b48e56818b0fa452040ab8932050a054c2570a71021610a820303be085a03ac15109bd019e1818c07075e0ef46f24029826a088c6d640218f6a399c38887ac801f122c04284890cad0006014802108b210b41ab8e2f006e331405480011b8e360c6dd849b02f61b9c71e84f31dea18f437487a717aa2f441dc87e708de16042bf85e90102078470a84911a8900067178459085a0d5c0548067085a0d5c22c8e2f005200dc662802f190213cc00081a9033e357c6998d83047a07346a68d091a89000621684f306ae116424d845b1c5e00a4005800f004200dc662802f190205ec00086eb0d9e01d46d980c91b7501d6216845908b600a401b802f001e00842798075089618d40bb855906f901d65ac84691e990006371876b0002001c0558db300ea0fdc20082ed06c60ddc6dd8467064a3a746d240679c5e1164216835700ce02a60ee8d8280cf10b41ab84591c5e00a401b8cc509e603146a680a91a8a019c0c68d82818b00a40108459093610b41ab8e2f001e05ec3718e110b560a4c0c88d45015307840404029885a0d5c22c8e2f03b202a46e380c51b06126c0ec8eab1a8a019c00084f31a7e2b84036806b067e389c6628dbb005206340bd8d4d0dc61bac2c98e110d9e06f40df873503de0a4c6d98237015a0e520ecc1d91d563512062c459085a0d5c7178c81004a02a46e3845b093613cc0bd86e30dce1dac71e8297198a2b846f682411b06353471a8dbb00de09fc6a280c51b650a5e22c849b085a0d5c7178c81004a05ec3738e3d0dc602a46e3845b097e36ec24d8c81004a05ec3738e3d0dd61b3c371876b1efe02ac14b44bf8ed610b41ab8e2f190202a46e3845b08b2126c6dd83a1052f36cc13fc00100fa2b840318b5909d611a469b83d3064a3692054c081085a0d5c717827f198a11640ea845b097e320428186e31c2201f4031806f1a8a06fc14986e71c7a1bac367876b0002126c27584691a6e36ec14b80231b6602a46a683951ef20f4c45944eb89e6112c221863507ee1484176855915a512fe66284bf077236ea25fccc50b3e12fc2c185851b66353439b8d3f0102351403181d50a061b8c70881bf05263de47218283159512fe014877f1b0509fe21683571c5e11642798001067e03b40408e351b7632046af81d500c601bc0bc85ef0352351437186e91c221c640de827f03de0b5c65744918a861dba22dc42d06ae0d647178dc088b310b41ab8e2f1812342a111c0a90b0a088a11cc2391c8510b67178dab1ba60c741958dc905a6324a211c0df17162dc220dc56b06f90a5e3758029052d0f6633c83d887ff001445d43cd8932148a14fc097110d08ae33b829e81d70014075412d8d360f32028c0510259051e33c81468127024c478410d821a08aa048c55101210f5e0ac83d68393072404042d19ada10b2154c2d105510f6633d8a92853f166c14f427184e222ca1e6c6250ca10f2e35685f487231a5c22c8f46861b13f41df42d585aa1a4c3448a9485ab296c3428a5e859f2da41ff8487061908fe66d823f19920b54167832b18550b5666f8cdb047e0ca466440ef81de34fa11fce0b047e00d4615423f847e337a167c2cf1eca3322167ccdb059e0b4e0178d2a859f0c74665423f865a38bc664410f8d6a2d8c77f810e83af3a0c1be413d8d3e1842041c2530b8500f605b8dec800b3e2c2bc803d0cee19c416a82cf047e3dbc0f58653007e020c09e80f5000904f616882d3059e1474307824d03ae165a01ec33f007a34e4002403d85aa0b3c01e8609067e085469c80ce807b0cfc09e82d31be600f40c3867b059e091c579433f9c5a38d2198c9431aae354431d8d54857f07840e742ad8022012c60f423389ea351c5af422f872e0e447478f8f1e99054e13a845a813b19cc3368d191589023e27c8a45097e14f420d82c9055e0ab452184f7013a09d414188890922173c0a98a5108a6023c491897f0d1615047528e150f6e187c3e88a571e5e261415f408f8a7a106c157884702a6294425f809d050622240a78233040e211c4d58cdd011e1c0c3638eec82a708bc29e841b055e0ab4521837502a508be25f853d08360abc04e82830922222413a84f7108e0ab452184f9148a248c4bf868b045e26ac16a80970aae293402f8a590d3605744c28ccf1b46295c1f88423067e282c52a87d703a61c8437e422f8e02211a04ec4f709f2291404e86590a7a106c15782ad0661027627b853d08360abc1568a4309f229142cf8ccf045e0f641578847029e3a8c4c28a6114aa295c2e6838108461f7c3c387890ef61dd436283cb079a0f0c0998321013908be29e841b055e0ab4521849109f2291425f8ccf0b6a16f427b80111112245c1ec815d130a295c1f884dd08460cfc52a80df01b235bc275822e87b314f420d82af07b1106e25f84f9148a106c5218555051a16a22aac23309f2291425f841b14860a3400885330a5a2daa20dca33107e106c2d089228a7f1a3c13e8a1c883728cc27c8a45097e08cc298841b14861a3c41f853d02a2081c44489a504fa2f8c170441b851a17ec20d453d900e22f431489230aaa290c29e88cf0a7e13e4522855f130a233422788b10c3e159424882c7097e0a0c75188cb135222222b2c693058e09e42e78669174d157e45e862912461554521853f02aa14442af827d1111155625f84f9148a) (q (ReplayFast.packedGroup 6 0x2bc40148b1b18122d2c016867702ce2fca014c231000e306401586770a122fca011c231008600a4015802315ee00bc609831d0cf500a60148057005a30245a340578462010c026c023182500a6118802916462bdc6048b530652307438f80f5063a2dcc5d68beb033a0b0c4cb835517e900a6021802900460ca43c6802d0ed6013418e805700c6302456a406398122d041618b3c80af30245a74023893a008a014c35b087d008e1ad82fd087d001e0218057179605e458483b9070608c45ec808103aa001c59c803903ca01f45bf8bb300c601c416780290c7a1d443a78b8f0dfe1e9c0df846f052617bc11c8ba2800f02040ea8b270086015c5e58179161208c45ec8453089e140c37186eb0ed61b3c1678d3f15c6008c003832f064a2f545df8185178613cc17642cf80e201bc25e4179870608c402b8bd90086114c227833f18120b3c71a80ed15c62ce45e18063174613cc0bc82ec8707010c118805717b22f1c1cf858307061d9c3e08bb30fce302459c43a98a062ce202bc67d00ae2bbc1d4867906420cb45f286ad181d0ea657780270462304c0218321065a2f94607856717fa0ea433b816717e1159e261803d0ace381473c837d08d20402356c369030a01dc1bb846900a5015e02183b50cfa08c41958af700ae19dc194802d0d032bd471f8ad480af010c1da831d0cfa0cac5738453089a2ba40b383690192120c02b89e3153519f6021802f067e142433c83b5063a19f46958bde8cfb0cfc118867d16462c2c33b8c8d005a2bf233ec02f046200ac33b867b9a562faa33cc2310086304c58b8bf100560f0433bc04d1c621f120bcce2b02f10e7e5e5839f178d011e2298451008d12f65bf84fb17850cf61da8f1c84df1a846754043808608c461140439c5e2f74021832b182d01361ab8f1280872be4021803517b9010e0218bf900e2269c5f6831d182d010e0178453089e11442798357067a1d2c39d8d2b068a2fb4021804d05d612f45bb422b8ce608ac137467195c23a7a203c40711ae36f2334ca371b71196e3ae878306ce198c1fc451f9d263cac0ae86a10aa23bda28dc51b130627c428f8a10875b07345eb83ac8a9b392c2418e4b187616821b8c4f90b560dc41bc854d0cfa2cec1c9465186ea085231ac1551b4118a674182148823004420881c30c51187e30f8a168c5330340a6461f8c3e0ca4620461f8c3e0c941918c808c3f312c6d242bf857e085a307c0fd01b60d12304ca5307c629520a9cc21090101fe03f8153051a266a0a9c07f00d208347b389ad0c1226ec344882902aa23f403f860f0bb2268c13b82e1042a1cac36388b713620dd44da8153135d183e03f83c70429182603f86090c2616e44cd4609841a01fc4cd85a98b7235cc2d487f51d5e17546904431805e3cda0a9c82902ae1a1c21882cb0f3e1cb403f869f041626b40a986150bb223f439789a286db082c040416d845222ac0b68b3082ef05540bb407f8c1226e41b6882911fa017c26e83790416063c2b989af12ee183c4dd851f00fe328a307c17f133518261b689b9135a1a3c41489b10116182473a805f11f90db64dc860f07e626d41ba83eb13660db44d789b9136e135c41488fd09da017c00086f9170d0db606f815d06d20db405f814c8c1f183c4da882913721a347a187990d8a23f419a88288c1f183c1ba89b68c1f183c4d6855909da26e426b8e83105223f402f80ef1935183e41489b918be182613e88fc8b3b16740a645fb8d0a3bc22f8c5230abd13462bc860909d9003e4ec84d1001d066e68c819b09163054287442392ae1d8c49841e38ae60de40f1881d0416075a002c0050845050e0028142801f001400745e9800a1fca156c005055917160028c86876700141d94567800a159a2e1c0050ef103b600280ec853b001414e45af800a2e7a2d6c00517411666002859887b700141ed45ab800a32ca2d0c0051145166e00285ae85e700141794597800a32da2c9c0051df516360028a768b0b001458240b9800a02e22c0c0051d79141600285048aff00142d64565800a3bca2b1c0051d39157e0028ec88aab00142f84551800a37da29fc0051c81148e0028d3c80a700140294521800a375a109c00504251476002898889fb001466c44f9800a331a27bc005171513d60028db689d700142c644bf800a36d2257c0050f51129e00288ae80970014025449b800a1b3224cc0051b3512460028c10891300146c640b1800a02c2240c0050d010536002814c88b700147604459954e2acc53287ab11b510b658e8f76877b090470141d9877a076205ec0bd194d04f609e82890bb2158c240413d885a12bc09e859308b104f6034813c88b317142528069051217641e38216885b01a4216828903061c7c07f442d8bb20a2410b869f095e2cc43588610827b1764144813d042d0e564fc853711f503be00280ee86c71bec26b89d4852f053c0a8884684ff16d42de848a849f0d6c30b423f876a0edc11f4223800a36120f7cc09049d077e55181df064a0c7463341df9af60cac63441dd8af2129a0e6c1cd1c5e32e20e6c1dd039a32ea0eec31d197907360e682d3184907661dd823e839b0cac65e41bd92a613b20c6c1ff1dc505de26e853e8013294c534851914c90016004865b0009002601d80059ede07a4002800881cb13140724143915e185209ac69319e9) (ReplayFast.packedGroup 6 0x22c5d88e5116fa198435f88d30eba27ac5e04239826e26fa070c39305ee16ac00b80e11b1609ca052c01101be397c74980fd009e38b405242218b0214e20cdc5750441007e00f869f0bce090404081d50af215ac0f081e9041608e416182cf1c8e377478d82a90a4207940768501033618dc5de83ad19fa35245a681cc859f0b0c2b985790f161e92161c579003e3d4c0f2861e847315e43098f5304710ab601d8e0b1d1509061468579048200ec7454241851a08e606781e59c5a34fa0ddc68f0c6905a636d8ce6820703b406740378a3a07ba00fc579164e0794717869f010206ec30683c702d2040c10582d3003e161c13a831706ea00dc57d8b9c83cb15e434f8b2703760a341e34037841600da064c505019107660ec832b0652328a0eccdc5065e320a0dfcb9b120906ee33985d70b85039e0738c2c834732a41e08d1c833b045c0a64129902a21bc0948868804b0094688419b89ea19c20c2c15d1c1905e60378e44823b319c63f811d184d05ce53583f314dd04b625284a709d103ae41a81a3133902fe1b78312815f00442a4409180223052003c0070795020e003855a80db001c3c2406b800e39f2033c0071c29011e00386b6808b001c3d040438b6a16f43f2402f8b9e05542d2402b8c921202014c3af0606019c0ec8cd4803f02042db80110b62152400f85551a3e18042b9869f0b72081c1448029005e34ac7ac800e8053347c77b82890d3e15cc008820b040e15241c481e904ea004417f80290b4e00dc5ce87f107da00aa01bc7eb18a100ae03f89e117ee202a014c6250b42003c26483768047101c334401f9d2a15cc34f85b7002216c42a484811916007c28781e100de386472280ce803f37bc28480ce800f008c01480070056007c1968c0e8057007c57782d30047007c0118be4800f007c0038bcb0962007c17f8bca803f00dc195801f00d6011c340401f80d6011c022801f006e0edc0038451089a12840218af5094a01b456f8579052a00ac56c85e712fa1e041fa406d808601ac023800709a22bd2035c329006d018e03889a6808f0b4c022c023008a2e940218ae7006e0ca45f4871f16ca001c252801f018611442268e3b068a063c59e80db1782067407e815d12b9011601180370652018c5f44043865600de0118007006e3d4c5df4037847200dc1698ae2806f08e4197802917a9009e0ad8f4c803f001c00f812d003e00dc71a80f101e6302401382cf16722b8c5d18751004a06a4376808103aa05ca01bc01f1c6a001c035806d1c1a12bc6f98a0f1ea60b3c5e38043171d009e69c8006803f009c022804702ba020c01b800702ba16446558011016e007c71982471cbe0ab402780be8107001c2c88cab00d601b42574047800e16446558c09002202dc7b1803705f2020c1de8047026e37b407880f302b61d247c28b27003e01c4037808103aa02443a886ff0dda03e45978b3516821af4595409180de01c40088007089a02bc45a85bd1d8e1894327864d03360bcc0488cae815f2ed427d8b7a810701ac71a4047806e011c036807c808f001c2c884af19550116023804480c71344003404780460b4c5854027804e2c4c1ce804700c60ca458f406380462c2c2618c8d05863e0c57e8b0f04a600b433b8eb91645011e013804586562b42015c4a509861392013c3290656009c015833f15e900ae0118007067e2b9c71a801500e201bc0db8ae915b6389427d8df30e9e011456e4027806e008c0038be115d630040278f8301d612940088f6b0105008e013802300560c7c607402b863a009e011823917aa0c8c5e54023800e009c2c880470ade004444b8023090613046b2802b0c8e1202011c897094a139c011848a808f0204057823917b205e457b871f16e6018c0234179847202bc1908bd880c71cf437681d5181203e45a94027815e009c03140af8472009c0578bc7063a2ff2057c0070b2202bc0088511094a0c2457085090e6e3a7c0dd8f2a815f08e40578bcb064a2b8a057c321063a2bba031c2311809009e0038f53004e018c5e5402780c6001c0c283a102f207940138d39015e2e3a0c2c063030a1da439d8047037e08e67a9800683cb1da439d8063000e34e402381bf96c20c9438f8ae2830b018c0038385064a0c8c0c28d39067e2b8a0c2cb091c162c7a0bcc007025b3d4c5844063863a001c03183ab162e00dc1de8b97177238d4040816700de07545f88995170902be12087d280c7018c1c28321162e0cfc57740638ed21cec190804715de1c7c5b64057828e03f2026c57b090101163b6802680871d3401340398bae147a015c4ab0c9615c429a40138c0a32c42c784a7002500a6261856d000d009e2c580af0715008e27f8488800f38bc02180070046009c0148bce804f008c003833d0085008e003802b0046009c195823100860134605402b800e08c40218bd9179e015c5e1807100561b8c0b3807d01022c2401c81d5075100ae021823117b2001c5e78057178601c40b3807d01022c24015803903aa1f2459c86ed0a0500ae021873904622f640038bcf00ae2f0c31d802308a6113c2268b0900562efc1b48a9b153204b454e402b88a6114402282eb08e61aba011c0070462010c0118bd9179e2b8c01580570a122f0a02bc3591e1d00ae0118007179e010c014c3b11795008e0038043067a001c11880231832))) (q (ReplayFast.packedGroup 6 0x1472025c5791a5a3e3c00980f700223aec2d985b9025a38b4078804b1ed601a40a080951ecd05061508633081205c207bc013051a15e475d8e2d1f1e00446b587f51e4212a461b816b01ee03c4025828d049a050414e806904063d9a07bc013051a00442bc8ebb145e35aa009c5791a5a3aec7c78f650022016c1778ef70026065413a80f5051e03dc51f4195802215e46968ebb05de3bdc009815d1c5a3e3c3088ceb091a06540a0804b060d06562bc8d2d02ba31340088ebb1dee004c7b284fd04420de477b815d09fa08e469680111d76004c7908e2d06e60d4c22b80f9106628044f08895140a14dc4f740f79e0a14e40148bc119d60e5c07b855082e33bdc1be416f8a5214341ed4119869a1f7207cce8302de0df205ac00d0861029606f80a507b902ce0ca8209052100f60b88c4504ea06ac01e8579094a0a5201ec1a902e2311413a81ab03ba08c42bc81bd18ce05c475d8d2d09da00f4059891a807b179c63a8c7702e200f412680b5023231b407c8c710776093a08cc02d165103e607c86e30ed604641cb8c6b07ee0d5c1a180b318a500f62f38c77007a0ed4637403d805a38842c1803d18d906f663b8c67005a05c40e683c1037a31d42bc818f1d76179c1088ac71c42093c1ab858318e231ac5b48c6c84230754108891a837b13142b78d2080f71be42ae406387ae213c460404984be318438f804904be318413c8cf7046235c40de8baf056209cc6ad807b050a15643738e3d079a359c0318304856309e41188a3880f7097c63080491c5a01ec12f8c610092085c0ad860e837b15e40de404984e6097c630830105a61c7c1a28305009215e42768b5500d2327a13cc3011c75097e02d8c6104e6356c196825f1ade007c24f427386020bfa12fc30106420cb46b18a7f1add02860aa808b01423c42089c011164e044a11bc2e50d5502e612881ef0172097c11b421f9dfe0f4435c40c18b0a0662030c8b31c4a1544060821f024e1152019c4a90066018414a84ed16aa0124034808484e3079407f41f783121f6c332825a836300440d8869d05621e2a0d8c0110ade3cd20a5c6490c9a1202001c879000613740a54153811206247a087090e29052e403814b119e055c00181b102a618e4465414b83ee052c40388790006054c46585cd09ba017c0bb88bd041222341388495118d09c61ba814a83ef054c16788ca8297054c465800303ee000c2f3887919a223440d881531196173479787d90e5a09c40a588bc84e306c45d3880683ef0f9446441b184e223440d888bd02a6232c00185e7100e21e466881f7119e0fa416282fc84e306c445e827502dd06c6179800282a7054c45e82f7000606c44678153107222f20d8c00302a609c445e4153900e000c181800302a6233c0ab8363062623420a9c15f02a6229c2f180e900060a1c795814b1cbe082425641538006201c0a98273117a21e410484dd149a017c13d888d119e06241ba81b1118e1bbc7338ea684e7000c13882791072233a0a9c0030b9e23440a584d7117a09c413c8a1b119d000e001827311a5000e16082c311a2201c43c82eb117a000c453827705b62ea2001c8d305862344160845d05d622f40a988cb01ba224c001853d15ca2322175c06911a50b0e469806901020b0c45e88070582081c43c888d00be2c52158c52b05610b0e45e82c305b70b0446983e705d6232a161c2db118e22f416082751ada1cac3cd82c285b7201c16088bd10f2022c34a805f0da22dd41f382f711950b0646988cf0483090403488bc8483090443c82c1062e231c18e82da862f33a4120c879100e0dd4463805f062e223410488bd116e1afc362875d0e52090418ec277114e058c4494241900e055404582e10482198476288ca862f0dd44638879100e0c5c45e8e4d0416232c09e899f114e1d943828ea6862f1514403805f1c2e2cb468988a683ef1c3c449414b860623447468807111a02246e781f70f6e061c3e8814b1196124c453870110f10c0e1818f89119d0c0e403831306062342189c157041221e424b888c86071a3440383f31e861e643dc84d71c9e0bf6746888c85ef09d416b82eb11a609c413c88cf114e224c1f985e3166214f423242eb85ae004406f85d71782094c160869f0c220f1c2c884e11e16138c2a3849b0c5e0294240853d02ba32fc46781db1e1909c640382eb06ea231c138824100be21e2138c27504f209c445342eb85d60bce13e887885d723444038c5f07e22322160c8d102a60bac160415382a609ce146889282a7233c40382730f3e1cb45d3880717820c2417988c70fde175c06f869305ae373404782f70d2e189c0a98cea85ef0b5c3498dcd011e27d400188a704ee21e2179c1550d26022c2a087bb0a0e39743b0876509a61cb45d38dcd04ea190453c88d485d70de4350815d04a600e409342c191a20b0440342db91a2201c16d82c1911a0b0443c42db900e23445d387230e361c9c38986a11dee10540ae88cb05ae155c1758481186e174c4538f41030e073c0da8893051a0bb4458853d1dde23346fe88d5189a232430e82db07c6167c65a42ed8382085a175c09702ba0bac453828901ba3a24001822a85d7025c2ab8807174e1c9c389877b1dee232c7a08187039e0bac1b9840500f10bae46583091dfa0b3e1f188c885870dd4139c8cf17920fb4464424182aa) (q (ReplayFast.packedGroup 6 0x1a245448a8d06ea15e42b982071502276c03f870b1c2e2892090c93d0416081442b8a8900fe017c001814f13e613bc3428a2505ce2a32041c4150006179c34982c703aa2a3422488a9147a0a6414281210c8a2d3404181b282232a0c0a98a248197243440c88ed11f1028e5ae84b50ac901361be841b0099021e4408957010e257c05180a107ca04fc49380cb12d22b0c088890e819704fc493808712be028c05085cd12ae0f9415e8cf1019609d452480dd028225946f580c31d59050605182bd014224dc09f8927103e255c0a0897108762d4459087e282830af405180cb121e29241148275010e0044220840b0d4e16f44c2831b1c91032e05180a1057a24dc347813f19e2249c043895f0b9a255c1f2881f029e0b7413680cb0e5625c42cf87470d4e2e344b2413f921e021c4af8957027e25c40a0896908c2259422582a6828304fc4b8808712be028c05085cd12ae0f940ae82bd126e09b415d82751492149c06e8b310396259433984cd022a080209fc17f042e04fc4b4817f126e021c4af80a3014217344ab83e5103e053c0b68a490b4a167c0f58c2e827f05fc49b8957010e257c05180a107ca11742178ebf11ea05b452486dc822325c40bf8ccd126d028e1be808712be028c13a82bd126e1a8408889710576255c1f1894502820bec6bf411192be255c1f1815d1bfa25140a0896506e22e0a051c08712be255c05183e30091028e146890e810f021c002c15d0009021e487808712e225a44ab80a307de02841468f288147021c4b8817f126e255c4b4842f103e053c698879f0e5a028c7948111149208e2088c08712e225a40bf893712ae3afc47a816d199a249a051c17f126e25a44ab842f1a621e7c396881f029e09d41468238810f25a448782c30c5a1e7c396808704ea0a2c5648936810f25a440f82c3029e18b456189270f321b143c9875d121e037c4ab801116662474043837f04a602841fe8a4902b63954336866b07be0c2409f88f5040a044447f8089144e028c4a6805b06223dac4bd40878c5a1e4c3c1881f149e259408a81ed02b612bc0438f1883db255c21781ed126d0b0e4b483ed12ad0b060e088aa827f10d409f42bd8e1e243a158c1091eaa029c369865d0f060fea155c93d04fa2a2a150c3f311d905ae0b583b2853f15e40d4429d8c2602820cacaa903290a1630e8b008037006c2cc41af97fe0b62062cecf0e2e03120d3c1af034e096a04acd1b012a0c32011c5a1004509e613e84d9172a0b843328f8084e709cc1cd887b087a256a139c42b04f210e4139895484f310ac43f8273882a3aa20c2c4b502760612135c37f04a5097e21e8ac9057639fa127c3e91e723adc06242458aea117a119c6f70de900ae1ec802a8423081c1be41a9802613b20b6c16d1661050e2ea8142817f19ac10840bb817606a203bc00d00ed00b626380be804b00b4012416582ca08ca11dcc9f042d08e616b82d0844b00447b542118cea17120eec5af1e0106fe0df85ec8397089413541bd8bd207ba0d4c3d31dca3812082cdf11afa2d641c78c4c814304144b580a10e1e0512050c939014225bc349888302a206f416f872b128e06a420a8e53104106a60de81a91106256421c82fb1b023b847a98658837b04144b581a9110624e415b82af11ee24a40de81eb138d06f60d4810512d6220c49c82b711ee0abc49489470c4e02844b78415088225644b382fb021220840de8a2b0186072c36186c10d8a1dd43a9872916862e9c2888275185e37c42cf896104760e041e141cb92f2027c480805b1d223cca0dec10512d606a44418939056e23dc1578929128e10544ac844112ce208417d80a112de1b4c36b86d50eba1b143ab872518b625e404f835d174e253c480805b066e09d40e08791053d06a605081a8826f146421b8f1519d9028644180a111ee081c09b897312720aec3448821131a240209bc9471272028447b8137129e2084298810512d6081c48089790d7e1d74488898512cd04de082837512d5028649c894712b210e409b8973104204144b580a106ea253a050c2b7020a25ac1b280a10ee2259c19b892908823b5a09bc821128e05540e5872b056e10f47294105826e23dc22e810511c625cc4418821027f3c647988131057a1e5209bc137104224040828973155a220a09bc105040a081c0d441059106117411c869103ba06f447b8821042224e41278a131152041409b813f12ce19fc12287c30f2a1e6413a86d50d8a027c515805b1d09093e10882390429084641081bd11ee08e44b78883040a24043e38946837b220c0de8211110507764418959085e24a411c896f104239a43cf872d03ba24e41578a028473117425d8239041624e44418959085e34c43cc86c50472082c49c8821040e25e4480416d8bc205b211cc883128e23dc2198211855624e40eec17f028907163438be6837b10bc4ac41a992e6220c4b78939104214dc4a34195874a109446f40f7800603dc5488a8c8107167c34284d30106172430641838d162ada0a0c03516ad01de00c806f1bc1014e1b4837700ee0714234846700a6158a096c5190bf503de21d8429150902565578a67077d012e0a881550ffd004e00985790d420df2019ca230091004e009828d0af23e3c07b85bb16aa0a540c1804b060e04b40198215042e0254101412d851a03e204ac24b0382) (ReplayFast.packedGroup 6 0x382c6ee8033051200fc60482f91cca01444fa80351d2217c4697405184ea08c4019805100b222444f4882f029e1464504405984ea012c34482e10e56016444e88370576394a02cc27500961a24170872b0eb214641b04051942220ec2c489ec8067021c0198819120e242443885371852244a019cb451219009e7058f53164900667198e90801b00640068de10386085a00bc1e503020394656817b035a060c0288017004e3a6c0fc8918804f097400bc539005202cc02c801704ca22cc07181ff031a0384201852305c63d9a00bc0b300b214e474d8eb103fe005c07185930c06009c01940b3898a15dc2b480e304ca180c059405181ca05ec0d681830af21aec072817b035a060c028825d00b3182c75982e5157e08dc02a821680a3133c028819700b21cc435d80e502f606b40c185390052120412b8401017e0b8c4e88289042e111402a8eb282f705ec6428c27077231f2071c539005213d4240840101c5060e75a823f05e106060c380e5033e06040f28c7d19c62a920c0c0e50342067c11f8eb50af206a40bdc23f0819039607281a31a0d05de029861e82db292c2ae40218042060a074ce2508aa03a42ce416589ae136c05041638c3e3a5425f415b88da17640538f4882af0ce4158406f80de07840fd820d03a20b9424040e5847e32941dc8d0e8067090c1488032804b00940bd40cd98421242053c4d1014e0a7c07f40a781ca0a7c69c801109a212940408e1b093e16a405380cd03ba05c2072c29f1a72004426884a50102386c24f86050bfe055c26282950bbe081c35880e482af134407f8579120604ec25a84a50102386c696815b02ae08520adc4d101f1055e101837d1dee05740ee80b101a210420a9c5cf027903de0ca80f682831a94750413d908211c426f413982aa0544409412584ce092a091c9d9093502de64b801d016e00a202ac0550af2048a02ac055024a095407681ee80ab128c3c58b67024a11f402a813d02723d9a09ec47d024a04f45708234827b128c3c58ef9164e3ac209cc4a3040e196409c846906f904e6131820709ee06a471a80fa80ab131410282b91dc63a6c2d6801700aa0b8c7934125898a189c251847b0a5e2bb42764123815a13b201bc037052102e60f780b9044e13dc0ce411f850206f2066c011019a1222083c5cf02ed03167218af2814f1214243847d0a7e2c7204dc4491ded0176500808711b6217c09e8ab102822acc34181070b9e09ec04d8aa101ae029c53282bb04c21c9c39581570e261f4436c8ecf018a048c4c5812500ba069c19d85f4818b041c04d8aa101ae04f4558808704f6050455980a711b6299413087270e26217c3918e6703ee01fc7a0818b1d9e1c943d9871b0e561b640ab82bb0d061fec4c980c51152291c30e808d0536123c10d8e1d02c903160a08459014f1c3c04d8aa1027a2ac4043810704f60504559868310be236c0a78aab086a0fa412780c5070e2b0c2cf808103d608641458a4708260cc204dc09b0516056c72a866d0149026e46d81411566026c5558435027a2ac4043810704f61f0c532409b827a2ac40a08ab30d06236c42f815d0e1e29940ab82bb04c21cac36c80a7024a04c4061809b00b63d32083ca2902822acc46d816302a6236c09c8a47020e050455982b5023d058e514813d15620504559868311b629940ab898b08b22de4523415791b6054e21e8082828304f40bf8a651562236c043827d00ea1cac363833510bd04f604188db027a2aac219885f010e053c02f809f0d8a1e6416581c50d2a2acc0bf8a64827b021c42f805f027e2acc42f809f0d8a1ca409e413f851a11d42d48080827b236c130870f14c9048e42f8a65176e1cac36388db029e1f84098825f0105047e42f814f02461b5c362809f00be021a004c8490af2299426981a905de04f445f814f013e01ec36080090daa13b477b84150882298c084811f01863d7c4f0413d80be24c2099c65d0cc61582090c89b112a105c44c411198422d9a056c0ad0fea3992056c0ad1a42131469281e3042d02b66928011042e085429685331e8e191c1c8408585da073a041c93d0222215c02f80ad04ea02145298e83150e020c104807f19221b143cc86bf1cce055c044847f1516286409e8a83144a0f9c0c48f430cc21f6a088c37d015a09d40428e8314a502b60428a53015a0a2c4f740ad810a294c0eb893d10ae017c0428a5301060824741807f150e02240ab847f1516286409e8110810b24f4041885700be26440428a8b0d1e0482042c085010624f442b805f132202b454386950243060400140ad90ae055416b89911dee090468a8415035d0216041893d055609dc09e8a2481070484529885701062a1c108893d00be01fc58a808908c60f9c5ba8bef150609d40568a2481070484529885702aa24f40418a8b0556137c39586c7116e2a0432888570242294c49e80830556055454584df0e561b1c45b8a8109ba017c347898f030e081c15f408380060484529885702aa24f402f86a11dee04fc0a08a89042a0de426d8557012e054c5128277026a15f473a898f0e4e1cac39187250cca04cc0c386f10e261b643d989ef010a0964041828d0b72086412641538d42057406e8163051208ac61b4141927a017c0908a5306ea15e41038a8100fe2ec470b827508da289209fc6a110ae0484529893d0d26)))) (q (q (ReplayFast.packedGroup 6 0x227c04c8a2703ea0cdc0da8ed71dfe28d423486b501d2034a026c00f13da20bc4f38f190112081c4cc401580be241a005c00b002a057405c40238cca15f200cc011003206c40564019851a004434b80a9002208c473286230c421a9c0ae8069045e37740758217042a0de412981a9009a073c03c86a3036e00642c64011814e01a40088ef70046003c1bd40238462004434b86571d2a189433986970512008c2d084c88047032401180511dd205c2028c00f002216e434b823100e603cc14782891a06195c02a86270c4a3da4006807d012e014203ec00f00223bdc1bd40559c66064c0fe83fe804708c40088d031ee61a5c05380730aaa189c31280f50c0208c400880551f1e0a3c25c8aff1392008c04740738b7208c400885b10b6e27645e94011801e0042027c78f076e33e2008c64906f203242448f530d2e12042eb8011016a144c0278b9c802301a4008406389a206a407f40118b6216dc00880af00f9004603485b70c921a5c2aa8c370b6216e4008806302b202f40bc80fe80c716dc32486970902032c2aa864f012216e43248555002203fc02d86970902175c3f4841500aa018c3f883e100e60914417407382160152008c5b90c921a5c2db8481004e032c3278e3300e6192434b84810bae175424485550c9e16e4008816280e703c427e80731c6902d62e185128123057405a81c880ab048403485b10b6e16e434b8895106627840ab82b7055e26044e7815900aa02bc11889f700ba195c20a8091130a020c4fe8c790305056661b84810552071c065409193fe20cc04880af00fe01747408bda82af01a42dc89e11066048434b8157046227fc677897482af16e40ab89fd08823bda0abc0690b722784419889507ee05641ba80831296055c4fb41598b72225408483f700d22784419805d1daa1cac36c8f550b72252a090c5b90c92048477b89fe824301a42dc89e1112a189c4e782af0c4a27f4419841d12e9042e0c082d70b7211945e4810b0fd204843cb877502b2223c3d188990c4a167c16b82310d2e195c20a83c505f6023a090c0c30b720fb40908bc90f321b14601818984ea06220c0c5b907da04845e487990d8a300c13a818101860626669809e830310bc0908695030104863ff8ccd1059042e1f68c0304ea11942d885b70b72056416b86970bae042c240853b015e2e4c58684d314f1042e1f68bc90f261e0c2dc845d0c3218940c4888f02422264135810a831333344e9826b140d033671b80cc8307053c73740b3856a02ca0adc28902b5048e15a8642815308c47bd4029815200a2031c84f07ae048c03141818fda04c42e340cd9c5e33ea03ec091042900462d885b7002203340ee81a50c3d01c60388e4b0b4201f478f86010169048e0aa88108237046c34d8231130a16e42da82470246003c754828301de15343248ee902e6165c53a417380860de20b8c00f0475051e1d380828247001408dc00f06f904460008de68023004408840cd80220332081c01104fd02d600880b48087004402140eb80220f52073c0110b65038e00885528197004464540c98022308205cc011183d015600887e4809b0a540538054807b00f47178b9c807b00f47058c66807b029c63b8e3f1866063c2bc8069046231d463783b5007a31743058603042e075417c861706ae077c0648c6a807b31bc1da82f9007a077c4cb835706f20da4635400f8af22c9c1a28e2f020615ac04081e9009a003c234820b06ea007c59383450d32081c04c84411c5e2b840658ad7019e02e42b1861e8173189c32480b9006d032e55f80fe809b2c9c00784430196020434c857303c2007c1bb8ae1068a003c0088625198638bc02685bd019e0d1c08d861f02ee3a442ca8e6c81971a6400f834501961894717804d019e038c2f185c30c3d032e040820b03d2007c103800f082a03ac0a280e704fa24341f980ca81d7020410581e9003e081c0078415028a039c3e1868f01d5039e03189e7112220bc07380a1054223ea073c05f013e1afc36287830f32117c16583f307ce1974539817302120fe4073837f0549045e02f819a81cb051c0a5400f8ae62c9c00786591ea60d14067400f81ca0a0c2b98d030cb215e408b837501ca16f40408207164e1a6427580110326001418a800e822f15cc32c80e50b7a0bfc570834f0c4a1a6432a823d0af202040f0820b040e07540778b27181209d40918e4b083225241418193189e25045c4841f108503962b98d030cb202041038b2715c2007c1a786270d3213ac4ec80e3166e1c1a071c36d052103865818422813b02745fd8d9503ca2eaa04ec09d1aa6038407681cc81c308c46ce80e11b0600046ca8f531b3e0ee404140e184623674000808301c2038c0e640e1813a03b46a9409d81c2039404e827501fe323428940e1813a073467f817101c203946c18d95076e045c39b8cf30c2d05c60728d8301c200040388d95065634fc639411781ca360c13a8cff0356265a072c035013a09d407f409d83ca09d460481ab013a3d4c19f8b9c813b17ac14e406f83f2027403740e3876e3652070c2311b3902fe1478e82816718745a440b188820a9a032cacd00b32e4419686e080a3088c0588116806705c4013c011055a0a340138051003e00ca028c6010c0e12c40a584eb00ca161c245403386fa1a840ae8415055a09d4118828d051e) (q (ReplayFast.packedGroup 6 0x19040178c3d00a6197a017c03b001e01441b6801f181203b40408001005a09d4146803d0c7a19040508683061e15cc1a081d50ab2058401286e70dda38f40328517013e1b0c3e8802f02ee3282017c2e909aa0ca436f85cb0bed00b62b981d9193900062b9805118120d0404081d5007603b41b6800f005e00b443a80410526009437186e71c2238f40348001192a06440f08c588003156403283cd00ce0002034c1d503c224fa033cc7b0652323a016c02f00a2007c60480ed0ae60d0404081d5164e00ec141828d06da003c2ac802d00ce009437186e71c2238f4032800103421374461829300d20f3455e86bb189101a649f806f188d019e61f8c39186a0d5c26e8a96807b028418788851276027c7688074805b15cc0168c30805f014413a836d003e30241468283007600f4076808103aa15cc1a080250dce38f4017806700a20db400f80ed00760204604803d03aa15cc1a0802504ea0a3414186e71c7a00bc6e2832b1bcd019e196832f1b7900be04081d5001e15640328001035a0c9c050830f065e01a431e806710ee00bc4394067829e019a034c00f127605240dd837501162542033c6830c7a0aec48a85cf0bee1f5c3cd877d038a2854002893480cb005c00182bb0a4900f60288b27010200ec00f828318120db42b9802d008200f4618404180a22b845938081007603b4604836d001e15cc43a865f111607842bd85150892084c4de8146807b02040b48c4319ce078400b800319c20aec15780aa8077014400f828318120204593803b005a34ba01dc05100ca00f404e836d04ea003c197898704e600ec2258a20807701941bb80510a96003c13a836d00820da401e809d065e261c1398ae1164e03b400f8283051a00ec70381750bca15ec01b821f088d01062598f25008101961ba8005164e0c54717804080c325b40324055819a00f40d6809c803f007c030805106da2afc02a8275001e025422585e5141a2cfc0a283ef1c26300c4f6406181da014202ac00f003e1702028ce2f019d01362768b9901390126404885b0c362f12023c7af07b60d440a6403f81da007200dcef70d4237fc00d8248803b057419f813b07fe002e068803f067e1e440ae813b020212d40c280b900163bdc0a08ea91d4211ac3d8866b0cde00740248047081e03dc631832b1ab9011e27c80bb0125007615980470c3e159405d85bf0039011e0f3842d016d002e19f803f019e002a016c2070325002e19f815d0016061425a803f0f22119c023802d0c3e15fc3138c09096d00b61bc833f02ba034405c87910892013401684f102ba0cfc06880b91d06003410a404d86921a8c3144047867e057406880b9001613b43c8815d0d42009c3098f210af20de4049813f0891002e0ae833f01a202e401f879100161a8401380110892011c0678378808f038c049400b81f20cfc3c88a0f02ba03440058185020204ec01f80cf02ce011c22485bf0226066433a823a808f0de40b980e4804f028c26184cb0c29005e4238055002e2954496815d00060a5c02f805114660b2403980610d4200640ad8a5f143e187406b85d1008e020c304877714a20dd452d82d509b627cc03389ab0a76005404b845b004e0c2402683ce804f0a3404b80270d46024c2a7840507b612040a180db0ba6039c1128220808f0154030815b108e00643508073082a0144001829702ba24b400b8a570b36011c528837514b60b544f989ab0d4601e40e7858501823a1c2af4061802e295452e83eb125a137402a815d00d21a6c6fe808300c2295a039c0551dee3aa4034c083002e295452e83eb0b9a24b426e80511466000c52f8cc10d062c44059405180aa000c496801714aa014452b806914be01cc77b8a5d09ba17341f58683010633044928f450be501ce028844900d3014452b892d00aa057400b8a550d36006452e8a6101061374030c38106e2063c6ec4051802e0154058805114b6000c14b892d108e0b544f989ab1152085a028c1150c62211c496805f00aa057400b8a550d4a15fc304837514a20c2c0f28c88808f005c52a830b108e022c496805f00aa000c14b8e510d7e1d741b386670d861d0c084865b008e035c1e48a1f1d86056c26e8a5c802f005c02a815d00a21a94030814080a3005c2f1805502ba0294141892d02b6297413a8e93108e017c001829714b61a2c3af89f314a226ac0288187046606e2028c0850189005e03980690106014400b407380aa07943c8405187e2297200bca1f002a01540ae801714ba175c14680a4802f24b4039805500060a5c06f815d0106211c2e7827b009230246fc84dd00a20dd45288e510d861d0c3e8833316b617e41848a5f0b3e3cac0e98dfd0bb6005a028c92d09ba01246048003052e211c52d80511cf227cc3af86f3193626ac528818701ea021466b808f009d01ce02f884680d30a3400a4055908e015400c8a5f14b2000c79887990d8a0cd4496405594b2211c52e83f3022e24b2028ca5b05aa1a2c00c8a5c809b1cfc1994015912201341be804d13d220bc0a789dd002a27b428c8a09120d00564ee804d105e005404f86bf0d8e1e0c3de8050802b0054417405193d200640a284d70aba04cc288898513ca109c3ce833709da0002026c081164e20bc0a789dd001e27b4026837513be39bc35f86c11cce1d743c186d50e3a02344e582071332) (ReplayFast.packedGroup 6 0xfac01f8f4d12c621f429b8844801f016c007801e802700640094015804604f2009c18f0139002600f802100260044013800900b6136c02f885510922014412843b002e063c42983f10b46006c425862b0fae1f3c3be87470f66005405980251099006e2d1815d01be23a46bb8de8802f009c00880090042017c42a884900b61a84019803d02ba005c01f803b0a32274477482310aae006a004c021004e136c01380170012004417d802b005229a2015c009002e0bec42440298a3201ea004ce2f03ca009c010800909b63202004c1e5007e029c0bd8008804f00a4033805d05f6009c03280710042017c01c803300a20f8c0f28c7c80530044020806700ba10dc17d80710042017c034808f0d06168c1f88c650e821d143b987d5078a2b3c7a780c304ea37c4028402780ba0fdc008809b0022010421083f700d2023c1f8818f002207ca012c03d115220f2010c025004224ea012c231004e021c01285e7011e063c49685191bce0fac0028932804f24d404380250bce023c1f9881b1eea38a2012c0b1004a24cc050893502b624542e880d71dee1054008893b103621dc0a7808718aa23cc013892d007e14641ca812d12420704042808d030e0cdc1af87550eb61c4c364818904b5009e40d8087125e02d405640258142175c058893502ba0294146800a8043004400f40198bce009a00ac5cd07ca04ba005c01900ba007c0058015017e051400c84d700420044485805f012e01ea00cc025003e002c00a80bf028a0fc400c84d7031e23a2012c01f0016005405f814500321a2c01080111142053c01289f31342081404f8a088033007c00580150d523a8400f800b002a3a0c00f807d0022014c21d8021029e002c00a80bf1da60514341815f0d520a1c0918073089214547c2810f02de34045c0400b803e002c00889130032002c01088710a6e2422012c01f0022244a00cc0870017002c02380290042055400f8ef70032009403e841504ee06ba014c02100be007c008805302aa05146728b7d0262097c03e400b8042002c67285888017007c008800a804b007c0ad80788043007c01080bf002a01bc008883b00960e3441981371061008601080251dba007a010c819028a01bc41580290042209a014ce8d004b00540a2801f002220ec02588331da60054037801f002220ec34282791031006600c8053057601f2008c03f004a004408d8011004a0a0c0bf828d04621a6c6178b6715c200da008c025002230241284011804a3aa400884690076010c02b814a804b3aa42348025005200d407d80db01ba3d4c1188b6705fe3c9423c819900ed00a601280191d521104234869b0076155c09381e51e9a03ec06e802b0032063c754853901060174118814513f6135c1f58177022100960148f531d5211a401480351e9a110434d82310ca618645b38035004a03fa014c0191d5208c422084690d3600c403181e50ca63d3407d861900520374026403183ca00c2026c05d00fe150c16681451382270c44a883313f627f4345814f0112035c084806a80630064754844108d23ba47a680fb09f203540188a2d0a72225441989fd00fe053c084806c80633aa423480fb01b63d3418c861e804f1374026401b88b62c62009c1d5005d003604c84dd0151002e0f2800b051a0a3c0ae80331dee056c009803f007603ec77480db0146155c00684f1012900362ab861f0d463ac424c800d0439004e06f801b13a1002e007800b1f1e00c40ae860e801702dc0ae8ef70d42056c06c80af004e02e400580fd01b605ac00981190c26039c082803b0a9e112205cc0ff01a202e205bce2d001d02d61f185fc815f00e406f80ae8163117400f40af9efa09ba026c165010d0006000804c80c7000403140ad80020382019c00100650036000800c8157000409c405d80020172042c0010109021e00080868153000428540a380023da204fc0010a35026600088e6812f00044954095800208ea049c001157102460008b98811f00046ac408d80020e8a045c00111d50206000847680fb000444e407980022712039c00113ad01c6000885080df000441b4069800229ea033c00114b501960008a7080c300044354059800221b2029c001142101460008a6c808f00044f84041800229f2016c001153d0046008801f08d21104326811b00e1004600f8e83000200b4008801f088207c403c8a8e807b000410a4011981219343248d190022040c01d834b005a052c5938e35023604940cc403b80020de2008c00100220df2017c001042d00460088f1f005a052c32686491a3211a40238269147500b6000836b0dca2f32012c0010462006432986210c4e08541718ee90b56047c0a280251c5e14e2012c00100ba01fc4fd890b059a1cca00fc00106f90076432885310d20e04094400f803a03fa000c1e50af238bc00081770002007c01d836d0102003c0f080250a2a21d402f8802804b003c17a837506d2076c02c401f8ae6014400f8c09068202040ea803b01da0a0c146836d001e1564016802f186a009437586e70d9e38f4032803d184e31fc08e82730c82031c40b88c5115a041c477403d82ee0002017c02d005e0004028801f181203b42b983410102075401d828306da156401e80250dce38f4032835b02ee018201ecc09037d00be007805106da007c604803b000200b41468275007a))) (q (ReplayFast.packedGroup 4 0x238446e85dd041e2392006c00d0576022a007c0070012000c00f818f013a00440b2800d01160244030826108762ffa003c007003d000e00f8003000f1c3c00540038032007c008818f007a00bc004800f002e004c00387fd110a055400186b310ea0b042ee80210029000e0aa816d0a32000a003c013031e007c0078019013a002413e803d005e005c34782c70032004400d800b0046200c16088a91002203c2e7861b004a04ac01385f5000e1f342a0871110123cf40c38084804f168c43140258b9e002413e868f058e263c60d8153030e1c8c31f863d010a01142a08048804709f4347815504f2008631e87be8037002413e8011102e317c1f888de8027063c00f803d005e003c00b80090d1e0064008815100260aec00d827d131e04d40c3872b0e521b1c3dc8b07066a200c042885c8037002400582bb0022208c43a82c1123e05f200bc0090d1e00640088087015609f4170898f0e4e1cac0c387d10d8e006c45b8021002e00b2010c009010a020404e401b84fa004400b8058801f00243478019003e004400780870156017c13e82e100b21c9c3e88017959e0172007c009003e003c13a801700b60064008803f13a2006c3e58075102e203400185cd11b1006e1f58867101a216415d81510a3205b200bc05b00120574008805f18be) (q (ReplayFast.packedGroup 2 0x2445c81c1021a08b44548399001a09d4050818f0026017c0be8c9901260172009c01d10c1000600180a1031e000460480548003000c0508c09031e00040e680350e3e013a007c007001200bc01e80030142007c008818f001e22e40a282c111520704151800d00260aec55d8ab514622b0413b820e8027) (ReplayFast.packedGroup 1 0xc138800b051a0002001c03f003d000600f8005003e00fc00780ef000e00bc007801f0022000c0008145007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21646 : (runProg 6 (evenMask 217) (s21646,get4 s21646 0) p21646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h26 h36 h70 h76 h78 h84 h88 h94 h102 h104 h106 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u104 (R u88 (R u70 Z395 70) 88) 104)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21646 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4755 u72 72) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1167,(R (R Z5569 u26 26) u106 106),Z1167,Z1167⟩,⟨Z2327,Z6663,Z2327,Z2327⟩,Z3101⟩,⟨⟨(R (R (R (R u70 Z297 70) u72 72) u78 78) u102 102),(R (R Z5070 u78 78) u84 84),(R (R (R (R u70 Z297 70) u72 72) u78 78) u102 102),(R (R (R (R u70 Z297 70) u72 72) u78 78) u102 102)⟩,⟨Z1421,(R (R Z5789 u102 102) u106 106),Z1421,Z1421⟩,⟨(R u113 Z2529 113),Z6845,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z5220 u84 84),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z6110,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2732 113),Z7248,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3536⟩,⟨⟨(R Z912 u84 84),(R (R Z5333 u26 26) u106 106),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2084,Z6326,Z2084,Z2084⟩,⟨(R u49 Z2917 49),(R Z7693 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3732⟩⟩,⟨⟨⟨Z35,(R (R Z4782 u72 72) u84 84),Z35,Z35⟩,⟨(R Z1259 u26 26),(R Z5601 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2354,Z6710,Z2354,Z2354⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),(R (R Z5114 u26 26) u78 78),(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1493,(R Z5840 u106 106),Z1493,Z1493⟩,⟨(R u49 Z2551 49),Z6878,(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3296 127)⟩,⟨⟨Z694,(R Z5247 u84 84),Z694,Z694⟩,⟨(R u36 Z1822 36),Z6162,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2775,Z7288,Z2775,Z2775⟩,Z3613⟩,⟨⟨Z974,(R Z5430 u26 26),Z974,Z974⟩,⟨Z2140,Z6454,Z2140,Z2140⟩,⟨Z2968,(R Z7736 u108 108),Z2968,Z2968⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4842 u72 72) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1324,(R Z5677 u102 102),Z1324,Z1324⟩,⟨Z2377,Z6762,Z2377,Z2377⟩,Z3197⟩,⟨⟨(R u65 Z452 65),(R Z5144 u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1522 u26 26),Z5868,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2622 113),(R Z7132 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3393⟩,⟨⟨(R u79 Z748 79),(R (R Z5280 u84 84) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1894,Z6203,Z1894,Z1894⟩,⟨(R u63 Z2814 63),(R Z7441 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3653⟩,⟨⟨Z1051,(R (R Z5514 u26 26) u106 106),Z1051,Z1051⟩,⟨Z2156,Z6538,Z2156,Z2156⟩,⟨(R Z3014 u106 106),Z7763,(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3842⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z4887 u72 72) u106 106),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1371,(R Z5732 u106 106),Z1371,Z1371⟩,⟨Z2477,(R Z6824 u108 108),Z2477,Z2477⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z550 79),(R Z5181 u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1631 u24 24),Z5990,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2678,Z7173,Z2678,Z2678⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5301 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1950 u6 6) u40 40),Z6255,(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7651,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3684⟩,⟨⟨(R u88 (R u70 Z1105 70) 88),(R (R Z5535 u26 26) u106 106),(R u88 (R u70 Z1105 70) 88),(R u88 (R u70 Z1105 70) 88)⟩,⟨Z2243,Z6579,Z2243,Z2243⟩,⟨(R u127 Z3062 127),(R Z7843 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4760 u72 72) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1217 88),(R Z5579 u26 26),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2331,(R Z6674 u108 108),Z2331,Z2331⟩,Z3112⟩,⟨⟨(R u15 Z308 15),(R (R Z5079 u78 78) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u76 Z1430 76),(R (R Z5799 u102 102) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2537 113),(R Z6851 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5226 u26 26) u84 84) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,Z6131,Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z7253,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3557⟩,⟨⟨Z922,Z5340,Z922,Z922⟩,⟨Z2108,Z6346,Z2108,Z2108⟩,⟨(R u49 Z2930 49),(R Z7702 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4806 u72 72) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1265,(R Z5635 u106 106),Z1265,Z1265⟩,⟨Z2358,(R Z6743 u108 108),Z2358,Z2358⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5120 u78 78) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1497 u94 94),(R Z5846 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2571 113),(R Z7048 u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z726 15),(R Z5256 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1832 36),Z6174,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2779,Z7340,Z2779,Z2779⟩,Z3617⟩,⟨⟨Z984,Z5453,Z984,Z984⟩,⟨Z2144,(R Z6476 u108 108),Z2144,Z2144⟩,⟨(R Z2988 u26 26),Z7744,(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4852 u72 72) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1334,(R Z5691 u106 106),Z1334,Z1334⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),Z6771,(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,Z3209⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R (R Z5158 u78 78) u102 102) u106 106),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5887,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z7136,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3399⟩,⟨⟨(R u79 Z752 79),(R (R Z5284 u84 84) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1912,Z6218,Z1912,Z1912⟩,⟨(R u127 Z2837 127),(R (R Z7583 u94 94) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3661⟩,⟨⟨Z1059,(R Z5520 u26 26),Z1059,Z1059⟩,⟨Z2193,(R Z6550 u108 108),Z2193,Z2193⟩,⟨Z3018,Z7773,Z3018,Z3018⟩,Z3849⟩⟩,⟨⟨⟨(R Z218 u6 6),(R Z4896 u72 72),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1387,(R Z5737 u106 106),Z1387,Z1387⟩,⟨(R u104 Z2495 104),(R Z6830 u94 94),(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z557 79),(R Z5189 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5999,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2696 u84 84) u100 100),Z7180,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5307 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2004 104),Z6270,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2892 88),(R Z7673 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3699⟩,⟨⟨(R u88 (R u70 Z1114 70) 88),(R Z5539 u26 26),(R u88 (R u70 Z1114 70) 88),(R u88 (R u70 Z1114 70) 88)⟩,⟨Z2248,Z6591,Z2248,Z2248⟩,⟨Z3083,(R Z7847 u108 108),Z3083,Z3083⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4764 u72 72) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R (R Z1231 u72 72) u84 84) 88),(R Z5585 u26 26),(R u88 (R (R Z1231 u72 72) u84 84) 88),(R u88 (R (R Z1231 u72 72) u84 84) 88)⟩,⟨Z2345,(R Z6682 u108 108),Z2345,Z2345⟩,(R Z3120 u108 108)⟩,⟨⟨(R u79 Z340 79),(R (R Z5104 u26 26) u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1442 u84 84),(R Z5810 u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2543 49),Z6859,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z658 79),(R (R Z5233 u26 26) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1809,Z6146,Z1809,Z1809⟩,⟨Z2753,Z7262,Z2753,Z2753⟩,Z3572⟩,⟨⟨Z962,(R (R Z5383 u102 102) u106 106),Z962,Z962⟩,⟨(R Z2130 u106 106),Z6414,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2946 113),(R Z7722 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4817 u26 26) u72 72) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1283,Z5652,Z1283,Z1283⟩,⟨Z2362,Z6752,Z2362,Z2362⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z5129 u78 78) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1504,(R Z5850 u106 106),Z1504,Z1504⟩,⟨(R u113 Z2575 113),Z7067,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3320⟩,⟨⟨(R u15 Z732 15),(R (R Z5261 u84 84) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u36 Z1840 36) u40 40),Z6186,(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨Z2794,(R Z7357 u108 108),Z2794,Z2794⟩,Z3632⟩,⟨⟨(R Z995 u24 24),(R Z5481 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2148,(R Z6494 u94 94),Z2148,Z2148⟩,⟨Z2992,Z7755,Z2992,Z2992⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4856 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1340 u94 94),(R Z5717 u102 102),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6777,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3224⟩,⟨⟨(R u76 Z499 76),(R (R Z5162 u78 78) u102 102),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5959,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,Z7161,Z2645,Z2645⟩,Z3420⟩,⟨⟨(R u15 Z761 15),(R Z5291 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1920 u102 102),Z6226,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),(R Z7639 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3670⟩,⟨⟨Z1072,(R Z5526 u26 26),Z1072,Z1072⟩,⟨Z2229,Z6557,Z2229,Z2229⟩,⟨(R u63 Z3037 63),(R Z7808 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3860⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R (R Z5059 u26 26) u78 78) u84 84),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1392,Z5744,Z1392,Z1392⟩,⟨(R u49 Z2512 49),(R Z6835 u94 94),(R u49 Z2512 49),(R u49 Z2512 49)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u76 Z602 76),(R Z5196 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6015,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,Z7186,Z2700,Z2700⟩,Z3510⟩,⟨⟨Z864,(R Z5311 u84 84),Z864,Z864⟩,⟨(R u104 Z2013 104),Z6286,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2899 104),(R Z7680 u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3706⟩,⟨⟨Z1141,(R (R Z5556 u26 26) u102 102),Z1141,Z1141⟩,⟨(R u36 Z2256 36),(R Z6611 u108 108),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3091,Z4267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4770 u26 26) u72 72) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,(R Z5591 u106 106),Z1235,Z1235⟩,⟨Z2350,Z6695,Z2350,Z2350⟩,Z3124⟩,⟨⟨(R Z349 u72 72),(R (R Z5110 u26 26) u78 78),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1470,(R Z5818 u106 106),Z1470,Z1470⟩,⟨(R u49 Z2547 49),Z6871,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3292 127)⟩,⟨⟨Z677,(R (R Z5240 u84 84) u106 106),Z677,Z677⟩,⟨(R Z1815 u100 100),Z6154,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2767,Z7279,Z2767,Z2767⟩,Z3585⟩,⟨⟨(R Z967 u84 84),(R Z5420 u26 26),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2135,Z6434,Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R Z7727 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4824 u26 26) u72 72),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1316,Z5661,Z1316,Z1316⟩,⟨Z2366,Z6756,Z2366,Z2366⟩,Z3186⟩,⟨⟨(R u65 Z446 65),(R Z5136 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1515,Z5860,Z1515,Z1515⟩,⟨(R u49 Z2598 49),(R Z7118 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3326⟩,⟨⟨(R u79 Z743 79),(R Z5266 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,Z6195,Z1873,Z1873⟩,⟨(R Z2804 u102 102),(R Z7391 u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3642⟩,⟨⟨Z1044,(R Z5492 u106 106),Z1044,Z1044⟩,⟨Z2152,(R (R Z6515 u94 94) u108 108),Z2152,Z2152⟩,⟨Z3004,(R Z7759 u108 108),Z3004,Z3004⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4870 u72 72) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1364,(R Z5721 u102 102),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6791,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R Z3228 u94 94)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5174 u78 78) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1627 u24 24),Z5967,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2665,(R Z7165 u108 108),Z2665,Z2665⟩,Z3456⟩,⟨⟨(R u15 Z768 15),(R (R Z5296 u84 84) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1932,Z6242,Z1932,Z1932⟩,⟨Z2859,Z7643,Z2859,Z2859⟩,Z3677⟩,⟨⟨Z1083,(R Z5530 u26 26),Z1083,Z1083⟩,⟨(R Z2237 u108 108),Z6563,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3051 127),(R Z7834 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z5064 u78 78) u84 84) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1401,Z5749,Z1401,Z1401⟩,⟨(R u113 Z2525 113),Z6839,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u76 Z612 76),(R (R Z5208 u26 26) u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1712,Z6027,Z1712,Z1712⟩,⟨(R u49 Z2718 49),Z7235,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3521⟩,⟨⟨(R Z888 u26 26),(R Z5327 u26 26),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104),Z6298,(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7687,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3718⟩,⟨⟨(R u88 Z1156 88),(R Z5564 u26 26),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2318,Z6627,Z2318,Z2318⟩,Z3095,(R Z4519 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4756 u72 72) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1181,(R (R Z5570 u26 26) u106 106),Z1181,Z1181⟩,⟨Z2328,Z6666,Z2328,Z2328⟩,Z3106⟩,⟨⟨(R (R (R u70 Z298 70) u78 78) u102 102),(R (R Z5071 u78 78) u84 84),(R (R (R u70 Z298 70) u78 78) u102 102),(R (R (R u70 Z298 70) u78 78) u102 102)⟩,⟨(R u76 Z1423 76),(R (R Z5796 u102 102) u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2530 113),Z6846,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z5222 u26 26) u84 84),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6118,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2733 113),Z7249,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3542⟩,⟨⟨(R Z913 u84 84),(R Z5337 u26 26),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2104,(R Z6330 u108 108),Z2104,Z2104⟩,⟨(R u49 Z2920 49),(R Z7694 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4783 u72 72) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1260 u26 26),Z5606,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2355,Z6711,Z2355,Z2355⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5115 u78 78),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1494 u94 94),(R Z5841 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2568 113),Z6881,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z695 u6 6),(R (R Z5249 u84 84) u102 102),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u36 Z1826 36),Z6163,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2776,Z7290,Z2776,Z2776⟩,Z3614⟩,⟨⟨Z978,(R Z5436 u106 106),Z978,Z978⟩,⟨Z2141,Z6455,Z2141,Z2141⟩,⟨Z2977,Z7737,Z2977,Z2977⟩,Z3771⟩⟩,⟨⟨⟨Z88,(R Z4844 u72 72),Z88,Z88⟩,⟨Z1328,(R Z5678 u102 102),Z1328,Z1328⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),Z6767,(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,Z3200⟩,⟨⟨Z459,(R Z5146 u78 78),Z459,Z459⟩,⟨(R Z1525 u26 26),Z5869,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2623 113),Z7133,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3394⟩,⟨⟨(R u79 Z749 79),(R (R Z5281 u84 84) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1896,Z6210,Z1896,Z1896⟩,⟨(R u63 Z2815 63),Z7449,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3654⟩,⟨⟨Z1052,(R Z5515 u26 26),Z1052,Z1052⟩,⟨Z2157,Z6539,Z2157,Z2157⟩,⟨(R Z3015 u106 106),Z7765,(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3845⟩⟩,⟨⟨⟨Z194,(R (R Z4888 u72 72) u106 106),Z194,Z194⟩,⟨Z1375,(R Z5733 u106 106),Z1375,Z1375⟩,⟨(R Z2478 u40 40),Z6825,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z551 79),(R Z5183 u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u88 Z1649 88),Z5991,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2684,Z7176,Z2684,Z2684⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5302 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z6258,Z1977,Z1977⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7655 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3686⟩,⟨⟨(R u88 Z1106 88),(R Z5536 u26 26),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u36 Z2244 36),(R Z6582 u108 108),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3063 127),(R Z7844 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4761 u72 72) u78 78) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1223 88),(R Z5582 u26 26),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2342,(R Z6675 u108 108),Z2342,Z2342⟩,Z3115⟩,⟨⟨(R u15 Z309 15),(R (R Z5081 u78 78) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u76 Z1432 76),(R (R Z5800 u102 102) u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2540 113),Z6852,(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5228 u26 26) u84 84) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1770 36),Z6135,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2744 113),Z7254,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3559⟩,⟨⟨Z926,(R Z5354 u102 102),Z926,Z926⟩,⟨Z2109,(R Z6406 u94 94),Z2109,Z2109⟩,⟨(R u49 Z2932 49),(R Z7708 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4813 u26 26) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1267,(R Z5636 u106 106),Z1267,Z1267⟩,⟨Z2359,Z6747,Z2359,Z2359⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z415 1),(R Z5125 u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1499,(R Z5847 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2572 113),Z7049,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3316⟩,⟨⟨(R u15 Z727 15),(R Z5257 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1833 36),Z6175,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2781,(R Z7343 u94 94),Z2781,Z2781⟩,Z3618⟩,⟨⟨Z985,(R Z5455 u102 102),Z985,Z985⟩,⟨Z2145,Z6482,Z2145,Z2145⟩,⟨(R Z2989 u26 26),Z7745,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4853 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1335 u94 94),Z5704,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),(R Z6774 u108 108),(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,Z3214⟩,⟨⟨(R Z484 u26 26),(R (R Z5159 u78 78) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5895,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z7144,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3412⟩,⟨⟨(R u79 Z754 79),(R (R Z5285 u84 84) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1913,Z6219,Z1913,Z1913⟩,⟨(R u127 Z2840 127),Z7593,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3663⟩,⟨⟨Z1065,(R Z5521 u26 26),Z1065,Z1065⟩,⟨Z2210,(R Z6551 u108 108),Z2210,Z2210⟩,⟨(R u63 Z3019 63),(R Z7788 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3854⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4901 u72 72),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1388,Z5739,Z1388,Z1388⟩,⟨(R Z2503 u108 108),(R Z6831 u94 94),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u76 Z593 76),(R Z5190 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6007,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z7183 u108 108),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5308 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2006 104),(R Z6274 u108 108),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7675,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3701⟩,⟨⟨(R u88 (R u70 Z1118 70) 88),(R Z5540 u26 26),(R u88 (R u70 Z1118 70) 88),(R u88 (R u70 Z1118 70) 88)⟩,⟨(R u36 Z2250 36),Z6595,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3085,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4765 u72 72) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R Z1232 u72 72) 88),(R Z5586 u26 26),(R u88 (R Z1232 u72 72) 88),(R u88 (R Z1232 u72 72) 88)⟩,⟨Z2347,(R Z6683 u108 108),Z2347,Z2347⟩,(R Z3121 u108 108)⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5106 u26 26) u78 78) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1447,(R Z5813 u102 102),Z1447,Z1447⟩,⟨(R u49 Z2544 49),Z6860,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z659 79),(R (R Z5234 u26 26) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1812 u100 100),Z6147,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2755,Z7268,Z2755,Z2755⟩,Z3575⟩,⟨⟨(R Z964 u84 84),(R Z5400 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2131 u106 106),Z6418,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2947 113),(R (R Z7723 u94 94) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4819 u26 26) u72 72) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1285,(R Z5654 u102 102),Z1285,Z1285⟩,⟨Z2363,(R Z6753 u94 94),Z2363,Z2363⟩,Z3175⟩,⟨⟨(R u65 Z437 65),(R (R Z5131 u78 78) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1508,(R Z5851 u106 106),Z1508,Z1508⟩,⟨(R u113 Z2576 113),Z7108,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3322⟩,⟨⟨(R u15 Z735 15),(R Z5262 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z6190 u94 94),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨Z2797,Z7359,Z2797,Z2797⟩,Z3635⟩,⟨⟨(R Z996 u24 24),(R Z5488 u106 106),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2149,(R Z6495 u94 94),Z2149,Z2149⟩,⟨Z2995,Z7756,Z2995,Z2995⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4857 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1343,(R (R Z5718 u102 102) u106 106),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6782 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R Z3225 u94 94)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z5163 u78 78) u102 102),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5962,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,Z7162,Z2647,Z2647⟩,Z3451⟩,⟨⟨(R u15 Z762 15),(R (R Z5292 u84 84) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1922 u102 102),Z6227,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),(R Z7640 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3672⟩,⟨⟨Z1075,(R Z5527 u26 26),Z1075,Z1075⟩,⟨Z2230,Z6558,Z2230,Z2230⟩,⟨(R u127 Z3045 127),(R Z7809 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5060 u78 78) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1393,Z5745,Z1393,Z1393⟩,⟨(R u49 Z2515 49),(R Z6836 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u76 Z603 76),(R Z5197 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6018,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),Z7199,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3512⟩,⟨⟨(R Z885 u26 26),(R Z5312 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2029,Z6287,Z2029,Z2029⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7681 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3708⟩,⟨⟨Z1142,(R (R Z5557 u26 26) u102 102),Z1142,Z1142⟩,⟨(R u36 Z2259 36),Z6615,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3092,(R Z4419 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4773 u72 72) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1248,Z5596,Z1248,Z1248⟩,⟨Z2351,Z6702,Z2351,Z2351⟩,(R u63 Z3127 63)⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R (R Z5111 u26 26) u78 78),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1471,(R Z5819 u106 106),Z1471,Z1471⟩,⟨(R u49 Z2548 49),(R Z6875 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3293 127)⟩,⟨⟨Z683,(R Z5243 u84 84),Z683,Z683⟩,⟨Z1817,Z6155,Z1817,Z1817⟩,⟨Z2768,(R Z7284 u108 108),Z2768,Z2768⟩,Z3589⟩,⟨⟨Z969,(R (R Z5424 u26 26) u106 106),Z969,Z969⟩,⟨Z2137,Z6438,Z2137,Z2137⟩,⟨(R u113 Z2956 113),(R Z7728 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4825 u26 26) u72 72),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1317,Z5662,Z1317,Z1317⟩,⟨Z2367,(R Z6759 u108 108),Z2367,Z2367⟩,Z3194⟩,⟨⟨(R u65 Z447 65),(R Z5137 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1516,Z5862,Z1516,Z1516⟩,⟨(R u49 Z2609 49),(R Z7119 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3335⟩,⟨⟨(R u79 Z744 79),(R Z5267 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1881,Z6198,Z1881,Z1881⟩,⟨Z2806,Z7392,Z2806,Z2806⟩,Z3644⟩,⟨⟨Z1045,(R Z5493 u106 106),Z1045,Z1045⟩,⟨Z2153,(R Z6530 u94 94),Z2153,Z2153⟩,⟨Z3006,(R Z7760 u108 108),Z3006,Z3006⟩,Z3830⟩⟩,⟨⟨⟨Z141,(R Z4878 u72 72),Z141,Z141⟩,⟨Z1366,(R Z5722 u102 102),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6814,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R Z3229 u94 94)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5175 u78 78) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1628 u24 24),Z5971,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u36 Z2666 36),(R Z7166 u108 108),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3458⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5297 u84 84) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1941,Z6246,Z1941,Z1941⟩,⟨Z2860,(R Z7647 u108 108),Z2860,Z2860⟩,Z3679⟩,⟨⟨Z1085,(R Z5531 u26 26),Z1085,Z1085⟩,⟨(R Z2238 u108 108),Z6566,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3056 127),(R Z7835 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3866⟩⟩,⟨⟨⟨(R (R (R u70 Z294 70) u72 72) u78 78),(R (R (R Z5066 u78 78) u84 84) u106 106),(R (R (R u70 Z294 70) u72 72) u78 78),(R (R (R u70 Z294 70) u72 72) u78 78)⟩,⟨Z1403,Z5750,Z1403,Z1403⟩,⟨(R u113 Z2526 113),Z6840,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z5211 u84 84),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u36 Z1723 36),Z6102,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2719 49),(R Z7238 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3522⟩,⟨⟨(R Z889 u26 26),(R Z5328 u26 26),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),(R Z6307 u94 94),(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7688 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3719⟩,⟨⟨(R u88 Z1159 88),(R (R Z5566 u26 26) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2319,(R Z6654 u108 108),Z2319,Z2319⟩,Z3096,(R Z4663 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4757 u72 72) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1210 88),(R (R Z5571 u26 26) u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2329,Z6667,Z2329,Z2329⟩,Z3108⟩,⟨⟨(R (R (R (R u70 Z299 70) u72 72) u78 78) u102 102),(R (R Z5072 u78 78) u84 84),(R (R (R (R u70 Z299 70) u72 72) u78 78) u102 102),(R (R (R (R u70 Z299 70) u72 72) u78 78) u102 102)⟩,⟨Z1424,(R (R Z5797 u102 102) u106 106),Z1424,Z1424⟩,⟨(R u113 Z2531 113),Z6847,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3266 63)⟩,⟨⟨Z618,(R (R Z5223 u26 26) u84 84),Z618,Z618⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6126 u94 94),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2738 113),Z7251,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3543⟩,⟨⟨(R Z914 u84 84),(R Z5338 u26 26),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2105,(R Z6331 u108 108),Z2105,Z2105⟩,⟨(R u49 Z2921 49),(R Z7695 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4788 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1262,(R (R Z5618 u102 102) u106 106),Z1262,Z1262⟩,⟨Z2356,(R Z6737 u94 94),Z2356,Z2356⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),(R Z5116 u78 78),(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨(R Z1495 u94 94),(R Z5843 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2569 113),Z7043,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z696 u6 6),(R (R Z5251 u84 84) u106 106),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u36 Z1827 36),Z6166,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2777,Z7304,Z2777,Z2777⟩,Z3615⟩,⟨⟨Z979,(R Z5445 u102 102),Z979,Z979⟩,⟨Z2142,Z6459,Z2142,Z2142⟩,⟨Z2986,Z7738,Z2986,Z2986⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4848 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1329,(R Z5679 u102 102),Z1329,Z1329⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6768 u94 94),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3201⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z5147 u78 78),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1553,Z5872,Z1553,Z1553⟩,⟨(R u113 Z2624 113),Z7134,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3395⟩,⟨⟨(R u79 Z750 79),(R (R Z5282 u84 84) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1897,(R Z6214 u108 108),Z1897,Z1897⟩,⟨(R u63 Z2826 63),Z7450,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3656⟩,⟨⟨Z1057,(R Z5518 u26 26),Z1057,Z1057⟩,⟨Z2162,Z6546,Z2162,Z2162⟩,⟨(R Z3016 u106 106),Z7766,(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4892 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1376,(R Z5735 u106 106),Z1376,Z1376⟩,⟨(R Z2479 u40 40),Z6826,(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z555 79),(R Z5185 u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u88 Z1650 88),Z5994,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2694 u100 100),(R Z7177 u94 94),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5304 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2001 u40 40),Z6259,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2886,Z7657,Z2886,Z2886⟩,Z3688⟩,⟨⟨(R u70 Z1108 70),(R Z5537 u26 26),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2245,(R Z6583 u108 108),Z2245,Z2245⟩,⟨Z3068,(R Z7845 u108 108),Z3068,Z3068⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4762 u72 72) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R Z5583 u26 26),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨Z2343,(R Z6678 u108 108),Z2343,Z2343⟩,(R Z3118 u108 108)⟩,⟨⟨(R u15 Z314 15),(R (R Z5093 u78 78) u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u76 Z1436 76),(R (R Z5801 u102 102) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2541,Z6853,Z2541,Z2541⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z656 79),(R (R Z5231 u26 26) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1791,Z6138,Z1791,Z1791⟩,⟨(R u113 Z2745 113),Z7255,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3560⟩,⟨⟨Z934,(R Z5356 u106 106),Z934,Z934⟩,⟨Z2121,Z6410,Z2121,Z2121⟩,⟨(R u113 Z2940 113),(R Z7710 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4814 u26 26) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1268,Z5641,Z1268,Z1268⟩,⟨Z2360,Z6748,Z2360,Z2360⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z423 1),(R Z5126 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1502,(R Z5848 u106 106),Z1502,Z1502⟩,⟨(R u113 Z2573 113),Z7058,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3317⟩,⟨⟨(R u15 Z728 15),(R (R Z5259 u84 84) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1834 36),Z6182,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2788,(R (R Z7348 u94 94) u108 108),Z2788,Z2788⟩,Z3619⟩,⟨⟨Z986,(R Z5457 u106 106),Z986,Z986⟩,⟨Z2146,Z6487,Z2146,Z2146⟩,⟨(R Z2990 u26 26),Z7746,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4854 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1336 u94 94),Z5706,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6775,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3215⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z5160 u78 78) u102 102),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5915,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),(R Z7158 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3417⟩,⟨⟨(R u79 Z757 79),(R Z5289 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),Z6222,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2841 127),Z7594,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3665⟩,⟨⟨Z1070,(R (R Z5523 u26 26) u102 102),Z1070,Z1070⟩,⟨Z2212,Z6554,Z2212,Z2212⟩,⟨(R u63 Z3024 63),(R Z7790 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3858⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4902 u72 72),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1389,Z5740,Z1389,Z1389⟩,⟨(R u49 Z2510 49),(R Z6833 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u76 Z594 76),(R Z5191 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6010 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2698 u84 84) u100 100),Z7184,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5309 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2007 104),(R Z6275 u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2897 104),(R Z7678 u108 108),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3703⟩,⟨⟨(R u70 Z1121 70),(R Z5541 u26 26),(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨(R u36 Z2253 36),Z6599,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3086,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4766 u72 72) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),Z5587,(R u88 (R (R Z1233 u72 72) u84 84) 88),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨Z2348,(R Z6686 u108 108),Z2348,Z2348⟩,(R Z3122 u108 108)⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5108 u26 26) u78 78) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1452,(R Z5815 u102 102),Z1452,Z1452⟩,⟨(R u49 Z2545 49),Z6861,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z660 79),(R Z5236 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1813 u100 100),(R Z6150 u108 108),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2756,Z7269,Z2756,Z2756⟩,Z3578⟩,⟨⟨(R Z965 u84 84),(R Z5418 u26 26),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2133 u106 106),(R Z6430 u108 108),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2952 113),(R (R Z7724 u94 94) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4822 u26 26) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1286,(R Z5656 u106 106),Z1286,Z1286⟩,⟨Z2364,Z6754,Z2364,Z2364⟩,Z3177⟩,⟨⟨(R u65 Z440 65),(R Z5134 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1510,(R Z5852 u106 106),Z1510,Z1510⟩,⟨(R u113 Z2577 113),(R Z7113 u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3324⟩,⟨⟨(R u15 Z741 15),(R Z5264 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z6191 u94 94),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R Z2800 u102 102),Z7361,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3639⟩,⟨⟨Z1023,(R Z5490 u106 106),Z1023,Z1023⟩,⟨Z2150,(R Z6503 u94 94),Z2150,Z2150⟩,⟨Z2998,Z7757,Z2998,Z2998⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4858 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1355,(R Z5719 u102 102),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6783,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R Z3226 u94 94)⟩,⟨⟨Z512,(R (R Z5164 u78 78) u102 102),Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5963,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2655 36),(R Z7163 u108 108),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3452⟩,⟨⟨(R u15 Z766 15),(R (R Z5294 u84 84) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1929,Z6230,Z1929,Z1929⟩,⟨(R u127 Z2850 127),(R Z7641 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3674⟩,⟨⟨Z1076,(R Z5528 u26 26),Z1076,Z1076⟩,⟨Z2235,Z6559,Z2235,Z2235⟩,⟨(R u127 Z3049 127),(R Z7810 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5061 u78 78) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1394,Z5747,Z1394,Z1394⟩,⟨(R u49 Z2518 49),(R Z6837 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u76 Z605 76),(R Z5205 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6019,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),(R Z7227 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3514⟩,⟨⟨(R Z886 u26 26),Z5315,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u104 Z2064 104),Z6290,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2902 104),Z7683,(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3710⟩,⟨⟨(R Z1153 u24 24),(R (R Z5558 u26 26) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2265 u12 12),Z6623,(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3093,Z4511⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4777 u72 72) u84 84) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1256 u26 26),Z5597,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2352,Z6703,Z2352,Z2352⟩,(R u63 Z3128 63)⟩,⟨⟨(R (R Z375 u6 6) u40 40),(R (R Z5112 u26 26) u78 78),(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨Z1490,(R Z5822 u106 106),Z1490,Z1490⟩,⟨(R u49 Z2549 49),(R Z6876 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3294 127)⟩,⟨⟨Z690,(R Z5244 u84 84),Z690,Z690⟩,⟨(R u36 Z1820 36),Z6158,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2769,(R Z7286 u108 108),Z2769,Z2769⟩,Z3591⟩,⟨⟨Z972,(R Z5427 u26 26),Z972,Z972⟩,⟨Z2138,Z6442,Z2138,Z2138⟩,⟨(R u113 Z2958 113),(R Z7730 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4838 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1318,(R (R Z5673 u102 102) u106 106),Z1318,Z1318⟩,⟨Z2368,Z6760,Z2368,Z2368⟩,Z3195⟩,⟨⟨(R u65 Z449 65),(R (R Z5139 u78 78) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1520,Z5865,Z1520,Z1520⟩,⟨(R u49 Z2610 49),(R (R Z7123 u94 94) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3366⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5278 u84 84) u102 102) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1892,Z6199,Z1892,Z1892⟩,⟨(R u63 Z2808 63),Z7395,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3651⟩,⟨⟨Z1046,(R Z5509 u26 26),Z1046,Z1046⟩,⟨Z2154,Z6534,Z2154,Z2154⟩,⟨Z3009,(R Z7761 u108 108),Z3009,Z3009⟩,Z3831⟩⟩,⟨⟨⟨Z153,(R Z4882 u72 72),Z153,Z153⟩,⟨Z1369,(R Z5723 u102 102),Z1369,Z1369⟩,⟨Z2454,(R Z6818 u94 94),Z2454,Z2454⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5176 u78 78) u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1629,Z5979,Z1629,Z1629⟩,⟨(R u36 Z2667 36),Z7169,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3460⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5299 u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1946 u6 6) u40 40),(R Z6250 u94 94),(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7648,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3680⟩,⟨⟨Z1094,(R (R Z5533 u26 26) u102 102),Z1094,Z1094⟩,⟨(R Z2240 u108 108),Z6567,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3057 127),(R Z7836 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3873⟩⟩,⟨⟨⟨(R (R (R (R u70 Z295 70) u72 72) u78 78) u102 102),(R (R Z5067 u78 78) u84 84),(R (R (R (R u70 Z295 70) u72 72) u78 78) u102 102),(R (R (R (R u70 Z295 70) u72 72) u78 78) u102 102)⟩,⟨Z1412,Z5751,Z1412,Z1412⟩,⟨(R u113 Z2527 113),(R Z6843 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z5215 u84 84) u106 106),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1737,Z6103,Z1737,Z1737⟩,⟨(R u113 Z2727 113),(R (R Z7243 u94 94) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3524⟩,⟨⟨Z908,(R Z5329 u26 26),Z908,Z908⟩,⟨(R u104 (R (R (R Z2082 u72 72) u100 100) u102 102) 104),Z6310,(R u104 (R (R (R Z2082 u72 72) u100 100) u102 102) 104),(R u104 (R (R (R Z2082 u72 72) u100 100) u102 102) 104)⟩,⟨Z2912,(R Z7689 u94 94),Z2912,Z2912⟩,Z3722⟩,⟨⟨(R u88 Z1161 88),(R (R Z5567 u26 26) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2321,(R Z6655 u108 108),Z2321,Z2321⟩,Z3097,(R (R (R Z4751 u72 72) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4759 u72 72) u78 78) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1212 88),(R Z5575 u26 26),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2330,Z6670,Z2330,Z2330⟩,Z3110⟩,⟨⟨Z300,(R Z5076 u78 78),Z300,Z300⟩,⟨(R u76 Z1426 76),(R (R Z5798 u102 102) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2534 113),Z6848,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z621 15),(R (R Z5224 u26 26) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6130,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2739 113),(R Z7252 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3553⟩,⟨⟨Z917,(R Z5339 u26 26),Z917,Z917⟩,⟨Z2107,Z6334,Z2107,Z2107⟩,⟨(R u49 Z2927 49),(R (R Z7700 u94 94) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4799 u26 26) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1264,(R Z5623 u102 102),Z1264,Z1264⟩,⟨Z2357,Z6738,Z2357,Z2357⟩,(R u127 Z3154 127)⟩,⟨⟨Z406,(R (R Z5118 u78 78) u102 102),Z406,Z406⟩,⟨(R Z1496 u94 94),(R Z5844 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2570 113),Z7047,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R Z697 u6 6),(R Z5255 u84 84),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u36 Z1828 36),Z6170,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2778,(R Z7338 u108 108),Z2778,Z2778⟩,Z3616⟩,⟨⟨Z980,(R Z5447 u106 106),Z980,Z980⟩,⟨Z2143,(R Z6474 u108 108),Z2143,Z2143⟩,⟨(R Z2987 u26 26),(R Z7743 u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4850 u72 72) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1330,(R Z5690 u106 106),Z1330,Z1330⟩,⟨(R (R Z2398 u78 78) u102 102),Z6769,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,Z3208⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z5157 u78 78) u102 102),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5883,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),Z7135,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3397⟩,⟨⟨(R u79 Z751 79),(R (R Z5283 u84 84) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,(R Z6215 u108 108),Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R Z7573 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3658⟩,⟨⟨Z1058,(R Z5519 u26 26),Z1058,Z1058⟩,⟨Z2189,Z6547,Z2189,Z2189⟩,⟨(R Z3017 u106 106),Z7767,(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4893 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1382,(R Z5736 u106 106),Z1382,Z1382⟩,⟨(R u104 Z2494 104),(R Z6829 u94 94),(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u63 Z3245 63)⟩,⟨⟨(R u79 Z556 79),(R Z5186 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1655 u94 94),Z5995,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2695 u84 84),Z7178,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5305 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2002 u40 40),Z6262,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2891 104),(R Z7662 u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3697⟩,⟨⟨(R u70 Z1112 70),(R Z5538 u26 26),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨(R u36 Z2247 36),Z6590,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3071,(R Z7846 u108 108),Z3071,Z3071⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4763 u72 72) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z5584 u26 26),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2344,(R Z6679 u108 108),Z2344,Z2344⟩,Z3119⟩,⟨⟨(R u15 Z320 15),(R (R Z5103 u26 26) u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u76 Z1439 76),(R Z5807 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2542 49),(R Z6858 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z657 79),(R (R Z5232 u26 26) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1808,Z6139,Z1808,Z1808⟩,⟨Z2750,Z7256,Z2750,Z2750⟩,Z3561⟩,⟨⟨Z935,(R Z5364 u102 102),Z935,Z935⟩,⟨Z2128,Z6411,Z2128,Z2128⟩,⟨(R u113 Z2943 113),(R (R Z7718 u94 94) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3745⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4815 u26 26) u72 72),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1282,Z5648,Z1282,Z1282⟩,⟨Z2361,Z6749,Z2361,Z2361⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z426 1),(R Z5127 u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1503,(R Z5849 u106 106),Z1503,Z1503⟩,⟨(R u113 Z2574 113),(R Z7063 u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3318⟩,⟨⟨(R u15 Z731 15),(R Z5260 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1838 36),Z6183,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2790,(R Z7350 u94 94),Z2790,Z2790⟩,Z3620⟩,⟨⟨Z990,(R (R Z5474 u102 102) u106 106),Z990,Z990⟩,⟨Z2147,Z6490,Z2147,Z2147⟩,⟨(R Z2991 u26 26),(R Z7754 u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4855 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1339 u94 94),Z5707,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6776,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3220⟩,⟨⟨(R u76 Z488 76),(R (R Z5161 u78 78) u102 102),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5935 u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),Z7159,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3418⟩,⟨⟨(R u15 Z760 15),(R Z5290 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1919 u102 102),Z6223,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),(R (R Z7638 u94 94) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3666⟩,⟨⟨Z1071,(R (R Z5525 u26 26) u106 106),Z1071,Z1071⟩,⟨Z2214,Z6555,Z2214,Z2214⟩,⟨(R u63 Z3025 63),Z7791,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3859⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4903 u72 72),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1390,Z5741,Z1390,Z1390⟩,⟨(R u49 Z2511 49),(R (R Z6834 u94 94) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u76 Z599 76),(R Z5192 u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6011 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2699 u84 84) u100 100),Z7185,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3508⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5310 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),Z6282,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2898 88),(R Z7679 u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3704⟩,⟨⟨Z1129,(R (R (R Z5552 u26 26) u102 102) u106 106),Z1129,Z1129⟩,⟨Z2254,(R Z6610 u108 108),Z2254,Z2254⟩,Z3087,(R (R Z4154 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4767 u72 72) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R (R Z1234 u72 72) u84 84) 88),(R Z5589 u102 102),(R u88 (R (R Z1234 u72 72) u84 84) 88),(R u88 (R (R Z1234 u72 72) u84 84) 88)⟩,⟨Z2349,(R Z6687 u108 108),Z2349,Z2349⟩,(R Z3123 u108 108)⟩,⟨⟨(R u79 Z346 79),(R (R Z5109 u26 26) u78 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1465,(R Z5816 u102 102),Z1465,Z1465⟩,⟨(R u49 Z2546 49),Z6870,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z669 u78 78),(R (R Z5238 u84 84) u102 102),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1814 u100 100),(R Z6151 u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2761,Z7270,Z2761,Z2761⟩,Z3579⟩,⟨⟨(R Z966 u84 84),(R Z5419 u26 26),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2134 u106 106),(R Z6431 u108 108),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2953 113),(R (R Z7726 u94 94) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4823 u26 26) u72 72),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1287,Z5659,Z1287,Z1287⟩,⟨Z2365,Z6755,Z2365,Z2365⟩,Z3182⟩,⟨⟨(R u65 Z441 65),(R Z5135 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1514,Z5858,Z1514,Z1514⟩,⟨Z2593,Z7117,Z2593,Z2593⟩,Z3325⟩,⟨⟨(R u79 Z742 79),(R Z5265 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z6194,Z1871,Z1871⟩,⟨(R Z2802 u102 102),(R Z7389 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3641⟩,⟨⟨Z1025,(R Z5491 u106 106),Z1025,Z1025⟩,⟨Z2151,(R (R Z6514 u94 94) u108 108),Z2151,Z2151⟩,⟨Z3002,Z7758,Z3002,Z3002⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4869 u72 72) u102 102) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1356,(R Z5720 u102 102),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6789,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R Z3227 u94 94)⟩,⟨⟨(R u15 Z531 15),(R (R Z5173 u78 78) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1606,Z5966,Z1606,Z1606⟩,⟨(R u36 Z2664 36),(R Z7164 u108 108),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3455⟩,⟨⟨(R u15 Z767 15),(R (R Z5295 u84 84) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1930,Z6234,Z1930,Z1930⟩,⟨(R u127 Z2852 127),(R Z7642 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3675⟩,⟨⟨Z1081,(R Z5529 u26 26),Z1081,Z1081⟩,⟨(R Z2236 u108 108),Z6562,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3050 127),(R Z7833 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5062 u78 78) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1399,Z5748,Z1399,Z1399⟩,⟨(R u49 Z2524 49),(R Z6838 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u76 Z608 76),(R Z5206 u84 84),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6023,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2713 49),(R Z7233 u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3517⟩,⟨⟨Z887,(R Z5320 u106 106),Z887,Z887⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u102 102) 104),Z6291,(R u104 (R (R (R Z2078 u72 72) u100 100) u102 102) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u102 102) 104)⟩,⟨(R u88 Z2903 88),Z7684,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3716⟩,⟨⟨(R Z1154 u24 24),(R (R Z5559 u26 26) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2295,Z6626,Z2295,Z2295⟩,Z3094,(R Z4517 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4781 u72 72) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1257 u26 26),(R Z5599 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2353,Z6706,Z2353,Z2353⟩,(R u63 Z3140 63)⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),(R (R Z5113 u26 26) u78 78),(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1492,Z5836,Z1492,Z1492⟩,⟨(R u49 Z2550 49),(R Z6877 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z693 u6 6),(R Z5246 u84 84),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u36 Z1821 36),Z6159,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2773,Z7287,Z2773,Z2773⟩,Z3602⟩,⟨⟨Z973,(R Z5429 u26 26),Z973,Z973⟩,⟨Z2139,(R Z6450 u94 94),Z2139,Z2139⟩,⟨Z2965,(R Z7731 u94 94),Z2965,Z2965⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4840 u72 72) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1323,(R Z5676 u102 102),Z1323,Z1323⟩,⟨Z2369,Z6761,Z2369,Z2369⟩,Z3196⟩,⟨⟨(R u65 Z450 65),(R (R Z5141 u78 78) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1521 u26 26),Z5866,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2621 113),Z7131,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3392⟩,⟨⟨(R u79 Z747 79),(R (R Z5279 u84 84) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1893,Z6202,Z1893,Z1893⟩,⟨(R u63 Z2811 63),(R Z7429 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3652⟩,⟨⟨Z1048,(R Z5510 u26 26),Z1048,Z1048⟩,⟨Z2155,Z6535,Z2155,Z2155⟩,⟨(R Z3012 u106 106),(R Z7762 u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3832⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4886 u72 72) u106 106),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1370,(R Z5724 u102 102),Z1370,Z1370⟩,⟨(R Z2476 u40 40),Z6819,(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5177 u78 78) u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1630 u24 24),Z5983,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2669,Z7171,Z2669,Z2669⟩,Z3464⟩,⟨⟨(R u79 Z794 79),(R Z5300 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1948 u6 6) u40 40),Z6254,(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7649,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3683⟩,⟨⟨(R u88 Z1103 88),(R Z5534 u26 26),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2241,Z6571,Z2241,Z2241⟩,⟨(R u127 Z3061 127),Z7839,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3874⟩⟩,⟨⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(R (R Z5069 u78 78) u84 84),(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5752,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u113 Z2528 113),Z6844,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3261 127)⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5219 u84 84),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z6106,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2731 113),(R Z7245 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3525⟩,⟨⟨(R Z911 u84 84),(R (R Z5331 u26 26) u102 102),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2083,Z6311,Z2083,Z2083⟩,⟨(R u49 Z2914 49),(R (R Z7692 u94 94) u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3730⟩,⟨⟨(R u88 Z1162 88),(R (R Z5568 u26 26) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2326,Z6662,Z2326,Z2326⟩,Z3099,(R (R (R Z4754 u26 26) u72 72) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21646 ok21646)
