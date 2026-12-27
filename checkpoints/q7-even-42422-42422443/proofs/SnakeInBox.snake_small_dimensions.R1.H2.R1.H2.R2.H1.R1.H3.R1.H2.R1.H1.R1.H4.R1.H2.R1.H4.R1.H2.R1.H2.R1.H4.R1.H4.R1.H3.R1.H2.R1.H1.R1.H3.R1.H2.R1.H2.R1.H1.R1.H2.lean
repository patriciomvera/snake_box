import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s36759 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980599029) (lf 909828286174543928) (lf 57349)) (node (lf 121506840682645) (lf 963877532305375248) (lf 9002812839971183280166) (lf 121506840682645)) (node (lf 846779546229620890) (lf 783709905562746904) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 68725987057741) (lf 981886979388571706) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 79791760605869320014209030) (lf 3326217) (lf 765688905285599240) (lf 79791760605869320014209030)) (node (lf 88255274378863047984037892) (lf 107214061240366) (lf 9003002008747719229510) (lf 88255274378863047984037892)) (node (lf 50033081294923) (lf 954848888547278876) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990891) (lf 9298140911126400680014) (lf 1990891) (lf 1990891))) (node (node (lf 26940249612301) (lf 3473719) (lf 1044956066809085960) (lf 26940249612301)) (node (lf 96218878664843) (lf 1008919579315667022) (lf 96218878664843) (lf 96218878664843)) (node (lf 62128917192781) (lf 954855487496159272) (lf 62128917192781) (lf 62128917192781)) (node (lf 16846250187) (lf 747674510333100044) (lf 16846250187) (lf 16846250187))) (node (node (lf 10268893319) (lf 3178845) (lf 990873288056373268) (lf 10268893319)) (node (lf 11289920815357227327522) (lf 100065222246416) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12618104422856248672278) (lf 927837185985019950) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135041812513980628) (lf 1004418176631062564) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1204363) (lf 1056863) (lf 990895278490615868) (lf 1204363)) (node (lf 516129) (lf 963877532842246168) (lf 1044932977064558640) (lf 516129)) (node (lf 16980091053) (lf 83570400493592) (lf 16980091053) (lf 16980091053)) (node (lf 139103053717661) (lf 1117009263874179144) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 13624500363) (lf 3326229) (lf 765702099425329160) (lf 13624500363)) (node (lf 96218610196615) (lf 1597516) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053955576127045770) (lf 6715389554328785485864) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2007269) (lf 1135024762163953750) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 3293509) (lf 6936723446222775697420) (lf 1812111379)) (node (lf 33538124898317) (lf 1117015865977405536) (lf 33538124898317) (lf 33538124898317)) (node (lf 15034097808) (lf 102266124582956) (lf 15034097808) (lf 15034097808)) (node (lf 7449960527) (lf 1004417075508805644) (lf 7449960527) (lf 7449960527))) (node (node (lf 10330428900450345598996) (lf 3342691) (lf 8117414150532183326740) (lf 10330428900450345598996)) (node (lf 93696104730988573316399126) (lf 981863889644355600) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711950549) (lf 12482838586) (lf 16711950549) (lf 16711950549)) (node (lf 2039929) (lf 1044926379995160614) (lf 2039929) (lf 2039929)))) (node (node (node (lf 303109) (lf 2023647) (lf 1004417079669555274) (lf 303109)) (node (lf 1237135) (lf 981870486713819164) (lf 1044949469739221040) (lf 1237135)) (node (lf 5704884297) (lf 6346436651858344083484) (lf 5704884297) (lf 5704884297)) (node (lf 1843297) (lf 1117005965339246668) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049483) (lf 3490079) (lf 891806189405683720) (lf 95118293049483)) (node (lf 31339370061863) (lf 107214598144054) (lf 31339370061863) (lf 31339370061863)) (node (lf 100949364644900102929465358) (lf 9150368779262130241576) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577781927) (lf 122604941836296) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 3391821) (lf 7674647252368028483596) (lf 7748434236364146507923)) (node (lf 12684992653) (lf 702640711539064848) (lf 12684992653) (lf 12684992653)) (node (lf 133605092909203) (lf 927836086473424940) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679219) (lf 801722103908155412) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537361555) (lf 3252619) (lf 7674593222366639472676) (lf 10537361555)) (node (lf 66524279136281) (lf 8265105194513416765456) (lf 66524279136281) (lf 66524279136281)) (node (lf 67626072694811) (lf 14362001484) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712114409) (lf 1099000916034355242) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 13355901063) (lf 3162371) (lf 1099000918584492112) (lf 13355901063)) (node (lf 1319065) (lf 11544059948) (lf 9003056040948131495986) (lf 1319065)) (node (lf 118211393151111) (lf 10469572636) (lf 118211393151111) (lf 118211393151111)) (node (lf 942181) (lf 123152819290188) (lf 942181) (lf 942181))) (node (node (lf 5301985295) (lf 3309867) (lf 846777889042399240) (lf 5301985295)) (node (lf 89462576903014139050622984) (lf 123158389325896) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8781650092566125265038) (lf 927833887450136616) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136355080093924) (lf 111057050353672) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 117108525703317) (lf 3227987) (lf 738671705970737172) (lf 117108525703317)) (node (lf 1071952929991475342) (lf 756683909751963664) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832804051) (lf 8265123224305089069100) (lf 14832804051) (lf 14832804051)) (node (lf 112434676557187077582389332) (lf 1098959680724262932) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 51129505521685) (lf 3408255) (lf 8560118002699601379364) (lf 51129505521685)) (node (lf 33539064487979) (lf 6420223625954293252120) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 136353804124246) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 127558314950704) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 155655) (lf 16980598973) (lf 1004418177973239864) (lf 155655)) (node (lf 103914386137229) (lf 89619862257680) (lf 7674755353052736733222) (lf 103914386137229)) (node (lf 1126002723126591642) (lf 10201137176) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725718556701) (lf 117653516157000) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 5033271307) (lf 3260685) (lf 846753699786227720) (lf 5033271307)) (node (lf 125905692598437) (lf 963877534318641198) (lf 9002947967751213940810) (lf 125905692598437)) (node (lf 58829979639883) (lf 85769423781916) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990819) (lf 8265105231896812109908) (lf 1990819) (lf 1990819))) (node (node (lf 82209907429036952849072140) (lf 3211577) (lf 666609713886167052) (lf 82209907429036952849072140)) (node (lf 102816082649227) (lf 1008922871206674467) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750363153) (lf 1008898683024703528) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980418733) (lf 122604942131212) (lf 16980418733) (lf 16980418733))) (node (node (lf 14429642899) (lf 3318163) (lf 9002812830075578630164) (lf 14429642899)) (node (lf 133603213631667) (lf 113259361976336) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134423) (lf 95665028399150) (lf 14430134423) (lf 14430134423)) (node (lf 8121147447) (lf 1044957720103157796) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597587) (lf 974959) (lf 909835982755938374) (lf 1597587)) (node (lf 778267) (lf 1135014318682636312) (lf 936849882931986480) (lf 778267)) (node (lf 516151) (lf 981868287690899480) (lf 516151) (lf 516151)) (node (lf 1135030266232520860) (lf 1117010363385823304) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 42332338626565) (lf 3473689) (lf 891802890870751240) (lf 42332338626565)) (node (lf 100617059360903) (lf 14362894422) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241755211) (lf 7600833269868454576168) (lf 6241755211) (lf 6241755211)) (node (lf 7449944167) (lf 1135030259722092640) (lf 7449944167) (lf 7449944167))) (node (node (lf 3422773267) (lf 3227975) (lf 6936741460621285212172) (lf 3422773267)) (node (lf 33538124849165) (lf 6346364587667236257808) (lf 33538124849165) (lf 33538124849165)) (node (lf 63228026216531) (lf 116559775957036) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040911055) (lf 1004423672578670604) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805780629) (lf 3285391) (lf 9002902902068126203924) (lf 10805780629)) (node (lf 101717107859607) (lf 1134986279256653840) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354475983060) (lf 136351925076026) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872528070710259515496) (lf 93464864096298) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 90169886736517) (lf 8658067577) (lf 1004423676739420234) (lf 90169886736517)) (node (lf 1318945) (lf 107212853608476) (lf 1098993765584617520) (lf 1318945)) (node (lf 1459221259950292996) (lf 7600815248872875294748) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 12986944728738600452128) (lf 1008922871206674508) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 6346382602072256233604) (lf 3227941) (lf 101158828245000) (lf 6346382602072256233604)) (node (lf 57728185999399) (lf 107214866546746) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405666967755) (lf 11274911784) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129454243913) (lf 122606552645640) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 15944596496389) (lf 3408207) (lf 7674692288364302270476) (lf 15944596496389)) (node (lf 26941189316623) (lf 8264843985735028801552) (lf 26941189316623) (lf 26941189316623)) (node (lf 8929206032956583854226) (lf 94565516804140) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577896691) (lf 891794096455729172) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550627475) (lf 3506553) (lf 7674611236765148987428) (lf 12550627475)) (node (lf 1405189058262794264) (lf 9150566924451595370512) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 121510733439179) (lf 16643981388) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185273) (lf 108858027065392) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 22541129293831) (lf 3260675) (lf 1044957723190165586) (lf 22541129293831)) (node (lf 1843361) (lf 107213927022636) (lf 9002956965054864048184) (lf 1843361)) (node (lf 1035945575395639430) (lf 123155772080156) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 942187) (lf 1135043453861691468) (lf 942187) (lf 942187))) (node (node (lf 13892722831) (lf 3359023) (lf 936852081955274760) (lf 13892722831)) (node (lf 128105521160357) (lf 116561319460940) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750412365) (lf 92366493515816) (lf 53331750412365) (lf 53331750412365)) (node (lf 136355080093864) (lf 115455096930312) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 7822122132367603810436) (lf 3359063) (lf 9002749779680795328532) (lf 7822122132367603810436)) (node (lf 26941189333009) (lf 6715389541134645952528) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510330785941) (lf 1116987273641852972) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936101522781798484) (lf 122606552743972) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 51131384569877) (lf 3539327) (lf 8560136017098110894116) (lf 51131384569877)) (node (lf 94905178124558541550600218) (lf 7822176175558769311768) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817037) (lf 136354475212896) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846315707) (lf 909824987639660594) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1138821) (lf 17249050845) (lf 1044957721445335096) (lf 1138821)) (node (lf 6936696433977169445004) (lf 878297595049787416) (lf 1044928579018031146) (lf 6936696433977169445004)) (node (lf 68723570860061) (lf 123155503644696) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890978005) (lf 954876376337989704) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 9597722763) (lf 3440913) (lf 738671705165299720) (lf 9597722763)) (node (lf 1026913085091496068) (lf 107214061568046) (lf 8560280156475442823248) (lf 1026913085091496068)) (node (lf 12175256455500821782538) (lf 8043708243428550230044) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 860261) (lf 1008922872280514644) (lf 860261) (lf 860261))) (node (node (lf 114909770817677) (lf 3506491) (lf 9002677717688710758412) (lf 114909770817677)) (node (lf 8633913990596238000266) (lf 981902379597906006) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 101553310987325458780586000) (lf 6715398563727063498796) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16913350828) (lf 1004403881369075724) (lf 16913350828) (lf 16913350828))) (node (node (lf 7896026202252887867526) (lf 3473761) (lf 7674674278363839266836) (lf 7896026202252887867526)) (node (lf 1089971177395601554) (lf 136349106503696) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 118211661586583) (lf 12214403126) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 1004400584578973734) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1409359877) (lf 2105595) (lf 1004418178912763974) (lf 1409359877)) (node (lf 86441664369572614215221262) (lf 10940022812) (lf 936857579513495600) (lf 86441664369572614215221262)) (node (lf 12617973920) (lf 8043708241229526974488) (lf 12617973920) (lf 12617973920)) (node (lf 794719) (lf 1117012562409111624) (lf 794719) (lf 794719))) (node (node (lf 42334217805837) (lf 3391773) (lf 765703198936973320) (lf 42334217805837)) (node (lf 8486285992611741450374) (lf 1335408) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436448781) (lf 774711502401011752) (lf 5436448781) (lf 5436448781)) (node (lf 6912794663) (lf 122606687084582) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403094675) (lf 3375433) (lf 828739301008605196) (lf 10403094675)) (node (lf 95119232770189) (lf 684626313029550096) (lf 95119232770189) (lf 95119232770189)) (node (lf 12470512451469814947858) (lf 136350985551916) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 62129454063665) (lf 1099000914021089292) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269787) (lf 3457393) (lf 8560226080294565445652) (lf 1269787)) (node (lf 828762948696850582) (lf 981863889644388368) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 136354475983000) (lf 14362001480) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712130805) (lf 1004413778987139114) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 2617319431) (lf 8658034785) (lf 1099000918181838922) (lf 2617319431)) (node (lf 2214797329) (lf 837761900606865448) (lf 9002839868166017318962) (lf 2214797329)) (node (lf 47834058006599) (lf 774704902915325980) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101305041) (lf 1008923970718318668) (lf 15101305041) (lf 15101305041))) (node (node (lf 774704907278172292) (lf 3162407) (lf 114354578391048) (lf 774704907278172292)) (node (lf 57727649128485) (lf 5100863523) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967695) (lf 123156577386536) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528037642341) (lf 6375735304) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10182981046451145187346) (lf 3539279) (lf 7674755338759085572108) (lf 10182981046451145187346)) (node (lf 96218744414351) (lf 6420223621556246741008) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 7896134299634698403884) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 936830092729516052) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698373275) (lf 3375485) (lf 846766893926055972) (lf 14698373275)) (node (lf 101717107875993) (lf 1116971880479064080) (lf 101717107875993) (lf 101717107875993)) (node (lf 121510733373595) (lf 123159127523406) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 114354578513968) (lf 2056315) (lf 2056315)))) (node (node (node (lf 22541666230281) (lf 3326211) (lf 1044957723861254236) (lf 22541666230281)) (node (lf 417827) (lf 1008913530458210348) (lf 8560226102284798001212) (lf 417827)) (node (lf 4899528713) (lf 837755297698627612) (lf 4899528713) (lf 4899528713)) (node (lf 1925349) (lf 9150539936938691559502) (lf 1925349) (lf 1925349))) (node (node (lf 13892706439) (lf 3326257) (lf 1044943972181000200) (lf 13892706439)) (node (lf 1044936279962468516) (lf 123156241842252) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62127843434569) (lf 1008898681950797864) (lf 62127843434569) (lf 62127843434569)) (node (lf 8255266891) (lf 127550328922120) (lf 8255266891) (lf 8255266891))) (node (node (lf 954848893111279748) (lf 3490135) (lf 765693303735009300) (lf 954848893111279748)) (node (lf 62125695672361) (lf 7822194185559232315408) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443416725) (lf 11677564974) (lf 16443416725) (lf 16443416725)) (node (lf 139104664576213) (lf 1004406082002976804) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85837127663781805736280084) (lf 10939924496) (lf 9002947946860493013028) (lf 85837127663781805736280084)) (node (lf 138001394393267) (lf 94568200896536) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605909) (lf 138555109113976) (lf 68725718605909) (lf 68725718605909)) (node (lf 9298289549712696230074) (lf 990889780932476978) (lf 9298289549712696230074) (lf 9298289549712696230074))))) (node (node (node (node (lf 1138823) (lf 139104664395965) (lf 1004413780195098684) (lf 1138823)) (node (lf 8117414155484147122316) (lf 89620398833688) (lf 8560136020396645777450) (lf 8117414155484147122316)) (node (lf 16980091067) (lf 83567984574488) (lf 16980091067) (lf 16980091067)) (node (lf 121510733455517) (lf 963886874261880904) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 11476787339) (lf 3178773) (lf 891794094777597960) (lf 11476787339)) (node (lf 88858040197222780681601030) (lf 13087752250) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 8265123215508996046876) (lf 129207314800843) (lf 129207314800843)) (node (lf 827429) (lf 981902374027870294) (lf 827429) (lf 827429))) (node (node (lf 114359947894926) (lf 3178821) (lf 7305649320498383061004) (lf 114359947894926)) (node (lf 33538393350187) (lf 1008926176385433690) (lf 33538393350187) (lf 33538393350187)) (node (lf 123159329751184) (lf 8264925065921484406828) (lf 123159329751184) (lf 123159329751184)) (node (lf 7584211051) (lf 909804096918732812) (lf 7584211051) (lf 7584211051))) (node (node (lf 18143619751945) (lf 3162467) (lf 9002839851673342902292) (lf 18143619751945)) (node (lf 31339772796967) (lf 79169938063376) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430150809) (lf 119858981978166) (lf 14430150809) (lf 14430150809)) (node (lf 16577781975) (lf 1004413778718703654) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483134469) (lf 2056439) (lf 1044957722384859206) (lf 2483134469)) (node (lf 1826977) (lf 107212853280796) (lf 990902974870536240) (lf 1826977)) (node (lf 17181376672) (lf 963853890657894424) (lf 17181376672) (lf 17181376672)) (node (lf 1843423) (lf 963883575726948428) (lf 1843423) (lf 1843423))) (node (node (lf 81000834017453136196747268) (lf 3522845) (lf 936839987327189000) (lf 81000834017453136196747268)) (node (lf 26940786663461) (lf 16644595832) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535523139655) (lf 6715398561528040243240) (lf 44535523139655) (lf 44535523139655)) (node (lf 15638257831) (lf 122609640030271) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161207443) (lf 3244363) (lf 936825693676109836) (lf 14161207443)) (node (lf 11611234445) (lf 9150269686876188377104) (lf 11611234445) (lf 11611234445)) (node (lf 118211795902611) (lf 954857684640268332) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991730552880) (lf 1004393986301149204) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 6107144219) (lf 3178869) (lf 9003001981259928535060) (lf 6107144219)) (node (lf 1107986125593821334) (lf 8265069165716397735952) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 67626206978131) (lf 16643981384) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130745) (lf 990885382885965866) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 4765048839) (lf 2105597) (lf 1004423677142073424) (lf 4765048839)) (node (lf 10805813393) (lf 963877533915988008) (lf 9002920932959310135346) (lf 10805813393)) (node (lf 12027736546106405347334) (lf 95667980976156) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15101206689) (lf 1008926169741606988) (lf 15101206689) (lf 15101206689))) (node (node (lf 3154255887) (lf 3309863) (lf 891810587452260360) (lf 3154255887)) (node (lf 31339370061833) (lf 116561319460936) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405532684431) (lf 7896026211044618059816) (lf 131405532684431) (lf 131405532684431)) (node (lf 66527500509225) (lf 122607894986760) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 86321931657363) (lf 3293521) (lf 8117504218126684389388) (lf 86321931657363)) (node (lf 96218677297294) (lf 756683907336044560) (lf 96218677297294) (lf 96218677297294)) (node (lf 7852499029) (lf 8265096202707324796972) (lf 7852499029) (lf 7852499029)) (node (lf 16309182643) (lf 990873288258060308) (lf 16309182643) (lf 16309182643))) (node (node (lf 51129237069845) (lf 3506557) (lf 1044925280483147812) (lf 51129237069845)) (node (lf 16711622809) (lf 8043483061248158040088) (lf 16711622809) (lf 16711622809)) (node (lf 138003407790235) (lf 136353669906516) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615675) (lf 122609640030256) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 79790579942186610048679940) (lf 3211529) (lf 1099005867393450088) (lf 79790579942186610048679940)) (node (lf 1466531) (lf 11678277678) (lf 8560226107782356140102) (lf 1466531)) (node (lf 7047028745) (lf 981870486714122268) (lf 7047028745) (lf 7047028745)) (node (lf 1925351) (lf 9150548944137946316878) (lf 1925351) (lf 1925351))) (node (node (lf 26939175854089) (lf 3326259) (lf 1044949469739221000) (lf 26939175854089)) (node (lf 32438747504683) (lf 954876383787122766) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843434513) (lf 7822347321140702724136) (lf 62127843434513) (lf 62127843434513)) (node (lf 1925323) (lf 666609717040283660) (lf 1925323) (lf 1925323))) (node (node (lf 3691175955) (lf 3440987) (lf 828743699055116308) (lf 3691175955)) (node (lf 11216124826914795094032) (lf 9150359758868735950864) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 65426781003847) (lf 136351119769646) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040563618513108) (lf 1004413778584485924) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 121506572230805) (lf 107212048007184) (lf 828753594659766310) (lf 121506572230805)) (node (lf 102816351084699) (lf 95667712540696) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605853) (lf 9298167919530025418806) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227619420) (lf 1098976173398679602) (lf 14020102025499227619420) (lf 14020102025499227619420)))))) (node (node (node (node (node (lf 90117) (lf 139105067245789) (lf 1004413779926663224) (lf 90117)) (node (lf 103914654638221) (lf 981891930814890000) (lf 8560118003799113007142) (lf 103914654638221)) (node (lf 1126003273486450858) (lf 9150368770466037219352) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332555702301) (lf 1008908577555447866) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 79791760605869320014209028) (lf 3178765) (lf 76969035268104) (lf 79791760605869320014209028)) (node (lf 10773348921001831055364) (lf 107214061273134) (lf 9003056051943247773766) (lf 10773348921001831055364)) (node (lf 58829174317131) (lf 963856087936237596) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925315) (lf 1008919573745631310) (lf 1925315) (lf 1925315))) (node (node (lf 44533509398541) (lf 3506487) (lf 1098999263142838280) (lf 44533509398541)) (node (lf 129204361732267) (lf 113260637323342) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750395921) (lf 9150539916047970631720) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846250155) (lf 1004393985764278284) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282175639) (lf 3244381) (lf 1044916484390125588) (lf 12282175639)) (node (lf 11289920813158002606098) (lf 102264245534736) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12618104422856248573974) (lf 954858784151896110) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135043461982748884) (lf 990882084351082532) (lf 1135043461982748884) (lf 1135043461982748884)))) (node (node (node (lf 1335435) (lf 1007735) (lf 1004423675799896124) (lf 1335435)) (node (lf 778273) (lf 981891931351760920) (lf 1098976173398310960) (lf 778273)) (node (lf 16980091037) (lf 927825091357147160) (lf 16980091037) (lf 16980091037)) (node (lf 1135030266232520916) (lf 1135023662652096584) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 1155085) (lf 3375385) (lf 90163174998024) (lf 1155085)) (node (lf 127005338443943) (lf 13826023502) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173196812426) (lf 6862963506918730334248) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1876133) (lf 1008926170815397978) (lf 1876133) (lf 1876133))) (node (node (lf 3422724115) (lf 3342661) (lf 7674593209172499939340) (lf 3422724115)) (node (lf 33538393350181) (lf 1135030262339436640) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 11543314476) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 945832893937762316) (lf 7449731119) (lf 7449731119))) (node (node (lf 10330428900450345598984) (lf 3178857) (lf 8560136008302017871892) (lf 10330428900450345598984)) (node (lf 101717107957927) (lf 1008885487811231760) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101239449) (lf 12482871354) (lf 15101239449) (lf 15101239449)) (node (lf 66528440393833) (lf 1044957720237375526) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 10000375941) (lf 1958111) (lf 945866978798223434) (lf 10000375941)) (node (lf 1826967) (lf 981891931620196380) (lf 1098992666072973360) (lf 1826967)) (node (lf 5167980549) (lf 92369446043676) (lf 5167980549) (lf 5167980549)) (node (lf 53332555735073) (lf 1135020364117164108) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 86321394720901) (lf 3522847) (lf 936842186350477320) (lf 86321394720901)) (node (lf 26940786663433) (lf 927848737836482614) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929432590) (lf 100066832859176) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15503777959) (lf 81370235961352) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 3457357) (lf 9002812825677532119052) (lf 1220629)) (node (lf 846771849111306380) (lf 702640711807500304) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8929206034056162730178) (lf 954857684640301100) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255332435) (lf 1004400583371014164) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537361547) (lf 3375481) (lf 8560036937906308562980) (lf 10537361547)) (node (lf 66524279021593) (lf 9150548910053085855760) (lf 66524279021593) (lf 66524279021593)) (node (lf 67626072629275) (lf 14630469708) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905641238713) (lf 101161445556272) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 990907373118521426) (lf 13356032135)) (node (lf 15100813465) (lf 13087637548) (lf 7674692312553558081592) (lf 15100813465)) (node (lf 1035945575865442498) (lf 10469605404) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 876647) (lf 1135030259721961548) (lf 876647) (lf 876647))) (node (node (lf 9731956875) (lf 3326251) (lf 936849882931986440) (lf 9731956875)) (node (lf 101716168335525) (lf 13087146056) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092016033906830) (lf 954855485617012776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117020816129425576) (lf 122609103093768) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 117108257235077) (lf 3277139) (lf 6789140490831622602772) (lf 117108257235077)) (node (lf 26941189365801) (lf 9150341744470226436112) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443416787) (lf 9298140892434703007788) (lf 16443416787) (lf 16443416787)) (node (lf 13724936103172250681444) (lf 1099000914557960212) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 51129505521677) (lf 3441023) (lf 7305757420083579682852) (lf 51129505521677)) (node (lf 67624059232299) (lf 92369177608216) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956382669815962) (lf 123159932829786) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 134148203995184) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 155659) (lf 17249050869) (lf 990893079467360312) (lf 155659)) (node (lf 121506572181645) (lf 878287699444989976) (lf 8560226090190170095654) (lf 121506572181645)) (node (lf 1548349) (lf 10201169944) (lf 1548349) (lf 1548349)) (node (lf 68725718491165) (lf 119852807848008) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 2885804043) (lf 3293453) (lf 891789696731021320) (lf 2885804043)) (node (lf 774711505958748292) (lf 981891932828155950) (lf 8117513259410799607882) (lf 774711505958748292)) (node (lf 50033081278475) (lf 1116978477548535836) (lf 50033081278475) (lf 50033081278475)) (node (lf 8929278100447367282850) (lf 963886876006727764) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 82209907429036952849072136) (lf 3277113) (lf 6789068428839538032652) (lf 82209907429036952849072136)) (node (lf 6862972516324592599178) (lf 1008922875703066708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843385361) (lf 1116985074618597416) (lf 62127843385361) (lf 62127843385361)) (node (lf 16913350884) (lf 801717705861644300) (lf 16913350884) (lf 16913350884))) (node (node (lf 12282159239) (lf 3375457) (lf 6936804515414115024916) (lf 12282159239)) (node (lf 133603213598867) (lf 116557896908816) (lf 133603213598867) (lf 133603213598867)) (node (lf 16577650887) (lf 1116988373153153070) (lf 16577650887) (lf 16577650887)) (node (lf 7986667575) (lf 1098968476817285156) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7158066364012550996100) (lf 974943) (lf 1004413780866187334) (lf 7158066364012550996100)) (node (lf 188431) (lf 756694358065217564) (lf 1044936275599491120) (lf 188431)) (node (lf 516143) (lf 1008889885857775640) (lf 516143) (lf 516143)) (node (lf 1135028616763703452) (lf 1135024762163740744) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 24740957921293) (lf 3490073) (lf 936838887815544840) (lf 24740957921293)) (node (lf 127005875364007) (lf 14631329882) (lf 127005875364007) (lf 127005875364007)) (node (lf 5167996941) (lf 7822194198753371848744) (lf 5167996941) (lf 5167996941)) (node (lf 7986815079) (lf 14965792776) (lf 7986815079) (lf 7986815079))) (node (node (lf 5570256915) (lf 3260743) (lf 7305676342096147333132) (lf 5570256915)) (node (lf 11068316686594672508940) (lf 6420151563962208682000) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 50033618214931) (lf 117659287601196) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040911023) (lf 1044912086343999500) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393365) (lf 3375473) (lf 7674755343157132083220) (lf 12416393365)) (node (lf 135802102669479) (lf 927820693310636048) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159665344664) (lf 622664) (lf 123159665344664) (lf 123159665344664)) (node (lf 13872528070710259515448) (lf 1004406082405629994) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1105927) (lf 8658067569) (lf 1044946171204460618) (lf 1105927)) (node (lf 2214830105) (lf 774711505823563816) (lf 1044956066809086000) (lf 2214830105)) (node (lf 1459221260487163908) (lf 8264898035527627112476) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 12987084341976450695200) (lf 116555749425228) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 702640716170477700) (lf 3260709) (lf 103358119936008) (lf 702640716170477700)) (node (lf 57727112241161) (lf 107214866579514) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858300559) (lf 113260972589096) (lf 114912858300559) (lf 114912858300559)) (node (lf 66527500755017) (lf 91265840758792) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46731190542357) (lf 3440975) (lf 8560136003903971360780) (lf 46731190542357)) (node (lf 91277957943850287122169870) (lf 9150287701274697891856) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206034056095482002) (lf 1116987273641558060) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 1004411578487455764) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698111123) (lf 3539321) (lf 8560054952304818077732) (lf 14698111123)) (node (lf 12416639145) (lf 9298140877041540218896) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139091) (lf 16912449612) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018041) (lf 122608834625584) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 40133852209159) (lf 3285391) (lf 1098993765584724050) (lf 40133852209159)) (node (lf 303139) (lf 963877534184423468) (lf 9003002001051137835064) (lf 303139)) (node (lf 8486466157489704943750) (lf 10469900316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 876579) (lf 7896161339924160348238) (lf 876579) (lf 876579))) (node (node (lf 11745222795) (lf 3178801) (lf 1044938474622779400) (lf 11745222795)) (node (lf 101166412513444) (lf 117660831105100) (lf 101166412513444) (lf 101166412513444)) (node (lf 62127843434573) (lf 1116985074618269736) (lf 62127843434573) (lf 62127843434573)) (node (lf 136355080077480) (lf 122609640030216) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 954848893111279762) (lf 3408215) (lf 6789149498030877360148) (lf 954848893111279762)) (node (lf 62125695688745) (lf 774698305577123856) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470319253) (lf 100067235512366) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936103172250566740) (lf 1004400584444756004) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 51131384569869) (lf 878285499884830736) (lf 8560181053094384680996) (lf 51131384569869)) (node (lf 94905178124557991190806554) (lf 7895963151853741735960) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057755) (lf 138553498501216) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 936846585403932722) (lf 16846250203) (lf 16846250203))))) (node (node (node (node (lf 1204357) (lf 17249050813) (lf 1099000916973879352) (lf 1204357)) (node (lf 8117288054694580748428) (lf 13087473688) (lf 9002812842170206535722) (lf 8117288054694580748428)) (node (lf 68723570745373) (lf 10201464856) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218715) (lf 963883575726948424) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 10403029131) (lf 3457297) (lf 81367081844744) (lf 10403029131)) (node (lf 1026915284114751620) (lf 1116999921649516590) (lf 9003056057440805912656) (lf 1026915284114751620)) (node (lf 12175328513094859710474) (lf 8265096193911231774748) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7047258149) (lf 9298167936022699835476) (lf 7047258149) (lf 7047258149))) (node (node (lf 87970662170764) (lf 3522875) (lf 6272631652368769122316) (lf 87970662170764)) (node (lf 8633913991695749628042) (lf 1008923977362178134) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 101553901350691461298454544) (lf 783720897994670124) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 138554170441900) (lf 846753702135431180) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 1253401) (lf 3490145) (lf 7748461254658811691028) (lf 1253401)) (node (lf 1089973376418857106) (lf 138548129792016) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798001593970114710) (lf 12214435894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 1004403883113906214) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483101701) (lf 2105591) (lf 990900776048754758) (lf 2483101701)) (node (lf 1319067) (lf 13087506460) (lf 990900775847247920) (lf 1319067)) (node (lf 17181409464) (lf 9298086838244058185752) (lf 17181409464) (lf 17181409464)) (node (lf 778331) (lf 123152819290184) (lf 778331) (lf 778331))) (node (node (lf 80999653353768227677749252) (lf 3440925) (lf 91262686642184) (lf 80999653353768227677749252)) (node (lf 8486322021408760414342) (lf 1597552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241755149) (lf 9150359772062875484200) (lf 6241755149) (lf 6241755149)) (node (lf 16040927463) (lf 14965792816) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 3457353) (lf 846753699786522636) (lf 12013707411)) (node (lf 11611234469) (lf 7600743184681767469072) (lf 11611234469) (lf 11611234469)) (node (lf 12470512453668838203410) (lf 138550008840236) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 13577380161132323209296) (lf 738671709124853780) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1946378259) (lf 3482023) (lf 9002947938064399990804) (lf 1946378259)) (node (lf 1107986675685277862) (lf 1008885487811264528) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 136354475966616) (lf 14630469704) (lf 136354475966616) (lf 136354475966616)) (node (lf 136905775554745) (lf 936842187357421610) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 4764803079) (lf 8657969249) (lf 945870277333106768) (lf 4764803079)) (node (lf 6509830169) (lf 92369916100648) (lf 9002857882564526833714) (lf 6509830169)) (node (lf 47834057990151) (lf 8043555121041219354652) (lf 47834057990151) (lf 47834057990151)) (node (lf 17248821469) (lf 117655261069388) (lf 17248821469) (lf 17248821469))) (node (node (lf 774704907479523460) (lf 3211559) (lf 120952453464072) (lf 774704907479523460)) (node (lf 31338833158153) (lf 13086851144) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717255) (lf 11275206696) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528037642313) (lf 14965669896) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10182981044251920580612) (lf 3178833) (lf 8117477196528920117260) (lf 10182981044251920580612)) (node (lf 131403384971431) (lf 92368640737296) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433491) (lf 8043708252224643252268) (lf 7852433491) (lf 7852433491)) (node (lf 16577880243) (lf 1004417076045676564) (lf 16577880243) (lf 16577880243))) (node (node (lf 8043618171440365453450) (lf 3391869) (lf 891802890870849572) (lf 8043618171440365453450)) (node (lf 136901614297257) (lf 6346382606463792283672) (lf 136901614297257) (lf 136901614297257)) (node (lf 138003407855819) (lf 13825343566) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615731) (lf 114355585286192) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 1098999263142862940) (lf 40133852274697)) (node (lf 1351843) (lf 94568939651116) (lf 9002947960054632546364) (lf 1351843)) (node (lf 57729259986953) (lf 85767007830044) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 8043744299713359953998) (lf 1990885) (lf 1990885))) (node (node (lf 13892968591) (lf 3162419) (lf 1098987168514752520) (lf 13892968591)) (node (lf 127555698237606) (lf 123158389325900) (lf 127555698237606) (lf 127555698237606)) (node (lf 44535523123217) (lf 92366493548584) (lf 44535523123217) (lf 44535523123217)) (node (lf 7181262891) (lf 127558314950664) (lf 7181262891) (lf 7181262891))) (node (node (lf 1237015) (lf 3539287) (lf 6789167512429386874900) (lf 1237015)) (node (lf 62125695672337) (lf 7895981161854204739600) (lf 62125695672337) (lf 62125695672337)) (node (lf 134705007206549) (lf 116559910174766) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028069) (lf 891802892548751396) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85837127663781805736280076) (lf 13087408144) (lf 8117513238520078680100) (lf 85837127663781805736280076)) (node (lf 103916399583387) (lf 774702703623634968) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294557) (lf 954863182198407222) (lf 51133398294557) (lf 51133398294557)) (node (lf 2072701) (lf 1004423675128807474) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204359) (lf 16980353213) (lf 936852082962071612) (lf 1204359)) (node (lf 8117414157133615890572) (lf 107212584878104) (lf 8560181056392919564330) (lf 8117414157133615890572)) (node (lf 139100906021037) (lf 954846689523990552) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053766813) (lf 981901273039798344) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 13624270987) (lf 3195157) (lf 1044916484389896200) (lf 13624270987)) (node (lf 88859811084653856798556166) (lf 589859) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416439435) (lf 9298140883638609985564) (lf 120410416439435) (lf 120410416439435)) (node (lf 1908965) (lf 1008923971792142422) (lf 1908965) (lf 1908965))) (node (node (lf 114359947894924) (lf 3195205) (lf 7674584201973245181964) (lf 114359947894924)) (node (lf 26941055131661) (lf 119859854573658) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027440272) (lf 783720900679024684) (lf 14027440272) (lf 14027440272)) (node (lf 7584211047) (lf 1004413776973873164) (lf 7584211047) (lf 7584211047))) (node (node (lf 31337759285257) (lf 3195235) (lf 7305757411287486660628) (lf 31337759285257)) (node (lf 93696104730989123407855654) (lf 927820693310603280) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711950551) (lf 12214730806) (lf 16711950551) (lf 16711950551)) (node (lf 16577781943) (lf 1004418176765280294) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 106501) (lf 2056431) (lf 1098987168514957382) (lf 106501)) (node (lf 1269911) (lf 107212853313564) (lf 1044946171204288560) (lf 1269911)) (node (lf 1630403) (lf 8265123213309972791320) (lf 1630403) (lf 1630403)) (node (lf 1827035) (lf 981897974504865868) (lf 1827035) (lf 1827035))) (node (node (lf 81000834017453136398098436) (lf 3359007) (lf 1044926379994693640) (lf 81000834017453136398098436)) (node (lf 31338833174565) (lf 16912769148) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028197556295) (lf 783718698971414568) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911047) (lf 122610311200831) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013756563) (lf 3260747) (lf 990868890009862156) (lf 12013756563)) (node (lf 103915460010125) (lf 6198808649475800924176) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410819158163) (lf 1008900880974020652) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161131920359472) (lf 1004396185324437524) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 3959644179) (lf 3277173) (lf 9003056024455457079316) (lf 3959644179)) (node (lf 1515577) (lf 7896161305839299887120) (lf 1515577) (lf 1515577)) (node (lf 51133398278171) (lf 16912449608) (lf 51133398278171) (lf 51133398278171)) (node (lf 141303956283625) (lf 1004423674591936554) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 11208351879) (lf 17249018081) (lf 1044949469739343952) (lf 11208351879)) (node (lf 1319069) (lf 1008898686447255592) (lf 9002947954557074407474) (lf 1319069)) (node (lf 12027736550504451858438) (lf 783712101901647900) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9445746397716005126304) (lf 119854284357708) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 5301739535) (lf 3326247) (lf 936846584397053960) (lf 5301739535)) (node (lf 57728186064937) (lf 117660831105096) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092566125297862) (lf 8264961092519480180776) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 108807456308923179341512744) (lf 122608163454984) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 117108257235091) (lf 3342673) (lf 8560226075896518934540) (lf 117108257235091)) (node (lf 130853629149350) (lf 7600815242275805528080) (lf 130853629149350) (lf 130853629149350)) (node (lf 6241820693) (lf 9150539918246993887276) (lf 6241820693) (lf 6241820693)) (node (lf 9224480056519836713138) (lf 1004423673115541524) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 33537051025421) (lf 3539325) (lf 1098968476816900132) (lf 33537051025421)) (node (lf 136901614182553) (lf 8264843990133075312664) (lf 136901614182553) (lf 136901614182553)) (node (lf 9224371956933029675210) (lf 119861129461846) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266907) (lf 120952655151152) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 79791760533807327459983364) (lf 3227913) (lf 666609712007053320) (lf 79791760533807327459983364)) (node (lf 1351717) (lf 13087653934) (lf 8117513257211776352326) (lf 1351717)) (node (lf 57729796874249) (lf 1008892084880998428) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990887) (lf 9298122896727891165262) (lf 1990887) (lf 1990887))) (node (node (lf 18143082815497) (lf 3359031) (lf 1098992666072973320) (lf 18143082815497)) (node (lf 90068884478223274941366282) (lf 963883583041880142) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 8265069178910537269288) (lf 53331750395977) (lf 53331750395977)) (node (lf 1925291) (lf 1004384090159480844) (lf 1925291) (lf 1925291))) (node (node (lf 5838659603) (lf 3473755) (lf 846758097833033748) (lf 5838659603)) (node (lf 11216124826914660876304) (lf 95667175669776) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 47834326425623) (lf 138550143057966) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982863588) (lf 936838888822538276) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 103914386186381) (lf 927831143100301328) (lf 891803990382477350) (lf 103914386186381)) (node (lf 138001260109995) (lf 6715398552731947221016) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555767885) (lf 954865381221662778) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852675792889672658288700) (lf 1099000916571226162) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))))) (node (node (node (node (node (lf 155653) (lf 139105067245757) (lf 936849883938816056) (lf 155653)) (node (lf 121506840682637) (lf 1008895936393117712) (lf 7674692302657953431590) (lf 121506840682637)) (node (lf 1126003273486450842) (lf 100065759117336) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725987057693) (lf 113254932774984) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 1138699) (lf 3195149) (lf 801717702841434120) (lf 1138699)) (node (lf 10773348923200854310916) (lf 927848737299611694) (lf 8117504252211544850506) (lf 10773348923200854310916)) (node (lf 58829979623499) (lf 981870486714155036) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925283) (lf 9150593980134220103758) (lf 1925283) (lf 1925283))) (node (node (lf 44533509398537) (lf 3522871) (lf 1099005860212703240) (lf 44533509398537)) (node (lf 102815948431499) (lf 113262784806990) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843418129) (lf 8265105207707556298792) (lf 62127843418129) (lf 62127843418129)) (node (lf 15772246187) (lf 765688908842614796) (lf 15772246187) (lf 15772246187))) (node (node (lf 14429659287) (lf 3277149) (lf 1098959680723877908) (lf 14429659287)) (node (lf 11289920815357025861650) (lf 9664266256) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14430134471) (lf 981880382318772270) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 1004423674189283364) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597579) (lf 1007727) (lf 1044957721713770556) (lf 1597579)) (node (lf 221207) (lf 1008913529116033048) (lf 846777889042399280) (lf 221207)) (node (lf 1135011022429847708) (lf 954846689524023320) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1008927827197329564) (lf 981902372551442504) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 15944059559947) (lf 3408153) (lf 828752495148040200) (lf 15944059559947)) (node (lf 100616656707719) (lf 14228414548) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634058124478159274122) (lf 774711499716657192) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443547813) (lf 9150593986731289870426) (lf 16443547813) (lf 16443547813))) (node (node (lf 5570207763) (lf 3162439) (lf 765688905688498188) (lf 5570207763)) (node (lf 26941055082509) (lf 136352529055856) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033618231379) (lf 11543347244) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943823) (lf 1004418175020449804) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268893333) (lf 3211625) (lf 9002857866071852417044) (lf 10268893333)) (node (lf 101717107957911) (lf 79172353982480) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711852185) (lf 123157785346106) (lf 16711852185) (lf 16711852185)) (node (lf 70926621122665) (lf 1098969576328912934) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 11074117765) (lf 1153058960071049438) (lf 1004418179181199434) (lf 11074117765)) (node (lf 1826959) (lf 1008895937198424092) (lf 990907372917112880) (lf 1826959)) (node (lf 1459221260487196744) (lf 756690504137375772) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 70925010313249) (lf 963886874261880908) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 95117487743109) (lf 3178789) (lf 1044928579017981960) (lf 95117487743109)) (node (lf 57727649128487) (lf 963877534855512118) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644899552838074382) (lf 102265856147496) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9076870068535266164902) (lf 122605478772744) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944596496403) (lf 3490125) (lf 6936804511016068513804) (lf 15944596496403)) (node (lf 1433647) (lf 7822122127965194256400) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 981879282807177260) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255332403) (lf 1004403881905946644) (lf 8255332403) (lf 8255332403))) (node (node (lf 12550643867) (lf 3424633) (lf 6936741473815424745508) (lf 12550643867)) (node (lf 1405154423445192728) (lf 9298122862643030704144) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 104576584825608357357961242) (lf 15033172044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114361) (lf 122607894986800) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 891803995751956615) (lf 3195139) (lf 1004423677276291154) (lf 891803995751956615)) (node (lf 1319057) (lf 878304193461829676) (lf 8560136028093227171896) (lf 1319057)) (node (lf 963883583311200390) (lf 116558702215196) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 942183) (lf 136347495825484) (lf 942183) (lf 942183))) (node (node (lf 9731956871) (lf 3391789) (lf 1044936275599491080) (lf 9731956871)) (node (lf 128104447402149) (lf 113262784528460) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712209) (lf 963862685005971496) (lf 1712209) (lf 1712209)) (node (lf 128108541542568) (lf 114355585286152) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 117108525670533) (lf 3293523) (lf 6936714443421567451156) (lf 117108525670533)) (node (lf 26941189365777) (lf 6420241635954756255760) (lf 26941189365777) (lf 26941189365777)) (node (lf 14295916693) (lf 1008900882047959084) (lf 14295916693) (lf 14295916693)) (node (lf 13724936103172250681428) (lf 1004393987374891044) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 33537050976269) (lf 3473791) (lf 7453331372673524531236) (lf 33537050976269)) (node (lf 67623924949019) (lf 756688305114120216) (lf 67623924949019) (lf 67623924949019)) (node (lf 1810525) (lf 136354072559706) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 134155384815664) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 9518673074317735018500) (lf 141304224719069) (lf 1004423675531460664) (lf 9518673074317735018500)) (node (lf 121508719730837) (lf 774708756306296856) (lf 846770192460939306) (lf 121508719730837)) (node (lf 33539064438813) (lf 116558433779736) (lf 33539064438813) (lf 33539064438813)) (node (lf 105181121531399715726983244) (lf 123151745384520) (lf 105181121531399715726983244) (lf 105181121531399715726983244))) (node (node (lf 5033385995) (lf 3326221) (lf 936825693675814920) (lf 5033385995)) (node (lf 1026915284316102818) (lf 1008901984982138926) (lf 8560280153176907939914) (lf 1026915284316102818)) (node (lf 58829979607051) (lf 1134992876326453276) (lf 58829979607051) (lf 58829979607051)) (node (lf 1876069) (lf 8265123246295321624660) (lf 1876069) (lf 1876069))) (node (node (lf 82209907429036952849055752) (lf 3359035) (lf 6936642381429482881036) (lf 82209907429036952849055752)) (node (lf 8633913991695816810658) (lf 1008922877850550356) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62128917192721) (lf 1134999473396514856) (lf 62128917192721) (lf 62128917192721)) (node (lf 138554170441900) (lf 1004400582834143244) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 14429642887) (lf 3408225) (lf 7305739396888977145876) (lf 14429642887)) (node (lf 837769598262853778) (lf 123154966773776) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14430036119) (lf 981880382318805038) (lf 14430036119) (lf 14430036119)) (node (lf 16712130803) (lf 1099000915631702052) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1089541) (lf 909407) (lf 936857580520210502) (lf 1089541)) (node (lf 778263) (lf 878296495806578716) (lf 936852081955274800) (lf 778263)) (node (lf 12685090977) (lf 1134990677303197720) (lf 12685090977) (lf 12685090977)) (node (lf 1135030266232471708) (lf 1008926169741606984) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 42333143965709) (lf 3522841) (lf 990882084149297160) (lf 42333143965709)) (node (lf 6715398561535624495238) (lf 15033983072) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132458688525) (lf 7895981175048344272936) (lf 51132458688525) (lf 51132458688525)) (node (lf 7047274567) (lf 122605479125012) (lf 7047274567) (lf 7047274567))) (node (node (lf 5570453523) (lf 3293511) (lf 7674611223571009454092) (lf 5570453523)) (node (lf 11068316686594672459788) (lf 83572547584016) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12470512453668972429395) (lf 123156845821996) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16040714415) (lf 1044957718492545036) (lf 16040714415) (lf 16040714415))) (node (node (lf 12416458905) (lf 3408241) (lf 8117477200926966628372) (lf 12416458905)) (node (lf 100617327796375) (lf 954842291477512208) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867253227672) (lf 13825065032) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 13872528070710259417144) (lf 891806191083634730) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 1006706695) (lf 8658067553) (lf 1044957722653294666) (lf 1006706695)) (node (lf 2214830097) (lf 11275624488) (lf 1098999263142838320) (lf 2214830097)) (node (lf 1459221260487196676) (lf 94568469331996) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 106390194929471084095471648) (lf 1135023662652096588) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 774698310208405636) (lf 3309861) (lf 108856349163528) (lf 774698310208405636)) (node (lf 31339370061861) (lf 927848738104918074) (lf 31339370061861) (lf 31339370061861)) (node (lf 131405666967751) (lf 116559507521576) (lf 131405666967751) (lf 131405666967751)) (node (lf 66527500754985) (lf 122606686879752) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10182728842672787832836) (lf 3457359) (lf 7674737324360576057356) (lf 10182728842672787832836)) (node (lf 91277957943850287122137102) (lf 9297861653864642740240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 1135001672419475500) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 909808494965243924) (lf 16443662547) (lf 16443662547))) (node (node (lf 12550627467) (lf 3187075) (lf 801730896981262372) (lf 12550627467)) (node (lf 12416639129) (lf 1008885488885170192) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439131) (lf 116562057658446) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712016057) (lf 111057050353712) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 40134925950983) (lf 3293443) (lf 1099000918718709842) (lf 40134925950983)) (node (lf 319523) (lf 981891932693938220) (lf 7674737350748855124028) (lf 319523)) (node (lf 5436416071) (lf 136349911810076) (lf 5436416071) (lf 5436416071)) (node (lf 13060808272824844976162) (lf 8043735292514105196622) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 13892706443) (lf 3211569) (lf 909835981346619400) (lf 13892706443)) (node (lf 1044936279962468516) (lf 119857706909772) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535523155985) (lf 927833887450169384) (lf 44535523155985) (lf 44535523155985)) (node (lf 1925227) (lf 120952655151112) (lf 1925227) (lf 1925227))) (node (node (lf 954846693886673028) (lf 3424599) (lf 6936723450620822208532) (lf 954846693886673028)) (node (lf 62125695688721) (lf 774698305845559312) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443482325) (lf 102266258800686) (lf 16443482325) (lf 16443482325)) (node (lf 139104933028083) (lf 828752497765449764) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85835946946058649289785356) (lf 878287698908119056) (lf 8117504231320823922724) (lf 85835946946058649289785356)) (node (lf 103916399648939) (lf 9150341748868272947224) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555816989) (lf 16643981424) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 1004417078058942514) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1335429) (lf 16980549853) (lf 1004411581171810364) (lf 1335429)) (node (lf 8117414157133615939732) (lf 878304192119652376) (lf 6936804527508742930474) (lf 8117414157133615939732)) (node (lf 12685107373) (lf 136349643374616) (lf 12685107373) (lf 12685107373)) (node (lf 123709890977949) (lf 1008919572671742024) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 11476770955) (lf 3490065) (lf 828743699054886920) (lf 11476770955)) (node (lf 1368103) (lf 13087719478) (lf 9003002015344788996178) (lf 1368103)) (node (lf 12175328519691929477130) (lf 8043744272225569259548) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 958565) (lf 1117009263874408532) (lf 958565) (lf 958565))) (node (node (lf 936836693155233932) (lf 3350935) (lf 738667307924226060) (lf 936836693155233932)) (node (lf 1417261) (lf 117660831318102) (lf 1417261) (lf 1417261)) (node (lf 123709085573265) (lf 783720898263105580) (lf 123709085573265) (lf 123709085573265)) (node (lf 16913301676) (lf 891789698409218060) (lf 16913301676) (lf 16913301676))) (node (node (lf 13745439023113) (lf 3514795) (lf 8117396136133673811988) (lf 13745439023113)) (node (lf 8929061901273685835922) (lf 819734301850910736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101255893) (lf 116560447045686) (lf 15101255893) (lf 15101255893)) (node (lf 16577880279) (lf 1004406082137194534) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 73733) (lf 2105583) (lf 1004423676470984774) (lf 73733)) (node (lf 1319063) (lf 878301993364799516) (lf 1044943972181000240) (lf 1319063)) (node (lf 140750106329248) (lf 8043735262827291246616) (lf 140750106329248) (lf 140750106329248)) (node (lf 778327) (lf 1135030259721961544) (lf 778327) (lf 778327))) (node (node (lf 81000833945388945089052676) (lf 3473693) (lf 828753594659684360) (lf 81000833945388945089052676)) (node (lf 8486322024707295297670) (lf 16643981347) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249052440094493458444) (lf 9297933724652820332584) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16577798375) (lf 122608834625599) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161191059) (lf 3162443) (lf 891789696731316236) (lf 14161191059)) (node (lf 103915460059277) (lf 8043465042451602014224) (lf 103915460059277) (lf 103915460059277)) (node (lf 12470512453668972421138) (lf 819749695013699628) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 13577312605488242360368) (lf 1004392886789505044) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1946378251) (lf 3506545) (lf 8117513229723985657876) (lf 1946378251)) (node (lf 1107986675685277846) (lf 79172354015248) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1794139) (lf 15033172040) (lf 1794139) (lf 1794139)) (node (lf 16712130793) (lf 945849386612178986) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 2617368583) (lf 17249050873) (lf 1004418179583852624) (lf 2617368583)) (node (lf 6509830161) (lf 927848736896958504) (lf 8117459203021131530290) (lf 6509830161)) (node (lf 12027736550504854519879) (lf 8264916049926136627228) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15101304993) (lf 1117010363385823308) (lf 15101304993) (lf 15101304993))) (node (node (lf 1171471) (lf 3227943) (lf 127550328537096) (lf 1171471)) (node (lf 57728185999397) (lf 113262784528456) (lf 57728185999397) (lf 57728185999397)) (node (lf 113813078204559) (lf 136350717116456) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528037642281) (lf 97862910623752) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10182981046450943836164) (lf 3211601) (lf 8560199054298754662412) (lf 10182981046450943836164)) (node (lf 131403384971407) (lf 6715371526736136437776) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933397) (lf 8265069181109560524844) (lf 5704933397) (lf 5704933397)) (node (lf 16846315731) (lf 945837291984273428) (lf 16846315731) (lf 16846315731))) (node (node (lf 1286173) (lf 3416479) (lf 936838887815643172) (lf 1286173)) (node (lf 12416524441) (lf 85772107743256) (lf 12416524441) (lf 12416524441)) (node (lf 120410684874907) (lf 136353267253326) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615723) (lf 122609505796144) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 1099000919389798492) (lf 40134926016521)) (node (lf 1368227) (lf 107213927350316) (lf 8117477228414757322822) (lf 1368227)) (node (lf 7047094345) (lf 954848888547246108) (lf 7047094345) (lf 7047094345)) (node (lf 1876163) (lf 8265105228598277226574) (lf 1876163) (lf 1876163))) (node (node (lf 1187857) (lf 3277107) (lf 936859778536783880) (lf 1187857)) (node (lf 127555698237604) (lf 10939662412) (lf 127555698237604) (lf 127555698237604)) (node (lf 62128917192783) (lf 1116985074618302504) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958123) (lf 134148203995144) (lf 1958123) (lf 1958123))) (node (node (lf 3691192343) (lf 3359067) (lf 6936741465019331723284) (lf 3691192343)) (node (lf 62125695639569) (lf 8264916043329066860560) (lf 62125695639569) (lf 62125695639569)) (node (lf 1098999269653364884) (lf 123156980039726) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028053) (lf 1004411579561197604) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86322065875085) (lf 878301992559493136) (lf 9003056033251550101540) (lf 86322065875085)) (node (lf 138001394393259) (lf 774702703892070424) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605901) (lf 1008906378532159542) (lf 68725718605901) (lf 68725718605901)) (node (lf 70926889558109) (lf 1044932977064927282) (lf 70926889558109) (lf 70926889558109))))) (node (node (node (node (lf 1335431) (lf 9445872513900345000124) (lf 945859282216828988) (lf 1335431)) (node (lf 270359) (lf 927848735823216664) (lf 8560226092389193351210) (lf 270359)) (node (lf 139100906021021) (lf 963853888912949272) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103322218709) (lf 1008922871206674504) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 11476885643) (lf 3277077) (lf 1098959680723648520) (lf 11476885643)) (node (lf 88859811120682653817520134) (lf 1597512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173398212802) (lf 6420241649148895789096) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443580645) (lf 9298167937122211463254) (lf 16443580645) (lf 16443580645))) (node (node (lf 1204243) (lf 3227973) (lf 8560027917512914272268) (lf 1204243)) (node (lf 33538124898341) (lf 123156241973344) (lf 33538124898341) (lf 33538124898341)) (node (lf 123159329751184) (lf 9150368781461153497132) (lf 123159329751184) (lf 123159329751184)) (node (lf 7584211023) (lf 936825693676232716) (lf 7584211023) (lf 7584211023))) (node (node (lf 31338296188937) (lf 3260771) (lf 7453331363877431509012) (lf 31338296188937)) (node (lf 93696104730989123407855638) (lf 954842291477479440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101255833) (lf 136351656640566) (lf 15101255833) (lf 15101255833)) (node (lf 16577650871) (lf 990883183862710310) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483200005) (lf 2056415) (lf 1099000917913403462) (lf 2483200005)) (node (lf 1269903) (lf 927848736091652124) (lf 945870276460675120) (lf 1269903)) (node (lf 1663171) (lf 9298140881439586730008) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 1008919572671742028) (lf 1827031) (lf 1827031))) (node (node (lf 86321394720907) (lf 3440927) (lf 801734195516096520) (lf 86321394720907)) (node (lf 22542605918217) (lf 16913031292) (lf 22542605918217) (lf 22542605918217)) (node (lf 43435743043599) (lf 8264925063722461151272) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911015) (lf 127558314950719) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161240211) (lf 3293515) (lf 1044912086343614476) (lf 14161240211)) (node (lf 12684992677) (lf 6346382602065745772560) (lf 12684992677) (lf 12684992677)) (node (lf 133605361377491) (lf 94565516771372) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 81370236190740) (lf 1990771) (lf 1990771))) (node (node (lf 6107127819) (lf 3309941) (lf 747687701318516772) (lf 6107127819)) (node (lf 31339772715033) (lf 8043735258429244735504) (lf 31339772715033) (lf 31339772715033)) (node (lf 67626206978123) (lf 13825065036) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249018101) (lf 1044928579018416170) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 13355835527) (lf 2105593) (lf 1044957723055947856) (lf 13355835527)) (node (lf 15100813469) (lf 1134999476013858856) (lf 9002956961756329164850) (lf 15100813469)) (node (lf 12027736550504854511622) (lf 783712102170083356) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 843877) (lf 1117012562409111628) (lf 843877) (lf 843877))) (node (node (lf 5301723147) (lf 3424553) (lf 990889780730806280) (lf 5301723147)) (node (lf 57727649128457) (lf 119859854393416) (lf 57727649128457) (lf 57727649128457)) (node (lf 8191291231262545068174) (lf 837761894768394280) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 108807751456828358694338600) (lf 108858027065352) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 117108525670547) (lf 3162451) (lf 9002947933666353479692) (lf 117108525670547)) (node (lf 130853629149326) (lf 7822176171160722800656) (lf 130853629149326) (lf 130853629149326)) (node (lf 64327672045589) (lf 8265105209906579554348) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 1044916484390510612) (lf 2007157) (lf 2007157))) (node (node (lf 51129237069837) (lf 3359103) (lf 9002812838871671652388) (lf 51129237069837)) (node (lf 1116994424628641944) (lf 9297861658262689251352) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8191345281055680184474) (lf 123159664394326) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 122610311200816) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 79791760605864921497911300) (lf 3260681) (lf 738667307118723080) (lf 79791760605864921497911300)) (node (lf 10773096719422698307588) (lf 878301994572759086) (lf 8560235114981610897478) (lf 10773096719422698307588)) (node (lf 12101532530700077023240) (lf 85769423749148) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1892547) (lf 8265123242996786741326) (lf 1892547) (lf 1892547))) (node (node (lf 26939175837705) (lf 3408183) (lf 990907372917112840) (lf 26939175837705)) (node (lf 90068884532266470469812234) (lf 981897981551394894) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843418185) (lf 927833889731887144) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943819) (lf 738667311078342668) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838921751) (lf 3490139) (lf 936830091722620948) (lf 5838921751)) (node (lf 1466419) (lf 6715398548333900709904) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 837765193034842158) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1135043461982863572) (lf 1004417077119418404) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 121508719730843) (lf 954852740864573456) (lf 936839987327270950) (lf 121508719730843)) (node (lf 138001260109979) (lf 783709902878392344) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057749) (lf 102262098165818) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025499227422780) (lf 891813887665029176) (lf 14020102025499227422780) (lf 14020102025499227422780)))))) (node (node (node (node (node (lf 90119) (lf 16980599005) (lf 945857083193573432) (lf 90119)) (node (lf 121508719763613) (lf 1008913528579162128) (lf 8560181054193896308774) (lf 121508719763613)) (node (lf 1126003273486385306) (lf 102264782405656) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 51132995575837) (lf 116553870311496) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 2885787659) (lf 3244301) (lf 828739301008310280) (lf 2885787659)) (node (lf 95119098552453) (lf 954870335063883822) (lf 8560226109981379395658) (lf 95119098552453)) (node (lf 50032947060747) (lf 1008892084881031196) (lf 50032947060747) (lf 50032947060747)) (node (lf 1990851) (lf 9298167932724164952142) (lf 1990851) (lf 1990851))) (node (node (lf 82209907356971112272592904) (lf 3178809) (lf 6272559594774731063308) (lf 82209907356971112272592904)) (node (lf 129205167038635) (lf 981901280086278228) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192777) (lf 8265123222106065813544) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980467885) (lf 76972189679628) (lf 16980467885) (lf 16980467885))) (node (node (lf 12282159251) (lf 3342685) (lf 7748434233061047418900) (lf 12282159251)) (node (lf 102816619585683) (lf 9664299024) (lf 102816619585683) (lf 102816619585683)) (node (lf 16577650899) (lf 1008901980485648430) (lf 16577650899) (lf 16577650899)) (node (lf 8121147479) (lf 1044925280483532836) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1335443) (lf 1007711) (lf 1098981670956818492) (lf 1335443)) (node (lf 221199) (lf 107212585173016) (lf 891813885987192880) (lf 221199)) (node (lf 516155) (lf 963853888912982040) (lf 516155) (lf 516155)) (node (lf 9298167940976811344028) (lf 1008923970718318664) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 42334217674763) (lf 3424537) (lf 846766893925957640) (lf 42334217674763)) (node (lf 127005875314855) (lf 14228676692) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436448843) (lf 774711499985092648) (lf 5436448843) (lf 5436448843)) (node (lf 1892455) (lf 1117012562409291866) (lf 1892455) (lf 1892455))) (node (node (lf 5570224147) (lf 3211591) (lf 6789167508031340363788) (lf 5570224147)) (node (lf 33538393350157) (lf 6198790635077291409424) (lf 33538393350157) (lf 33538393350157)) (node (lf 47834460741651) (lf 113261241024556) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040943791) (lf 990868890211549196) (lf 16040943791) (lf 16040943791))) (node (node (lf 12416393367) (lf 3309929) (lf 8560181044298291658772) (lf 12416393367)) (node (lf 135802102669491) (lf 1116971880478736400) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711950489) (lf 12483166266) (lf 16711950489) (lf 16711950489)) (node (lf 66528306077753) (lf 1099000915765919782) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11074183301) (lf 2105473) (lf 990902975072010314) (lf 11074183301)) (node (lf 999887088542466190) (lf 1008913529384468508) (lf 1044950569250865200) (lf 999887088542466190)) (node (lf 1459212463857270788) (lf 756690504405811228) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 12987084341976450695248) (lf 981901273039798348) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 95118293082253) (lf 3195173) (lf 97859890708488) (lf 95118293082253)) (node (lf 31338833174537) (lf 1008913531129298998) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858300615) (lf 11274879016) (lf 114912858300615) (lf 114912858300615)) (node (lf 1908841) (lf 90166329114632) (lf 1908841) (lf 1908841))) (node (node (lf 46730922074131) (lf 3359055) (lf 7674674273965792755724) (lf 46730922074131)) (node (lf 26941189349415) (lf 8043483056850111528976) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929188018558074372242) (lf 1008900880974053420) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7718199347) (lf 1004406080929234964) (lf 7718199347) (lf 7718199347))) (node (node (lf 14698127515) (lf 3449251) (lf 7305676355290286866468) (lf 14698127515)) (node (lf 11511308765289750265880) (lf 8265123208911926280208) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584825608357357895706) (lf 917580) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018089) (lf 103360468844592) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 13745036271623) (lf 3219847) (lf 1044950569250971730) (lf 13745036271623)) (node (lf 15100813457) (lf 94568939323436) (lf 8560226100085774745656) (lf 15100813457)) (node (lf 1035941177349128326) (lf 117658213859356) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 843811) (lf 138546787516492) (lf 843811) (lf 843811))) (node (node (lf 11745239183) (lf 3457325) (lf 891816085010481160) (lf 11745239183)) (node (lf 128105521160359) (lf 116553870311459) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523156041) (lf 1008898681950765096) (lf 44535523156041) (lf 44535523156041)) (node (lf 1117020816129425576) (lf 122609505796104) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 702645114753925252) (lf 3342675) (lf 8560027921910960783380) (lf 702645114753925252)) (node (lf 62125695688749) (lf 94567664025616) (lf 62125695688749) (lf 62125695688749)) (node (lf 134705007206611) (lf 9298167914032467279916) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724918087124272316500) (lf 90166329212964) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 51129237020685) (lf 3506559) (lf 7674692301558441803812) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 756688305382555672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817045) (lf 15033303136) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315739) (lf 1004411580500721714) (lf 16846315739) (lf 16846315739))))) (node (node (node (node (lf 1106053) (lf 141304224719037) (lf 1044936275599810616) (lf 1106053)) (node (lf 121508719730829) (lf 878296495538143256) (lf 936842186350526506) (lf 121508719730829)) (node (lf 68723570860077) (lf 119856968712216) (lf 68723570860077) (lf 68723570860077)) (node (lf 105180088500219139439820828) (lf 7516815432) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 5033517067) (lf 3375377) (lf 1044912086343319560) (lf 5033517067)) (node (lf 8412490009117514285188) (lf 1008913530592428078) (lf 8560235120479169036368) (lf 8412490009117514285188)) (node (lf 12175328519692063703115) (lf 7896134290838605381660) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 7852597349) (lf 981901274516242516) (lf 7852597349) (lf 7852597349))) (node (node (lf 114908697059469) (lf 3391803) (lf 7674512144379207122956) (lf 114908697059469)) (node (lf 8633859947400709554314) (lf 116561319690324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 101553901350691461298487368) (lf 95669054717996) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 15705342124) (lf 828739303625916428) (lf 15705342124) (lf 15705342124))) (node (node (lf 14429905047) (lf 3440993) (lf 7453313349478921994260) (lf 14429905047)) (node (lf 1089973376620322978) (lf 9664593936) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16577650839) (lf 102266795671606) (lf 16577650839) (lf 16577650839)) (node (lf 16712130791) (lf 122606686961702) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 872488965) (lf 115457138689183988937637950) (lf 945864779774967878) (lf 872488965)) (node (lf 778255) (lf 878297595318222876) (lf 990895278289027120) (lf 778255)) (node (lf 17248526521) (lf 7822347312344609701912) (lf 17248526521) (lf 17248526521)) (node (lf 1826911) (lf 119854284357704) (lf 1826911) (lf 1826911))) (node (node (lf 42334217707533) (lf 3375389) (lf 1044925280483049480) (lf 42334217707533)) (node (lf 8486322024707362447522) (lf 917539) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6241787981) (lf 8264916056523206393896) (lf 6241787981) (lf 6241787981)) (node (lf 7047274535) (lf 122606552866852) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3342663) (lf 8560054939110678544396) (lf 10134659219)) (node (lf 103915460059301) (lf 6715299469142098378768) (lf 103915460059301) (lf 103915460059301)) (node (lf 12470404365078758055954) (lf 11543642156) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1076488969238724782) (lf 1098955282677751820) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 828750302635278484) (lf 3441009) (lf 9002920916466635718676) (lf 828750302635278484)) (node (lf 135801968418983) (lf 963849490866470928) (lf 135801968418983) (lf 135801968418983)) (node (lf 136353804877976) (lf 14227767368) (lf 136353804877976) (lf 136353804877976)) (node (lf 136905775554793) (lf 909820589593149482) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1543577607) (lf 8658034801) (lf 1098989367538212938) (lf 1543577607)) (node (lf 6509830173) (lf 13087604776) (lf 1099005860212703280) (lf 6509830173)) (node (lf 1630279) (lf 774704902646890524) (lf 1630279) (lf 1630279)) (node (lf 12987084341976450596896) (lf 981902372551442508) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 774704907479523466) (lf 3326245) (lf 111055640854536) (lf 774704907479523466)) (node (lf 26940786647049) (lf 981891933633462330) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858267791) (lf 119858042454056) (lf 114912858267791) (lf 114912858267791)) (node (lf 57731273269289) (lf 122606955347976) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 83418980732527781374738436) (lf 3490127) (lf 8560181039900245147660) (lf 83418980732527781374738436)) (node (lf 91277957943849737030778894) (lf 6346436645261274316816) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6241820755) (lf 7822347323339725979692) (lf 6241820755) (lf 6241820755)) (node (lf 16443662515) (lf 1004413777510744084) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698111115) (lf 3219847) (lf 828752495148138532) (lf 14698111115)) (node (lf 16711622839) (lf 9298167898639304491024) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139083) (lf 119860592590926) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812360888) (lf 122609103093808) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 13745036271621) (lf 3318163) (lf 1044956066809110620) (lf 13745036271621)) (node (lf 352291) (lf 1008900885470511148) (lf 8560181066288524214332) (lf 352291)) (node (lf 7047028807) (lf 138548935098396) (lf 7047028807) (lf 7047028807)) (node (lf 1892581) (lf 8265096221399022469198) (lf 1892581) (lf 1892581))) (node (node (lf 11745222791) (lf 3244337) (lf 936857579513495560) (lf 11745222791)) (node (lf 127554691580068) (lf 119859854393420) (lf 127554691580068) (lf 127554691580068)) (node (lf 53331750412361) (lf 954855485617045544) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449960523) (lf 122610311200776) (lf 7449960523) (lf 7449960523))) (node (node (lf 954848892909928580) (lf 3473751) (lf 9002758786880050085908) (lf 954848892909928580)) (node (lf 26941055115281) (lf 7600833256674315042832) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832803989) (lf 11677532206) (lf 14832803989) (lf 14832803989)) (node (lf 136905641320661) (lf 1004403882979688484) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 85837127537679366701088780) (lf 878297594512916496) (lf 8560226089090658467876) (lf 85837127537679366701088780)) (node (lf 103916399648923) (lf 6420241640352802766872) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294605) (lf 16912449648) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846119099) (lf 1004418177570586674) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 1597573) (lf 16980549821) (lf 909830485197799484) (lf 1597573)) (node (lf 8117414157133615939724) (lf 107212584845336) (lf 7674692304856976687146) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 138548666662936) (lf 12685107357) (lf 12685107357)) (node (lf 139103053766869) (lf 113257214492744) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 13624254603) (lf 3522833) (lf 846758097832804360) (lf 13624254603)) (node (lf 30239724216359) (lf 12483584058) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328519692063694858) (lf 8265105201110486532124) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7852564517) (lf 8265123247394833252438) (lf 7852564517) (lf 7852564517))) (node (node (lf 936836693155233932) (lf 3547567) (lf 6936714439023520940044) (lf 936836693155233932)) (node (lf 26941055131685) (lf 1117010368419266646) (lf 26941055131685) (lf 26941055131685)) (node (lf 15034097870) (lf 7895990184446622285868) (lf 15034097870) (lf 15034097870)) (node (lf 1957999) (lf 1004411577950584844) (lf 1957999) (lf 1957999))) (node (node (lf 31337759301641) (lf 3539297) (lf 8560117993903508357140) (lf 31337759301641)) (node (lf 1499191) (lf 819734304535265296) (lf 1499191) (lf 1499191)) (node (lf 16711868629) (lf 117659958689846) (lf 16711868629) (lf 16711868629)) (node (lf 16577880247) (lf 1004411579695415334) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409392645) (lf 2105567) (lf 1044943972181205062) (lf 1409392645)) (node (lf 1319055) (lf 878304192388087836) (lf 936859778536783920) (lf 1319055)) (node (lf 17181409440) (lf 8265096191712208519192) (lf 17181409440) (lf 17181409440)) (node (lf 778319) (lf 954876376337989708) (lf 778319) (lf 778319))) (node (node (lf 81000834017446539126980612) (lf 3490077) (lf 891803990382395400) (lf 81000834017446539126980612)) (node (lf 1384489) (lf 16644333688) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 95668786282536) (lf 1695823) (lf 1695823)) (node (lf 15638257863) (lf 122609103093823) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013723795) (lf 3195211) (lf 909804095509233676) (lf 12013723795)) (node (lf 12684992683) (lf 684626315713904656) (lf 12684992683) (lf 12684992683)) (node (lf 120410953392339) (lf 94563100852268) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323012656) (lf 747678908379611156) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 3959660571) (lf 3539313) (lf 9002956945263654748180) (lf 3959660571)) (node (lf 1107986675685179542) (lf 1116971880478769168) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51133398278219) (lf 917576) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456441) (lf 1004418177033715754) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4764917767) (lf 17249050849) (lf 990906273606893648) (lf 4764917767)) (node (lf 10805813401) (lf 954855485616750627) (lf 9002902918560800620594) (lf 10805813401)) (node (lf 12027664488512367419398) (lf 9297933718055750565916) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 17248821457) (lf 1135024762163740748) (lf 17248821457) (lf 17248821457))) (node (node (lf 1140973579) (lf 3260711) (lf 134148203610120) (lf 1140973579)) (node (lf 57727112224777) (lf 116559171977288) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717199) (lf 138549740404776) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129453998121) (lf 101161445556232) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10182981046451145187332) (lf 3244369) (lf 7748569336651822268428) (lf 10182981046451145187332)) (node (lf 131403384938639) (lf 756683907067609104) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158293) (lf 927836088755142700) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 1004418175557320724) (lf 16846315699) (lf 16846315699))) (node (node (lf 33537051025429) (lf 3473789) (lf 990882084149395492) (lf 33537051025429)) (node (lf 16711622825) (lf 702645109854011416) (lf 16711622825) (lf 16711622825)) (node (lf 138003407855771) (lf 14227996756) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615707) (lf 115455096930352) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 40134926082057) (lf 3178761) (lf 1099005860212703327) (lf 40134926082057)) (node (lf 1400995) (lf 11677319203) (lf 8560199086184591867974) (lf 1400995)) (node (lf 5436416009) (lf 963856087936204828) (lf 5436416009) (lf 5436416009)) (node (lf 1876131) (lf 963883577471844430) (lf 1876131) (lf 1876131))) (node (node (lf 9346855575561) (lf 3309875) (lf 1044946171204288520) (lf 9346855575561)) (node (lf 1400875) (lf 13087146060) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 1134999473396219944) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056427) (lf 134155384815624) (lf 2056427) (lf 2056427))) (node (node (lf 5838675991) (lf 3391835) (lf 9002776801278559600660) (lf 5838675991)) (node (lf 11215841098488869093392) (lf 774698308261478416) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 11677859886) (lf 1761367) (lf 1761367)) (node (lf 136905641205973) (lf 909817291058266148) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 103914386186389) (lf 107212047974416) (lf 6936741474914936373286) (lf 103914386186389)) (node (lf 138001394393243) (lf 8264916047727113371672) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398229021) (lf 100063074910262) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727329235005) (lf 1044957721042681906) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 1597575) (lf 1056879) (lf 1004418178241675324) (lf 1597575)) (node (lf 270351) (lf 963859940656201752) (lf 936846584397054000) (lf 270351)) (node (lf 12684992669) (lf 1008889885857742872) (lf 12684992669) (lf 12684992669)) (node (lf 139103322218653) (lf 116555749425224) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 13624369291) (lf 3293461) (lf 747687700647411720) (lf 13624369291)) (node (lf 100617059377319) (lf 1335372) (lf 100617059377319) (lf 100617059377319)) (node (lf 981897982089117834) (lf 94569274638376) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638241445) (lf 1117010363386036310) (lf 15638241445) (lf 15638241445))) (node (node (lf 1543675923) (lf 3260741) (lf 6272640659568023879692) (lf 1543675923)) (node (lf 24741897609229) (lf 123158389456992) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159329751184) (lf 100067101294636) (lf 123159329751184) (lf 123159329751184)) (node (lf 7584210991) (lf 936825694683004940) (lf 7584210991) (lf 7584210991))) (node (node (lf 10330320810210796666888) (lf 3309923) (lf 7674692292762348781588) (lf 10330320810210796666888)) (node (lf 93696104730989123407757334) (lf 963849490866438160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711868569) (lf 138550679928886) (lf 16711868569) (lf 16711868569)) (node (lf 9150697582724241866934) (lf 1004423674323501094) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 172037) (lf 2023663) (lf 936859779543466058) (lf 172037)) (node (lf 1826971) (lf 963877533110681628) (lf 990906273405468720) (lf 1826971)) (node (lf 1728707) (lf 9298167903037351002136) (lf 1728707) (lf 1728707)) (node (lf 1827023) (lf 113257214492748) (lf 1827023) (lf 1827023))) (node (node (lf 95117487743115) (lf 3473695) (lf 846770192460890120) (lf 95117487743115)) (node (lf 57727112241189) (lf 107214598111286) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465414) (lf 783718701655769128) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577781959) (lf 76972189384712) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161436819) (lf 3342667) (lf 1098955282677366796) (lf 14161436819)) (node (lf 11611185293) (lf 85771570872336) (lf 11611185293) (lf 11611185293)) (node (lf 120410953375891) (lf 1116987273641525292) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 122605479002132) (lf 7852679251) (lf 7852679251))) (node (node (lf 6107389979) (lf 3342709) (lf 6789149506826970382372) (lf 6107389979)) (node (lf 66524279136297) (lf 8043744265628499492880) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398212635) (lf 14227767372) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956283577) (lf 1098971775352168490) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 11208417415) (lf 2105569) (lf 1098992666073096272) (lf 11208417415)) (node (lf 10805780625) (lf 1135014319756378152) (lf 9003001997752602951730) (lf 10805780625)) (node (lf 127008023109831) (lf 100066027552796) (lf 127008023109831) (lf 127008023109831)) (node (lf 876645) (lf 1135026961187029068) (lf 876645) (lf 876645))) (node (node (lf 5301723143) (lf 3162411) (lf 1098976173398310920) (lf 5301723143)) (node (lf 57728185999369) (lf 123156241842248) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297806) (lf 92364077596712) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136904835899561) (lf 122608834625544) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 86321931657349) (lf 3195219) (lf 8560280119092047478796) (lf 86321931657349)) (node (lf 130853629116558) (lf 8264898028930557345808) (lf 130853629116558) (lf 130853629116558)) (node (lf 7852433429) (lf 963864885774172204) (lf 7852433429) (lf 7852433429)) (node (lf 68727597867093) (lf 1044957719029415956) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 33537319477269) (lf 3383707) (lf 7674674287159932289060) (lf 33537319477269)) (node (lf 1531963) (lf 6346436649659320827928) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 14362214486) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 127550328922160) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 79791760605869319544422404) (lf 3293449) (lf 747674506507681800) (lf 79791760605869319544422404)) (node (lf 10773348923201055662114) (lf 878304193596047406) (lf 8560280150977884684358) (lf 10773348923201055662114)) (node (lf 1663051) (lf 927827290380402716) (lf 1663051) (lf 1663051)) (node (lf 1892515) (lf 9150566958536455831630) (lf 1892515) (lf 1892515))) (node (node (lf 44531361882121) (lf 3424567) (lf 1044950569250865160) (lf 44531361882121)) (node (lf 102816082665643) (lf 1008919577168183374) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388905489) (lf 7896161319033439420456) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943787) (lf 1004392886252634124) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268893331) (lf 3539291) (lf 945837291111579668) (lf 10268893331)) (node (lf 32439284424723) (lf 783705507516235792) (lf 32439284424723) (lf 32439284424723)) (node (lf 12617996332616565440534) (lf 95662612480046) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1117027414004498644) (lf 945846088077295652) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 88521223348365) (lf 954870333050617872) (lf 1044926379994775590) (lf 88521223348365)) (node (lf 138001260044443) (lf 8264925054926368129048) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555767837) (lf 963872580610654266) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020102025498824769596) (lf 1004411580903374904) (lf 14020102025498824769596) (lf 14020102025498824769596)))))))
set_option maxRecDepth 524288 in
private def p36759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9e498c5409815a3722a03c69d0ef550160a58dd8916318c4325898d13aa22c421381b725da07cc06a80a30225500e0d09401931e229e4e388a6a7fb05cc0c1818527fa36729ffc2ad05661af41ae53fd9bc21e2c1cf53fb807e112a9e0d3c102a94fe634e86e327ef19ec3bd48dd938e23729fac90312e326544b848ff938e23fa9f9c25f02314fc615682af001e19bc14853ef8ece4fb6225892113794fae09193c2a7d315bc0b553e784c210da9f2c89f13794f8e36086b90f9d4f860e792d8a7bf21141ab8246a7bb018c361846aa7b703bc075802aa7b319f400f82b0a45f460491781e522754f5e3f1861b1039151e21f8546a7a3214431a93d10a4a25d44bb89df13aa262c4b5864b043a16029eac69b0dcd4f4e127899703e222e648b88b8a7a306fc3ee85250b894f3e12f81aea79b1f94201464f8c62193a9e5c63d0c7216a21d8c18307614f264c789c5938e27129e3c0c704314f1635c86e2a52b46e42aa9294a78700fc0a993c1a6e6112a2a3c7590a8d4efe7b1855520d949268c285552491151e09f854681a7011419f80d2a77b08cc11d81ae91c7245447153bb8472090c0d753b9826a15229dbc63d0c7216b29dac63b0c7a150a9d9c6c10d7a21121c1c27107054ec612b81aea75f10fc09a8546a75b1f9420253ab90b210d29d4c43f0a8d4e9e35680530dba01fc9d2c9a710ff262443f53a388761adc23352c584ea1ae415748e9a58a23a21a6c0d906994e863f28406a73f071410b539d8e0a0284188539b84b610c2149c2730d4a0a4a9ccc6910db94e5e1ad93958e561c9c345539384de021c17e5391973231cc0558d36a71f217c21c53679bda37949b38df0a71b11e4348844aa26309cc17183b50569421e84390c901fe44c2843c103020a421a9c5c04702cd399e72d8e670bd639829c4c74b0e9e100a9c3c26f011e0bf29c2c27306764df2490c98912414e0e352877aa703049401e855725de4ba40a9489f9312227a9bfc04505154df60228292a6f71a8440b877aa6f320649bbc56d0ef94dd625981e725e64c4c9b9c9231143245445047f18cf219ec3f853718ce219cc3f852b38d864aca9b7c69b0d721f8226fc6390a2a03a426f536d90be09a421a536b90be09a421b53698e3e10ac1b680d906954d9e42587d70bea1ff439b89d313aa26b29b2c42326c7216421b53618e3e1cda9afc63110a61434326529984ca10da060c0c701824a6402d802aa6bb237c462535b91e622629acc7e110aa21129abc43b0c7e18f4235535584ce4cca3dbc7b70f9221129a9c08f05f54d461808303094523ce4e688f2a69f09cc0238290a69b03a408a534b8d161db43855349827e152a1cec42907394d1e43c891aa68b1a7c0695343806a11229a0c3a325654cfe04b849ea67b18f4388802b0382091a99dc9df11d107be318864d03de4ce64c6933793aa22c23f0c7e10fbe1a2a99ac2652667039c08c5331a3aa47f415e90d0851f1bf439740d384e60a3a067c0cf0022034a158c27505614cbe04b84a0a56709d4959532d90ba0f3c21c532b844e042208dc26502354ca638f829706994b2e31f80f325954c9e04b84a2a64b1a6c991c6f90e1d264e4ca8992a643099408c531f80864b34015531d8c761fbc422531b8eea207298cc759027e0e4298bc0e7262b0994089421b8e921a2c3c7877e84330864119821aa627157c0918154a6231a4c141530f8d62016422d530d857a4c2e140930980fa4c1e4638879939e21e2982c19300fd4c0e4b489df11454c0616b8280a5ff218c48c52fd9036062a97dc2d1062e0a0297cc26b063a0a1297bc3f3048d21ae43589bb0ed14bd63ce818f076924d649a89cd12314bce34a803f0abe1132978c557024a0552977c69705094bb612782310c9622ec4ef898aa5d70554974c8cb113b26a444e52e7926a273444147af8f5e1eec42252e583464b8e3d692e1915626544e452df8ae205aa96ec237046a0d7c41f83b6a5b710a40ba8789073e1eb447d89df13854b663f185de82e31a7c146416b82e2004c0b552d7812a032296ac6e125a71ed4968c7c710894b3e21e8705014212823f6c7ed08054b36098812f048d4b0613982e30515234696088d0a5971cb426f52c98c7e1cb4271529983ea07fc0608247025e09d4065802b03ea07fc94c52a784f24a9a46dc63f09bd21ce43988da925b262449652c7905e1ce44ee92c593be26aa492c9cd1269218e4318924a5872494960c9cd1345250e4d9894291bf273446f49a5830a091a4b1c86b12c524f63568458924f1b74433c867134923d643588f491c3219c493486f90de2382469c9cf11a521be437893ca57f213c3d552bd939a234295dc27305254ae609a856502dd224e4c887159366224a388c189031a00aa0c5c7150ce21c420c3c18b030e00aa95bc18102fe00aa95ac7e3038e177a959c06305654ac620b92af84b610da956c90d13be2742955c71f0a02214c31982550c9a21d64c8887513621cda954c13307211e0e180835c8efb1e0c339877ca54f04cc3a78390a54b070c0e384a2850309ac140438984ea19ec1c482b4a54320c40e28404a53b4a8494e92a31c1a14345cc52a38a0e13c471e52a1a54239845da85091c1d4a865dc929f9c66140c5d24bb989f613fc2738bb8a53b13f428084eb1c294a6e02d929980be091a94bc04302dd) (ReplayFast.packedGroup 6 0x10e420a83d51b5230540db87d904961ff44ec88b703e6028c056931aa8a337246f8945118d92456425860b03721f5c24087fd122a171aa28c84b0c1604342058269087210541ea83cb1b5230546ce8427036e1f6412581750ffa276445b81f3014602b45c885151baa18dc11880d50225513e3fe88b99172276aa26c4ff1b71512e0748118a893372427d8db8a6574cac0f954478d720ac2a21c25d0c3e196aa1cc1c70bc150d63618468922b24544ec542d89fa36e24d6c24f2885251638e8dd4912b095c0b08212903f50d439b434b8fb2279c38f82f913564cec486942d06951f460e887ef0bc11cee0a581f0821b1f44086842318d9043666a8ded287236e436b8dc909fa108469880b10e6a26d444a873b1722093403a810c8e77108469884191b52102c66a8ded287237246dc86d709fa1cd44d688e506560be46bc82f713564ceca23835d0e4e1cb439586e9227a206c997924b095248ea39ac73b103e1cd23e8cdc91b7233546f684fd0dae37c4a24884b0e7626d44c98945135a26ec3e88c6d26cf107c0c547d19bda37c442584fd0816182c3fe87d1104a1f649b38da903a2105469880b1096a110423f8dd90bc218446f4824f0c995126425840b06ea0dc41b58b911a6235e4073841f082a31b46d4860b036e1f643fe89d113ae24344d883e90e660bdc38b835ca88f03540738d790e3e0be41a5544581ce0d72a21d35f28834ce40f9543f896244eaa1ec09701a150ee3f185e0a8730dc42108d30914b4cdc4525437877610e2a1ad4290c9d50ce351828ca8630694123542f88a211f2a16c22707d150aea0b864ca84b1394a125429932626d244bc8970215509e396835ca84b502408654238d6e1b9aa10c66f0cf21c4aa0fc98d1376102c20a8da9283b1f643fe541b86764dfaa0cc963123d505e3fe941593762632a09c2cb23b1230649088c0a7ff011c9e8c69f05214e9e4ce898aa71b071c6f2538190e2262a9bac25b08714dbe11889a0936f042439b8897912e26da9b0c69527dd4d4e34a91daa6a321349a5c60528214ca62818dc8a637046c5c853139226265a988c13f0eb20e4a986c00f003605ba458c24f1161030602180c0a26344c415852fb8d424d2a976c63125d94aae2f492aaa5f309d49ff52ef8f0e4f4296dc473274d07be12781ee93d300cc986464b90a2192a4f3c84b26c127961b5932893c70f0496d49df806a4e321a6c42b0699275613a936e93a709ac9c049cf807e4dd24e6c6f326a5271e21e9350938300f497749b38d2e4be24cac26b2621262601f931292fb215498d49178d264bea13ec26b04f90d2e215834a85fb09bc17e42fb84de0bea326c6310c990e7e214839e853b09b414e429b84da0a6a14cc26d05310e8621483a0873710a41cd434f88560d3a141c26b050509fe135827e850b09ac142438584e20e121c0c2710701171e31985c6898318dc26048bd922e22f2489c9171225241648b8904915b245c4564897922e225a118c995046122de4ca88b6928b26544a2494f932a253a48ac99512f922564ca889491572654455400d922a0032478c91511e1233e48a88ce911b24544464881922a220247cc91511f121b64c4886c92b326244ac488b9312222a4b2c98912c926c64d989b0929b26cc4a64933936624ca473c9b311cd25b64e3896c937727544e9497793aa25da4a0c9d51281243e4ea890e91cb2754472499d93be2672438c9df10e125d64ef897492d3277c4b4494793be251a486c9df121923ee4ef88fa935326a44dd498593522612485c9a91215260e4e0898292af27044ab4939938224e2477c9c111dd221e4e0888692ab273c4aa4909939e2422476c9cf11d926664e6899890c32734430495d939a2572417c9e5105d27864f4882e93bb278441749a193ce20ba4cfc9e3105d26764ee882e8cdb2674336499b933619b24ccc9990cd9230e4d0866c9183267c3364231918208c245fc8bf046122f64618230917722f41184871917608c2006c871001921b6436800c90d321a4006486590ca0032430c86100190fae21383ea87cf109c1f343e9884e0fa22e2c6330b8915f631a857c8b0318d42c0457f8c6a15fa2c1c6350b05131631b84c4897f18dc25f44c38c6e130a951c4fd25455046318864a8c8f18c432346498c6219229f0c63b27c14b6631d92d8a81f09a49c753b9887e4ee29a0c6c326814df6139937ca6ff09cc9bf535f84aa4d7a9c3c6f3270d4cfe21e933ea6931d649a45327887a4c9a0b8c27302e14cbe21e932ea56b186c95a52c1808e4b02148c27305210a2e139828a851b09cc14644e38c7e138a185c27706150c3e13b830e861b09dc18645db8c76176a252c43d0949127e21e849e893b10f424e52a984f24aa226ec63f09b9136e31f84da89c318fc2704543887e150a159c27505650abe13a82ae856b09d415a431184ee0c421c6c27907190e4613c83908a9710fc2a54545887e1512156c275055911a621d84688b2718f42c9439584f20e521c7c279071d0e4e13c8392862709dc189446b887611aa233c43b08cd118e21d846288cb10ec23244a1887a1282251c43d0945152621f85488bc718ec2f145df8c76177a2eec63b0bb9178631d85e0a54b10f4952465b8c72196a9eec43b27b9503635180d2a76b10fc9da539d84ee4e72a05c6a5269d4d9612d9364a633)) (q (ReplayFast.packedGroup 6 0x214c89c947703d64d7a1c3c38700551c6e32890d288ff513438d8de91bda517c0868265086211fc127825318da30541ea8cd506d60dc46bc94251a6111fe6e48de9021a517c38d93631be218041328437106a10c46f6885315722adc326898f131a23fc4dd847f1a620dc41b3948b19aa35e463683cb01ce0d7c6ce948105421e2c0898de1017a030c99e447f9bda37a46e4945f0e3611fc63680c712824c5c6bc494190a604349b18df10c0219344c788a704ca10c41dd836b19aa0f541e58c151b3a05d4089823d0422050c0d0447f90a60434a2f93631be21804326898b121a099421b883508fe35e4073945306ba36a417b84b5836e376223fc853021a517c9b18df10c0219344c889b1131e229c132843107760dac38f8cd50e660f541e58c151b3a05d46dc84790345076e6ce898d137625044c788ff021a06c40dc81b71bca36a4202837d26320e742f1882308fe1ff40ed84b48e3737a438d8253182a093c6368221043e37b4429945f021a4e6c9b283cd07aa367466a89e51af252360c59425818e4c5a4f2c71f13ca23a439b471b9bda37a438d8dc8838307040e1802a8e37517c4128c6d04ca214c086939b26ca10dc6f888350c0219344c7899111fe26c439b873510521c7438f8dd51af203a41af871b1b71209642986030c9a26344c889bb136209940869363086e37c441a8737104a1c7438f87fd1baa35e4208841301d25092a45c10d04ca10dc41a93631be210c41b88367082633546bc87fd01ce208ca40835e9bb310446ec548982ea068a9b1c26526c522fe38a88be929325dc4a4548793561cdaa42c59d02d9520e89d84a9226d251606a80f3128a26da9fec79510894a96240872309812ad63f484050ea71d4c42248dd84b64e7a3fcc04725751c6e36b948119a91c6636e83eb90ce231a170c42701e61cb41af829506ba0bdc429947f021a2ad430087d926be263c4c5898d1322237447f890d13761c544d887f90e6e1cd49cd88290e321c6c34783bb290233549528c1500e2042c1708227050a0fac462874113314a961dd825b052a18fc1e693fd2566091c95284e2a9030eec14a829f07aa367460a8175073d51fe086825528fb4dac6f4547b896612ac91c49e790a6279ca3cc0a328e5279e9b28df104b64e349af89911362279a9c6c10d0bca17ac9c68216a8ef1c7c43a547381b21c7c4db545f8a425136086936aa8931044a2f54259a6251446d4532b8afe36e2196c60326be26444d88715131a4cdc42980ad26560dcc1b68d311af203cc39694511b521044196532b849a4cac08487370826104406a80d90e2e34c46d494511af1505e302884d0c994f9e42c93e6a6d30bfc4188835080e08f4a285367a8a24ca641d8406865b18143ec832ca25b06dc6ecc7d907d1269637d830c92eb0c94896496b8c7a2692499c9331321250e0af8159005523964b68582821b043421193669167217c1d047d380e6042a2bfc25500e612fe327940103450cb6429941726bd06ce0559368821b06cc99494491bd2215c133810d09ca5092086cded03664ca4a248de910ae099ca1294491bd24ca428a8dd50e3a06cc6e487d31a6231b4058840b10ae36e408684190742503c6d48c1507760f2c1258d9d02ea0cb41b38d7901ce23942bf86070bee37646f285950fc63784228878b0b0625bc4b9894d120a12fc1cf847f052a17841ac835f039e51322bfc24b11ca06dc213863703e622cc45788b5114e25b44ba887112860684a3284b50296379423f84bd1bb21f8c2ed85950a4615fc6f048e5836e179430981f31bca22bc4ba9464865b04340d994491bd2215c1d08c15281e0f2c6ce817518da092c20c8da9036e0eec99485151baa37243e98d310162102c6dc865128e6181c6ec85951bc211443c5858312d625bc4b988e5136224141968735073e09ec3639475852a0bbaa39c1f3116a26c486984790e695126a2481b318da093c3e98d31081610646d481b71b92180c058946ea8e30d641af944d8e4e0c42994cb91265251346e45329a65237b2a12c81b0cb54ca60d993291bd231b43e98d31172202ac0868373019e44e442b824d0742503c60a83bb079636e46ce807302ea50940d18891914e2242994cb91265206cc5c88c6d0fa634c4055824d0816372430184191b5206dca37c1f3266e2634324546d850651ae4678922a6d30dcc06c82f902124da4a34d33b111d519e12081aea8cb1f7424085c6a8c7031408d541f830e0eda98dc0e109851f4e21081b39be231b498d8de9283e34c421281b31bd91b263f785e2874309841ea8438836706cc2838db88367102c3029463172209941ef884d049e19344c7898d1322229c47f9337137626c43fe87ff104620943ea87d70fa61cdc3998de506ce18ec0e88d7901ce091c0b98db90d1e093c0868ab50d9226643368907137223d43b381b306be20d421c83bb07aa30540a581a08367043415b840b052a0a7c6ce83a1073e0e141e48145036607c2a31c24f0a1a0dcc055935f135a264411387150211507e6f8931b1bd2507c6365461818a02fc015541f8c0a2134127941f2821517e3ec8605109a505aa2ec25f0225516e88d912d062e44e2a2cc0130721515e02180caa8ab1fa40e4838b08114c6e42f931aa8a7039ca28c2ff06b94c6e6f6818b1b9237c463694511096182c086840b04d2) (q (ReplayFast.packedGroup 6 0x258c49547198d261c644ca553b8d2e0a0aa9cd30700fd54de98382809c2b048ca85496592ca23325cdcb9b177238542768ba2aa6b1b0c03182b4aa6700f40cd950aaa631be4993552f8032032aa96c4c7259d54ae170828488ab1ab422a55298b924c9aa93c08f0de61252a92c73d0a65548e46589a90ec554863a68778aa3f1be4385551d84fa545405b551b82a64f943b355198d460cfc9be55178ca218b2a8ac887119153cea798282aa271a743bf551184164a5aa87c8150ef954360f38154aa17054c9748994aa1311cc356950780a6116aa82c03d2a07054c9748282aa0311bc3569398a9ff16149d754fd8b0a1adc23454fb8e8e04b429854f9826a05b2a7bcc11181e17ac60b54f5850a53ce3b394f19352232aa77c67329db004c14854eb8e821d9aa74d3f50b05539e3a693b8a9cb1a9414854058e3e5012a71c4270fb22672a70cc611b7610446d054dfa8d60a022a0c67b08ce1502a6ec27704ea0d6a2a0c5410b251d4e3ab8752a9b7194428c478380564f6c3c152ab86da4aaaa6cc0ad049a07ca181c35d06be0c0c151868a8f531e1c3d454d7846e236aa6ac78702ee160a9c6c25501b64e3432754d384c210c2a68c03305a61a5ca67c07f260e0a0aa66c051006a01fc9a38446a99707443f785dea993038c072802aa98f06dc3ec83e6a743106c9d04dc984d23722a62c79b0771530e2f4848109d24a12a60c41f086d52fe12a85090c9d52f63c5817d073d52ee13294b187ae52c2958c35f28e220d495854b98c0a07caa5bc1770f0e1602a5ac60b1af148d62389234a9670b4c8ec54158d32112a3ffd4150ffd52c642e84389af310446bc51e1a96252cc8f082cf245552ce16e82d7239d52c686490e505a24292a57c98f132227144d887ad10521ccaa56c64f2956241648289969163180c45854418ac6164a98fc09504ee4c7a71ac24f037217b46fcd4412821358e7548c3f1bf2358c71a549d87825272a55c3c102ea1e241cf4d638da6278a62bc787294627244c989710c9e08742c04c5398a6358c2f68c5698a717ac3028c52a953109c3ec871d1339529e0c7859297bb17ac5ee54a584a6068aa51c7870f5552760ba949c827304f409c8246a94314dc2d84c9b8c02180c2f48c9aa93f138c28b549d90a212fe12984bea937003c00c80d0a933071412354978c2a196aa44c0732911483639680f309c147468e89133063e4832a4ac6e105e1524e04a94918df60c3a5cdc4e90a0613ec5cd548f838a4eb2a45c74f0efd521e126884b015a51ca375c99d290d1ba6374866f0dd552064498108a8ff05f43c5823112060e72a3ec15b02c600aaa3cc8bf02114e0631881772702193aa3bc339080d517e350877aa8a7014414e544f866e062a6f0c72d1bc1513619b8ab70a35510e03981a2a85b1c0c188542b8a36196aa13c24f0a02505aa04c7d70ff950161b68736a71b13049b4c94d13214d9e099838ca6570dd41b98cb29be324144f04ded909a50aa6f4c35f05420aa41ee4de5887e10f42ee4de181e60d7a453c01b02cd229645381a283db22940f64dd99096093405589b691cb23944a54951917a25426eac1cb048d372642f865a9b7320c441a85e11b5308f446d4b91879610e441988351721367645c81f29af306dc3ec944f03e5229e45388ba9a6306ac0b54cd591721fea636c0430191305611e85e097230a7c1af8241076d26ee20a89ba95730bfc55bc0f3284d279e05b89c7911a248a4a2c8671235209614a86c705e502a60548dec88ff05742d6410da82a504206ac23d023102a66e4942d01aa04340548227a6c6062a06ac0d50152031c4a241db8ce21a043bf40d581aa02a4086936281ab062c6368df11b9220944f3860b015211fc0868227082236a49b58265253210c44dd8de9108e20c46f683bb1af218c4326842b06d6262c66a83cb07aa367460a817503b64c8406a8870844f31b46f882271b910e1e1828386844f279c30580a9021a4dac94c89c71bd2211c41880a30c9a263499b833903e606c40db8226904b279c054810d26d637a44128dec93cf0434127947c93cb1a8c95d49c78152251623f811a928343e485582bf21710cb64bb898c85c351ac2254227880e36a20f7c857288502a65c881ef26ca062c086825b086e211c6f6939b07764dac6f480a906ea33541e583d51b3a30540ba932a81530c54086825b086e20d44238ded26ca4dac6f4947f13ce35e44dd8da90152028c4a2833906b902a66f8847f22724e349af89911362372405487370e3a375496586f905c107be6f68c6d172211fc0f78d3101560dcc067913883df04349b58de910a631b4a3f89411af207bc1ba8cd5044e028c4dd8da9036e3724301935f135a262c1968411045637c49f38859182a10cc6dc83bb0afd26ee9b482ff086e08cc11b9366844f0dd466a89411af204349b58de928fe11fc1138da9036e37240568603135a4d7c4c5832d01f24232113d369044e08dc21b432d821a4dac6f48631084e06dc20888711be24f9c42c8c15086605d41e58d9c844f4da417f843306860b8c1ac41ef98da25046bc810d26d637a4429947f08fe26ec0518dc90c064d7c91f89910e2a042406a822701b607bc6ea92cb065a1cb46f8835d27ce271c60a8617280926ee23f8c6d281244e24a0c10d26d637a4429947f08fe0db4a3c836d245a) (ReplayFast.packedGroup 6 0x587482684ad01123094b1a863b0e7e16dc24885332b6604747fb81ab2cd240e42288db2acd3090c31e88410c7e4f7423183b70cf60e42b33d6671ebd3f867f08f88accf15740f3961d209a12b44e792f31fee248cb2a88a120d204940a75665806e079c2ae8156acc71134a3595ccacc318f431d863f093e1274010965f8d02152aae9d5d31245597631c863b0c45596e31d863f01421c14252564b8e9e0e4a61ec7f30c5130d6b139068986715342b785610ada3d7c8349079007e4bcc092963e984b18ecb258639184a1fcc31481d50c46153431e856f0ac215b47af906920f200fc34a81250e7e053c44f89bd185f55dc2d840df81ba037c4304c25985e592c31d8c25187a205483c856f2c4e30d42a99068984b58748268c2f2c9615bcb1a863f2c4e30942929068985f18ec31f961d209a30bc61e8c33090230b2617cf5f2c3a4134b25863b0c7e205483c965b0abe30d4612cc25090230bab2dd0792c9659362a6856120d200fc34a81250e7e5932b2cc71d01b64dba9bec6a526f953de31c863b29ed595e31c863d0f4216c2b2ac63d0c76585ab29c63d0c7618fc23184650cf2006425256518082537c226564f896611327f0c3251fc159360a98c3fa7ca1da25eccbd9187e30ec3028c3c987f17b42fc8c3eac9741c431c863b1822303c2f48c0aac9320dc11c8438ac8f54647c44ddb8c7a18ec72785eb1cad319e31e863b1bb617b46334293808e0a4ab22d61d20995906b1d864cac7f4dcc0a75635ac8218e431e863f2c6a39d472884eb2c7d58d6b20863d0c7e58d431c863f2c7d590e443887aac8318e431e863f1d3639dc72984e92c7f145c82e563d90a614349af963ba8521ce2b1cc21d0c9d58de1ba837307aa32b2b1ac4f50a0e384ab19c0950df6062c20c8310ac630d1c14d562f8d464d3a786cf2d106e08e47868436ac5b20dc11c8436ac57205431156278c7a18ecb0f538b82664e2a798c54d0abe15547988f252c4b1d349da561f826a1512b0bc43f26913c3678682b71e363bfc1688f08ac2b08343134f1b867a50ca786d6252c2a1a44b15961f2c3a2464491891b1e364af447988a11102233c4338f292c2e589c77d8f0d1e2258b4b1782831dfd58be351828d05c63c247608f030d5e0144ad5c6db2b5601f2b16c315067a0a0477f4f0d8f421e9c798881726f61df439e874d0e9e15347928f0d024a0e0c1e08152ac575854b1286910892246c43396170c7218f43d08923110258ac2d85629ac523c5ab15c63d0c7e064c760955f00fe3c5c0289629a7ba3c0ab13c56f2c315896020803f1dfe3becb11c33d2c431a8c3fc561fac3a3c6c79496190a9a15bc225803f1df5587631d863f2c371be424e56198c7218ec40d8622ac2f1a4431e863f2a023c5c9ee8f030d5e1b74b0ac4791d813c6e25484b31e35520e1a080cea8f751eca4154358e8a1f641c24bdd84c20f6421c4bdb80c650d25eccbd917ba2f6ab09c9450db555ce09c9572ac23016414d5589811212b4ac4560f8cd214cab06c70b0cf21bdc37a87b72b2d581637d9604abeb0ca4afa560b82aa14cc4ae8898ac1314c4004845a925724ac29655ff8a461794aff560786520a12b02c3ed0621580e0f292f0ac031f8c2ed55ff8bb616dc2568e46abfb16dc72355fb8df60cdc38955f98df61c3aafbc7990d1557d60f292eb050957ce37c84a0abe319e415855ef8e0a128aaf6c6510a2d06b60d681a7048d57ae31181c70c5957a60e385e2abcf0b5caa055e58d5a11cc0298458abc70e8c15955e18d5e514aaefc6ad08e61b72aeec51508cd576e4698864abb3064c2d555d787460e42aeac5770b5d574e4508152a94f1e74a5355d18ce219bc26384672b9f006425055cd80820a12adbc12d070a56dc14255cb808605bcae4c02101a1571ea0c844cab8b0ae414055c38b924ee2ae0c385131210443b455bf933a56f64e187acab77008406655b98d2e1d0414183832b6f23cc46255b58f8a4de2ad6c817068256b2ad9c12d0e8e14caad8c8150d421e02ad7c399078d56b635086f90e2556ae1b6829aab531f143bf55a78f8a1df2461c38511f2230aad2c56f1a610156136808b00aa00329adc123007e054c9ad838290e721cc49155a38cca0e0aac8c2c12b21567e0cd959eab434af414d559f88f24f0aacec0130042032aacdc2bd0505566640d8712ab2f1a6c370559588ee55d2ac9c051033601e2ac8c34706ed563e2a98766ab1b1e9c3b3558b919e2652ac4c5b70929561e23d86ad00a61b6c03e84f908b1561639886daab071ab436d55818e9a4ea2abfc28328d61122abec20901a155ee3e086e0aaf34d1c22555778f421d9aabac03508964d1c03e55738ac64ea2ab8c193278555be16f80351246246c440886700fe0f049cc556d90fe557aab5c6790e1525be4a6896eaad305dca5192e1a5c20682474c36d280a23a41a655678aee06ac2d755658df24cbaab1c6a1102a1de2ab0c5c90a854fae2af93eaaaa70104aa98282aabf014c03f555d8f9e1e9c054555b807a066c16994ceaab315c43c055578d021deaaaac74d026a15ac9d45553918e219ca80555185c20a0aaa7c053033601faaa6c38f071a19ec00d82b4aa9719e4353932f096e1162aa4c087016d551e3288520aa8b1c140508312aa8725c44d0554180662652a9fc6f3092554f62db8c849257)))) (q (q (ReplayFast.packedGroup 6 0x1a4425680890c7218ec77584790892248c446965d2cda573405c5647895a028cb2355ff8a9e57fab36c4ad011258942db85f32cba1a4401d80b9111a248c22484791dd5597618a82932cb9599637d870cacbb3e041928fd8ac9b58940519045209212cc2a796478c7208e411f863b1c8e39242f585ed1c9a320440b8216984b309431355cd8bfe3962838c0a3090e08e411f854d0ae23d6c7a78213095a0224ae686910076593c48c8923111a233c05c81eb1e8e41c419b833d1e763cfc48b8f34ac870b4479f55fb8d2600e414255cd8ae23d3cafd89191eb6028c11c823f0426590c40b83150d42153421285631eae57347a183ed2c8b3cec18d8f3eab9b16dc18a95b312c224e4ac4865f2b9a4aec016964eabf757ecb21cf47064e3cfaafdc315014608e411f82131e9e41c47ad55cd9e6a0c9479f50798b6e56ca838c81712ba24942a684250ac63d5c2db95892b661bcc7a183ed1e7541a63539357206941363a7903982660e4a808c33305253d7e3508ef3902e57ea444c6992b99121e24390390ae23d7c44486390c7a064c2d887c52022066c7794ff78c7618fc99f4f2d8c7618fc71d4ebd938a267a61ac6390c7620543144a41ac8601f22e2c0590d621162243c6390c7a18ec83c85c52c3a1a5482684a9095641c47968487186a189431181d504161fcc7af803f185e41a421f9349276a3fdc39e8a40985f1cfc61f92f0890f1714b0e904d095241c483c86951112064c31c863d0a9a1584834873f185e59147af85c52c3a413425490711de61584834812520f21cfc01a854d0d2a26e44de89bf12ba2484299844b090e11c475e56458b8a587482684a90ade41c2b1ac96310d150d62a293b5003619ec9ab53e58226146281cc8890326189e31c863d0b55171683c85c50a9a30d22e2c6270b8940963e785b08c4f00d477945c5a0f21a54226891f1352171439f86270ecd3af681290388c4f222483c85c50c4e050c29181930f424edc75e8574a25b4f243d64ebd8c721cfc34a844d123e26a449188a1187b18ec4bfd2f10ed225e60ea8c3c8c4f1714313888903263d7c4bf87a112f2536c838497fa0f2171439f86270d2a113448f89a90ec225e47af87f320e218e431d856f0c4525e62db96448b8b189c83c8695089a247c4d4891911e6248c4448ebd0c7a18bc31d9069087e4d247fb805520ba3d7a02ac74111421a544c481230ed21d9c12581b9286a0e141c185f90b8a10440ba897912fe23fc48988bd295601548964627a0f21a54226891f1352248c450891911e6222475e863d0c764f94834843f26923fdc13887410c4e41c482e8f5f1312048c3b3824b03b20e0cb1586050ed158ae31c863d0c5e18ec31f8e971cfa05f4a5b80df2c2b25b445d4627a0f2247c4d4892311421a54b0a87f30ac218f431d843f26923fdc31c96270c4e3d7c0ea8988ac2b41e431e863b087e4d247fb87410ed1536e2b793b6a7cb41e434a844d0e7e247c4d48889032618e431e8c2ea6fb0cec9be505d8aca589a812c63d0c7e4f742328fa3009609b40064c358abe154c61a8f5e98f306ac3e793ca984b4eec44ac7c52795222663c88950a9a2224796961d209a15c42b68f5f20e200fc2548c25089a1a64b234c25912a31e42b190692c3a41342b690710b6e15c47af803f024a30942d2854d1232248c4ae88a10a66053c39e81e926f6409263cc89518f241c42b7905c90d721ac48f505d98f241c444a856111123cb483c8f5f18f241c434a88950a9a587482686390c7a18ec31f9069024a4f94253905d29b63bcc9e1964d08e21fcc81c862908c6031ca1053e5807e41e444a854d2ba64bca63cc5e5112a58748268c250c7218ec2548c7902c23f866e28c630bda370a63cd0790a9a18f431d8f5f0aea00fc979843f2692248c7fb88a10246054a44ac63d0c762254834843f2692589c2a293b52c4a3fdc7af811d003619ec39e907926ae40e452090710aba587482696350c7e1a5425493c308a238da520c6390c76157c31186250fe6075434a876927ca262244ac8891e5a18e431d8a4120f21cfc44a90710c4618943f981d504161a542a98f5f007e30fc0ab4a419132225483848998c7218ecb154895ac3a41342db854f2c3a413431d84a91c8d2226b0e904d0c7622247c49071095a2254b1290690b6e153c7234895912a158c83448959f1215c4838961d209a16dc61280a3047e22542a6803b011258d431e863b0c7e3d7c0f38125148232440a78c79113211444309039009611927c4c8150ada5972619c8150c7218ec2b98622911341e4444907118663f84b1390690aa6587482696651f121a5c01c96152cd712ac226561580721a5cb1390690e7e18e431d8923123e233c4d482850ed20ca43f9961520495996b1390690e7e587482680890c7218ec35184ab00761a542a9844d1246247c44689a90ed21fcc31381d50ff20c5405c4fe18ade30ceb348f5f2cca3f8461956698146599e31c8239047e18ec312961904215996b0e84ab20993f8631c863b03aa0794314881b2049222683c961d209a0224256803b1fc2599c7af81e70172222444e9664accf00ec7f0961d209a12b483c80890d2a1564b278923111a233c05c81eb204a588c1428f889fc30c5483c863d0c76599cb349069026a152c33987f91fc159a683c85590d2a593c48c895d124a) (q (ReplayFast.packedGroup 6 0x12142418dce95cf18eca988f4f0d2609ac05a891915ce2662756cad11e75323e34982d12b092b4637d8ad095cf1bb43798f3b15a30ce43874a419246233cb21828293d318ec31f80970949278631e863b0e7e1d047ab96171e85271e10586390c7615bc3124951848a08e408c494580163c3245fc00b2a323c32456c5632c491d862b396248ddf25149cc466b8e7e1d9a2dfc05113d1002eb0e800a81f7145c7a9400b801616fc07d4645865257ea2dfc56f186631e22dec13302cd16ee01c8693064a0b44140457d8a2e410205cc44d138e02e22bdc479268514a6357805105960a6a262c693260112f63498280892b11e4ab744938f122672244c6fb062111662b4962688a71abc35681e39eca4f747ba417b8e9e15ccad841798aa6277a093c1ab29b503ee0058f4f024e03ea095c8bf0215049e0519667090e15847ab803b0d2212ac23784491232218c04480b50c763b1402995e508b6382c568852a81f7002cb3484871e96015c348863f0c7a4f7479c854d01f63b1402895752cba03fc7a940fb858a3cfa02bc4791d89002e05184870c7a08e411f862f0c7e14a40058f5b1e9e3ab41098f63011212b4347803b0ab2593c48c892312364af44928881111a219c05a8057092a19ac37786f1024e3d2c9ee8f391d8a014423c80fb059621849cc807f053a05e43d187a70f4a22b40d041279ec63d6c2ac868f0076593c48c8925095a02240518239047e084c02b84950de21bbc3358669092218f431d846f097a04ac71285590d1e00ecb27891908a6049c430412b9ec63d6c2ac84ad0c76148c2ba8e46824f05ec2ac868f0076593c48f898513523ab431e862f0c763d5c21f93491e8604a409387870ecd049e2c0897312da22f44cf81e30c8a183a02bc0b50ab21a3c01d964f123e26a448c88631d5a18f4317863b0b6e16f47ab843f26923d0c138874129d61e8c3d289990dde12244d08971024e15f42c0846f00ae1162093c6390c7a18fc73a85ed191d02d631e863f0d5e1ab479c93dd1e95002e5738529090e4174348803b0966002c05a904520a2153c39f844d123203dc4cc826b04de3de4ae68fb081ef18f431f86af0d5a3e649ee902a816b12cc01d84870d22417431e862f0c7e02240958eb920da02d42ac847913be03dc48c89231236218c95e8925110222344338495092603ec2de81dd024e40c49ee8f9b0d5e0144af0829b299a1b7436d87890e3e05d43d285be824f1ab402984bb024e116a0eec2dd1fb104ae259803b0a9e562449a844c816b4174775400b95ce14a4243905d0cc6002c822906d01121bbc3788eeb20ba02d407e8fd8824f1b7403f87a30f4a550ca5b40b58966156407b803b0d221134491888d01f611e448d88671d7218bc05a81eb03ba407cb118f8105ae59bcaba87a30f4a013c9b740f788f200ec348844d1246223402680f72aea02dc16b82df05960c547c0900925823e6a005c6690cc62b9c29484b30076121c348862f0a9e113448c892312ba22347e08eb720a23b8c23c84c52b6614b4299800b0012049c0958f2d0e4215ec7cc85bb01f6190c07b9575016e0b5c16f83151ef24b04801464392a2130207dc4b30076078c07d80b48b77028c122823909ca03fc08a8b988af711e448c92bd096600ec16595e105362904ab780e128fd131623c8eb7096600ec348854f089a246c4338919257a218c331863d0c5e18fc3ed85bb098a579481593dd1f32014416595e10536533436e95750db61e2438f81750f4a03dc07d936e898b11e475b84b30c5e278439085bb0fb612cc01d86910a9e113448f89a91246223448c895d10c619a42f587610f461e944ce89a11316253cb2b84c50c8615ecb045657843e0374b2b864e8c87253c11886430981278631c8e0c915b22b44f056098cd2198cb04452b8a56114c4305657896600ec2f684f701693f065738529096600ec24386910a9e113437996571f8257347c68ef71246233c01d966d85ae2652b2bc66915ce153c259803b090e1a44226891912ba16dc2998009123e26a4b3696570ecd59be348847905ae1b72b2bc691089a248c44087a72cae064c0d58ed908f20b5c03f566d95ce12cc24385b70de618ecb3684791c1559b676795cd1d9129060f180fb148202d22dfc5bf0b7a4dbaaffc63d0c7e3e9c9ee903c95cf2b9cabbd05d20c92b9e824852915ce121c83a803b09561a3c2a6844d123e26a439f95770a522b9c824848720ea00ec255868f0a9a113448d88670c7218f4aff87a7201a06ac2d8565d8c7218fcaba964d81ea1472affc4872bfe41c434786dd1dde0b747ee55ff88f23bba573cae7005e3bba573d0752c4e419439f84870d1e412404495ff0aa612ac31e863b0c7e39147238e37089a14ac2448ae7123131e641b884118f2189ab23c3251fb957fe135826f1f0a3eecae6c6a306661fe2838c63d0c7e1abc35690699f3e4f7481a4529890e41c4612964d2b9a14a2729c04b0c7a18fc2324ae7924a41a42494529895600ec24386912c4a4194044863d0c7618fc7298e451c8e38dc573844d0a5214ac244891920d321844cc804b08a641a2729c4ab0146589483282450c7208e431d863f1ca6149472c8e3b2bfe396a729c2450c7218f411c863f1ca238e472995ff89ea4f9482c55cdac9a20f4aff965d2c8d17ce31c863b0be65732b2ed6250076) (ReplayFast.packedGroup 6 0x79c75a93851e190376363845303c622fc06e8ecd13be246c4338479133e02d431c863d1eae16b47b1c7a127320b747e54f579d9a11e4363845303c622fc6369570933f114c0f186c7117e267caff86a51ec63b344ef891b10ce3e3c3bf867b1ead3e3e7668479016a1e843e2939905be3cb27b1ce150aaa41024cfce1520821b1c22981e3117e155c31f863d27ba3b344cf82dd1f1d385631e863b2869267e31c863d133e269e3d085a8933f3b3405a899f0dba3d8c4d341e38c7a18fc0f14c258f424eda229c453184a57fc70a90411d9a00cc16b86930c7218f436385ab18f2064c02b8c6d0aae540a229cecd00661a4c229854d1d9a23347b1c92113bd309676682d70d8e309402b8f6304f615c452082f5199930960a18fe70a9a30927f3cecd05ae31b4a998f2d0f8a18e431e90031d9a0b5c63680332a15385670a88ad2bfd385631e863b087e4d243338fe70abe3b3416b9541119626a401987410d2618e431e87671c2a41b63d09003832616c27f3c6c720ba015a7cac13302dd3d8e363800b1e1a015c31c863d0c7618fc2a6962720823d8c9ee854f200640d27b1c6c700ae1534b13904100163c3431c863b0a9e400c7cf4f478e8e0e0c29894bd0f1653a2636c125024631b482087590ccd3ad631e863f1f2933f616b86932a660024aad4c8f8c7218fc28c43ed87da4be2636c63d0c760474092854b2081240e1048c6c8d9f18f431d873f0e8241049a486668d9b1b643b346ab87464aa2354cd0909de33f21f5c69305a2323c1f582828ccf18f431f8f4688a70b5c14140b58d5a1abc36780b50a9a03762af85552bfe589482040b58d9e00fc35686af016a0eec75886ab0cba199433386a70c7a18bc31f86a92bfe1f1475a844b1232248c4ae88a108a64f749ab804b1d9a240c7c896552082049429985312786055443081b902ee160c0cc8f6301ba5852229c6cf007e197405a86ad0d5e1aa4aff87c51d6a112c49188cf123223cc1dd86ab0cca1a9c7cb906d1d9a240c7f3874f072202a400d86cd05660a0c1718452920700fc225891912ba23cc31c863d02464f0c1c18193032a0e7c2d689030ac625c482085830a6141b61cb83a31fce048c1c14eb58d5a1abc4cf46a98d5a1abc354899f88f23b32354c6cf007e1b2c22986ad0d5e02d435586a90cba1994353863d0c7e4fbc3d286cd133e118c7cb499f807e112c48f89a90ed24fbc1dd8eb10c7a18bc31f93dd05c63ad44cf88ff20da3f9c1cd83a3198541b601f844b123223cc091838329564f0a75ac2e30c761f5c6674eb18c7a18fc75a93dd1d611b2e32e86650d951b3e35686af016a197433286c7117e015c229905d1482010482095ff0aa61b2e36593ef08961b34a3646cb8cba199436586cf29e5303e41e88370c7218eca7b8c11181e20742f6820917a93e5680a93dd1f29400e10586249e8f3f9c9ee8f90816b1abc3568f2d0c7218f405a96551d9a3d1c0a193bb2082049480150418c7a18fc7cd93dd20613d1e82086af0d5a3cb476682df016a197436388bf00ae114c7a392a70066064c1cb82831196242c1e386cb01ed410635786ad1e5a20dc42086c72aba57fa812c6390c7a050c9dd85b09f830b541414f638c7218fc6e68dd10ada17b483840b59ec64eec05a86ad0d5e3cb47e08fe7024618e431e8ecd200716ac32e854d2b3d3f063538f569ec7090c42083b50d5e1ab4796865d0d4e1b1c0a188bf08a60b547a381931d9a00cc14188cd10fe3d5c7cb847900fe012c17a82b29eaf18f431f84629d9b18f431f8edf27ba3b327a3c6390c7a3d1c2b885aa9e8f1b1c41b86390c7a21048124f2d8c7a18fc7ff93dd1f253c3631e863f2c51251619c835f2925226602b81330016210c122894507464aa49b3867b035622641f6835d056a003c0b382091e19226602b83a326ce002c41e823f080e3c341d192a90d020ce444c494580ae06ac4a24eb9a57a21da4a2c057026603dc41e8837047e3ae44a2804302ce082c104881d1e5a0ce420383931e871a04339870a9e5b015c4a280f71e5a04cc41e8837047e010c0b3820b0412101c40e83931e771a0433987129e5b002ca498f0c9d5b0104aa84899812a0c441f6962c88a718f431f845281ef015c45f800b090e20f411f863b113203dc7c08eff2a6230cc7bc8f850d2212a42a784451232257483c8f6b209a1d3c9538ead1e5a3cec1a094769e7720f411c823f2926101c996937a9e7302541874f2da54e0e8c75cc843048a0d7a756c0570e9e20dc11c84350d42205caac4dcf84124a5a520c7c514812b9e16882d71da52786440892e81ef27843d080570016121c31d8f0d2a6203dc16882d518663f7431d95310f8a226431d9009200615c42a784a92bf903de020869305062334463892110ce112436e80f7186612a48384ad180a2533a520c1ab148127864f08056948315c49db49e18c7218f42b885a8913315acb134057917e002c2438efb1e6a015c4f0869300ae010444c8923119e1a845688f3b122e3cfa44cc63b2a623d3c224844b0952153444c8f5a93c33d8c0058efb090e22fc79a8693008227843398ae71482112a573c54d0aa64ed47ab49e19e6a01047b189e10c7654c47a7869304d602d431e8ae70892112c254854d0aa63d6c7ab9619087e4d242a28f471e86047424288c307c23ab2242c63b0c7e))) (q (ReplayFast.packedGroup 6 0xb6c16f8ed2817719b405d82b70e861f14b1693790d8e290402b803f00aa11bc34880dd0896248c45081dd024a269c1f687db05a23c24a868fdc8fb73da416e8ec887db0fb44218245048621043528c0f051a003c197842106ba4e0c33d913087db1d3c1d18391071e006c1f64743933e02ee4d3805508de1a4436380bb00821d0c788800b01ba112c49188cf0b763f123a1c0bb0082015423786910d8e290402b845b81ba554205dc9a700aa11bc348866d0d8e02ec77f8f11117e0b8c06e803f1d82112c48c89231236218c4408867186902ee0ee80550d8e002c06e80bb08b63b622e0c1e502a9116e23780b50d221b1c00580370896246c43386dd0db6213c3d08923110224644ae892510c604940a1875d00a65794ac393bb08b655d438e93b72946036c2b689c903c6253c75884c08177015423780b50d221b1c005803701ba112c48d88670dba1b6c4278923110224644ae886303ba04943ae862f01763abc76480532bca557c22d95750e3a06540cc85792946036c4e189cb117a26742e087430a6502ee02a846f016a1a44363800b006e0374225891b10ce1b7436d884f12462234440891912ba249443181dd024a050c4d3875d0cda18e411c823f0c7e1a94171828d062a30d475587db14ae15b4777821303ce12cc7588c49189602ec38e84f52719295e427863d0c5e18fc67c8cff0e3a15e475e94a28fb725743a185330b721f6c77789990ada295a61ac0b50dba1b6c427875d0c72014caaf958708b60664a5189c91326193c66841dd934e01542378691115a1d7405a86c71e4a002c01b80dd08962464491891b10c622044338c3503ba1b7436d884f1dd6014caaf845b296e528c4b489c283bb22b40ee8eea986b1b1c005803700aa11bc34880dd0896248c4408c3505be3baa61ac0372a9e3baa612c51720a9269e02a89a7184a00fc06e88ad186a3bac23786910896246c433892311022464431805305ba561cb2e9054986b22b47ec4c2588de1b1c07b49a780aa11bc36380f700aa11bca8c89a7184a3e247c24c258c7654c475a8f78934f5464573803f00aa11bc34880dd0896246c4338923119e228448c895d016a1b743d0863b2a6204940aa828303aa3de461a8f85134e16dca92937a981f1a94171829093d3214471a49a79f0a07a47b8499f9f8a0b7476c489984164b7a336c0550d8e267c02b905d1f3619b444c846f01ed22662a98fa68cdb1b1c4cf805700163c0c45f8f6520ba3e6c349826b00aa02d46128fa7134e1cfc0c98c0f08de19b49f7844b0f422464a6d895d13323e7c37689e91f32226483c8f90981f30947d386c7133e22fc7b28693181e0152612c6c7133e015c45f8f650d2601545208f9305aa11bc3369550934f1b1c4cf805700163c0c45f8f650d2601547d389a7181f3e4c16a87a72aa5269e0d58c0d035615bc6078f9e933f015406e899f0d2211bc9e189a71f4e30f406e805508de1b1c33686910896246c43382431082064c9db87a10f8a54047c983b7077a36524d3cc3d01ba015423786c70cda1a44225891f1352269c7cd899f0e7e4f0c3b38193184930f606e805508de1b1c33686910896247c4d489231142269c7cd8c6d1f3e15b47d3873f0c7230f2636c05508de269c7cd8c6d1d6b18ec2db84a91c153ac62db960f2b1131b6b0e8f98934f037402a86c70d2219b4237863d0c7610fc9a48f91133e18e44d385631f4e1d049e1906d27dd269e31e86390b5258949da87a11f4e1cf49f7499f8c7a18ec09281231f36585c7c8466d807e010445f8f648ccf09ac4e0935d13990fb61d1824507d9037633380dc890b13ac67d40dd81ba00f4349826b0a9a050c02a80b50c7218f431d863f0abe11bc9df8fa7087e4d242a293b51ff60474010801b0cf61cf434084a520a212141c1839705660adc4d39552890b23dc47a89210cda121422440dd8d8e199c06e855f1f1903762a681430c7a18ec06e855f277e3e9c171854529de4ed24bfc673052103762a6814301b9199e2aa854d00aa5894348803f12fe40240a18eeb2776199a4bfc54d2c4a156c83287c52a1d1b3e35295a88ccf4edc16f819b0f424b6a229c92d1199078e8068eef03b300c4aa740dd906e18e431e884127761f3c2d640558d22037433390410ac6199c820863f0c7a07649ee80dd0a9a3b344ef891f1352248c48c84790d8e114c0f188bf006201542b08f9e8ccf199c766845303c61b1c45f80dd0a9a277c49188a10c7e18f40ec93dd0d4a1534636803102aa15b44cf8f9e8ccf148c0ec843b01ba153476689df123e26a449188a10d8e114c0f188bf0062050c31c863b2bfe15d4367897e83b303742a68ecd13be247c4d48923123211e4363845303c622fc63680311d6a015481a85612082076433393c31f2e03742a68ecd13be246c43384790d8e114c0f188bf016a064c0cd8f2d05c60e8c7b183dc83b3277c48c895d11e611e4acf93c3032a3d1a02ad5ff114223cc2a68c6d02863ac431e862f0c7617942ba843f0a464d24367866704e226249f793c30ed20e0c0ec81e100aa1814b154eb59f2e03742a68ecd13be246c433892311422464363845303c622fc01880b50d4a158c820856d1f1e40d475a819b1e5a0b8c14880111e1a064c1ee83a30ccd3c364ae863b0c7e09c43a39079133240ac37684a49d6b31b40a7899f83d2) (q (ReplayFast.packedGroup 6 0x4d6e2af83990e824d6ab2ed65d21ca0b1485a565d85ba0b0c901509f85b20b0484f4c9d812632725bfc371198d2d465bf837306ce0dc45a85657ac9e33a41b18d88ac9f0d9c1b88cbaac8711cc88c5603ac065432ae6c0630561562684f82c5215d1aa63548ce8a68f4d1c04152e380be573290bc78925c6485a95ac05129d1234607595888e8b1abc29488d10db504a61dd88350e2e02a45578de71ba60e841e5863104aa214406d8c131b364ad43279643085205d43c4898f131623fc438899d29560e7409486f10e89590e0548de71ba6214412a84f709864da432750f3a1e611bc8824cbf83a2071c2124b7f997e2d841b18b7e997f0d941b78cbeac6f01842c68468ac573ac4674836f174958a65c783651aed589eb148b61174a0d8cb138b7eac530d941b78cbf19d2589e396851f08ce3ac2a39c03128e558663968516a6ab14549aa56178a363ac2b0ac2670a2d584e3c4817526dd583e428960984a6193ab01c2b5001e017cad88e34abfb21cc1f64c9d83f603225b2cc9d06d60dd45b24bef97de0dac5ef55fbabfa0dac68895fb1a3157f66508caf2bf705d425f55f5993e343e1b58d0eaab319c43379558abc358dc5b955cd87520aca97bc10f0ce219bc421847123d61334adf84630e5e52e42c692f714ad32765a7836d193956fe26695b780c6119aad8c09303f60342ad7c59d08c556a6652837516d550be029957492631144a17858312d224c2aa9cca92b523292499c9330c9d4d5613386710cde4d54aa95595820a5652ad5c3f3062156a62288cacab3f2144896559396520dd45ef47458e8a1ac41f288c2ab1b08340b55589812a0d62ac3d4030c9d56162288582aae710641c9532ba6562de2ab7c843041255769668166aa1b5434aadc2410225556699a9553823203a439753a5a74a01f2aa8c2650871553e396851caa871f749d355419a1e0db45b35533841e033a896d12d0c9d549614f83b6967b0dd459e550d8ce219bca4081131c6a039c397550b8ada16caa81c7890f5953de0928860a9d300d4a7454efa6d610dc1328520a9d301f49a39342a9cf4f2432754c7909e531aa67c7892b7d531e3c494c18e661eb4a5ec9c5135d52e60738358a96726444d88732a92f1f343745493996232cc3698ca4a9130d4c39754878416572aa40c233047a044aa3fd36b0a3951de01a847928e701442948eb900f951b612c8210a8cb132499754358e82048c1c25427ac261122a0bc04705154fc612c8112a7df048c22d53c180a22464491891b257a220443395aaa77f0db436d539986d634f2060c275018130be2ab8c2ea71b1d1cadb53838d22567a456c8ad2ae51e0ea6e878286074e5418153818c6a51fa9bcc253270137a60778de8a6bb0db4a3953498d1e5632365c0410d954c061639592a5d700e4afa52c185be54ca95ac4f7271923a638f88e8a54b1a44aa95279849e52e290bc2512911103e28294868697103c1a5457f8a1215fa786c6b31e193c0e2848f029443093c5104c3584aa30d25eec69917b9481e01e8282a1e300ecb3543ed8d220fb2877c0372c0541c601d964ea0bb03849525051837e51927fdc27327e1192e318864a9fcf21444f14f918d323e42262c033098917ce30385f29f8b0b2caf04fc18822531a7d3c56529fd3e8e12e94969f37093ca0b49cd84de27324e0c26b13813e6619c94929f2f15aca734f938c764ad2336c66d1f453e4602084489f1f0c8c18b92168af71a442bd4f89a3c20b3416d90ae9ef317242514f71a59a05ba7b4c69100823f027b2c6b30d6a21127b1c2bb2b5d3d5e12d94c09e4b1864792439d8f120e727a3c2eb0d3e0bca796c09501220d72792c5371e491ffe42987ff284d3c960e385de9e2319f433a86e08a8301842324189803606242a04f0d8dea1a6c3454bcd8d76119a5dcc05d048d2eae5dc8bab176613cc71e4bab8a1213bc5d54bb5979a142428384fb17692f367868bcd09fa2eca786c50b09fe3982781c5030a1a383a75ac2d905be52ca758ceb108ee3ad2766c6af05353ad623c847124f13ac675890f908de43ba758c47508da43c2757c47908e2481a755c753072538d631f80e9048d28862f69410943f287c510868a9bab260c4b04cff8e0a028430d84a298db10849b14c498e4a1a2a61ec65b046608dc2f0883b11b530d61b680d90a1a52049af4c2d81b613e438e84c2981f027c2e884a297bb0104b314a57812a0c42520c63b1ba9269e42e8bdc933f096c21a47db849e07c23a1c851294517061718f1a88b71d041c143ed88de4fea0f1c6390c7a18ec6418c950bd2325a0eec5eb185903de19c80cc81bb00f4975828281770154363869108de269c0ee80bb03c603dc16a83ed1ee23bfc005803703ca037409293c087db0b7c02a846f0d221b1c45f80dd007e04941f640f783c602ec0ee89a700aa11bc34886c701ee22fc06e803f024a1d0c1f6c44b1246228476d85c11d8103de0f181dd134e015423786c701ee0154237869101ba00fc092844b1246228446782831ee2170477f41e38176269c1f681e308b6015423786c701ee1d0e01a805508de1a4406e95792a9d116e02a846f0d221b1c7608ec9001600dc22d41e387da02ec1dd81dd134e01542378691016a1b1c45f80dd007e049422589231236228444088672a9e1b7476087a126f254340f143ed8176) (ReplayFast.packedGroup 6 0x1cbc45883cd17e132e6a0783bb0e2e2d94ac988230e5a269cb498aaf0b3a1b4cb6595e097eb206c6e44bd381be20d438b96812aa20eec5e9837106ce2fd44d383cd2d62593c65c8cbd19822fde2838b7697eb5ac45f04bd3906a5a0413284372aa20eec06f869b0e2e062c9b2881b17a6269c1e696b12c9e5a945fa836b1a3a2ddc6884bf599662ddc6504bd397e62f7c5fb8bf517de2f4c36b85070c061cb428b929091a32344a384cd998d6052c6eb4ca3989a052c6944c2da8e6561a5e8d3d30c992dfe0ba817719b12df61b3837316f50bb61e5829f05d92d8e41a883f16c30f3c3e74b5b96b60dcc6544aafa6560dc45b143e9a67250421b7c0532a1204a64f0807c81bf0fa406f8d2f2c52037c094936b0e5a2dfa0a4cd0b06de2f42094c6a30d36052417a83e901be34bcb1481490d360fa406f86a12c2e1a34396929d02522e3a4b9c3cb05e907b68ad87a722b9052606f83e90d461a6c3378b650e5a147c94e96c1196233a45b096272c565acc039800f003203bcb3c9675064a4ac496b908c81bf0fa46db83e9106a55441dd8265086e1a8434d8b7d2c2e0f2c61686710cde4d54397818b084634bc20c80f5056e0d141bc88eb081602a46cd8aaf1ba6371c6358da7085205d431b80b1049606dc0f68149028a052c06f8dd7117a16544b996bd1bbd30b634d88352aa21a8cb44872d2c060bba5bec3e91b6e0fa46698835185a19c433793550e5e554445883cf16fa0fa434d931728ca02a4b638dc6985b0fa4b588b3d1a5d2df61329558967b334c1b1c3631aed0fa65be83e916ca1cb459e936b16ff55bc0c54b778da6531a59ec3e916fa208c5b2872d0d461a6c337851f253a3ac4b5996c1089e59e4b3a846706aa003c00c92b1167a4b5c12589ab064a32bc6548b4f10a6193c9b48c2c9357423423c915a904756a41b88b7687d32df4338866f106a55441f483cf104622c49aa872e916320d413284372aa219c433780e70316108c20c950d2d16295c00792f92971208e5be88232d62593a411cb7d10460dc41b396b1196d208e41a83e92aa20f3c132843708162df4b58818b0846106445896a5104522c603b8ca1195e329c6208ca302ea214c4584823879e0eecb4895fb06d6214c68c43e98152064c5be88352aa21e841ee8b7d07d22dfc69143e9ada220d413284372cfa062c40d8dc909ca1064aa8884f08160eec5be86a30d3619c433787170da65304399882313562434a8692f714ae52e497181b12d0e0dc418b83e919895a1e41a8265086e062c20c86712a1a295c40d8dc928ca554434d96872d8e3492b68d67d2d631cb4b44567d8ce219bc39793552cf9593eb278ca506d6344ab3ec6710cde1cbc3d0819301d220d4132843710865434aac84cd0316108c20c85b10b66063ca538537048e04e404981d2ac2f20d441f83d70f9d55be40d967ca96f4bf46e454a58a0e5ac29fac175109e5274a52873111562724a814d97a6ca062a5bec6a30d360bd41eb80a91b2e2df46d88d2296fb365c351869b05de0a5417a83cb13c6347c1b3837316fa1cb41508bcd2c2d36c61b98b849b2f1a8c34d82ef052a0bd41eb83cb0776064c350883504ca580ca869559086e1cb41ab818b103655bc28b96d10b2a15d429180a91b2e36c46c894b727ea52aa6cbc4e50e2e278c36994c10f0e365ab68c0a9106a099421b950d03161064211840b01465b446308daf029636846c881b702ea07b2b68c9e31b2611046ca52f7a5ee5432472c8e509855b3e0bb96bd26074c0c0d156cd8882165465556cb8f0e5302b64c1430ae95af60bb96bcad8f1b6403b90f70ca212a488056c1ad820b7416890aaad8b05d41ce486580fa21e443256c38bc2176c0e593a8ad8347bc16790f8ad7f2144b5d56bd88a21e1c2c156bb84a652b2b5cc8530c9d5ade429864683db092c0f681a0a983213ca6056b58c261782115c22b0985278e36989e2ad6742ac23c91eea5ef4bdc85756b18da65aa2b57c04108995ab69668190acdb00cc239805300fa21e4463966caadf010cab749159b5624546d943f987f2091ab01c6710cde1cbc41a8265086e0f2cb0156ab8f120f043d656a990a652cc32756a78276091ab52c5071a595286a5085b2ad4720d4aa856a180661314239805326115a7e0c783b6a25742048958473225d5a769b2877cad3715bcac65699a81e1482b4bc3d70151278e42789e2ad2b11e45b5568f80820a0aad0d5a11189224e020968e820f224c08356118d625842b49c50b09e22dba1cfc8fb073d5a46657885307760f3c1ec95fb17bd5856089961502355a3ea6f8f90ad1b00e4aa4951505015a261329688a81306e46ce9408ad170344ad8809525c652e2b44c5172ab15a1e07a868d0cde0d14a5c837725c623b4ad888c7005a0a02b3dc03d0501346eb3d8d1aad0b16745b953df815a329a436c1b510d94b8e41d8843106a20fc97193dead07346cb3d96819a360dc41ba8b669a37346c669567f91fe0e72b3ec51b1b9159ee697836f171d346e64f837316a52dde652837316ad2cf65bb837116792dde59d837318812d965a88b6519622ddc1b48d1aacf319bcb3a86710cde1cbcb3bc46701de0d62b3ad5cd00c61cb45e65673acd20dccb3156718aee16c2b35c5b30b6215842c9566981522cb41e08b8096c72d8c1b98d0aacc702a46cd83c11825))))) (q (q (q (ReplayFast.packedGroup 6 0x35b247dcb3f01522e0c5c98b8d0e773f049898348869f182439d434990924d2a033d5e128e2019c205841508420d3c05496d10692366c1b68d6a869323ec6358d771b4e37bc0db8349115e5b1c6e348fb87820db45bb434f965a2e045c780a92cd22cfc4278b9316f62e0c1a489c32a061b4c5c2434991f62434a558347096901be95684b480cf4dac41a8b3306925b4c1a496d1069202a40378f03106a10dc119947110760ccc2038255167a262c31880671b3631ac6bb8da7085205d406c92f6869357845c695e12db65784a38806f01522cb441a84370466092441d8b7b0666101c59e898b085621443188b81167e2e0c0ba8349295901be59b96d3166e51c403783432bf620d421b824901520bdcaf087171e0621445cb8bfd294a52fc600898b01b24ceca3a834e972f4f24b6b94a51b352cdeaf08b8d2bc25b6cafd8835086e092405495e10e2e2e5c59b94a517f92e5eb6b8b85294a2e5a53bc5ef12ed21b637a870a80df20d4a3895fb2daa51c419f83cb106a51c47ab95fb2bc201ba07cc255167901bea97960280cf095459e898f138a23fc4c588510c620db453b8c591ad610a40ba93f52d765b14a81958701f2019c0378529024621c443688d8adb72e3c2808b86adb31c2434556d790a251d4b5d56d588660cec17a4107820e1932b69cd7506da379ab68cbf906da304ab65d59d24395b1e30594d8aa6f08cc32d406588c201929e4cd6f06da4f22610d53700fd2ff65988c2106da2ff2b58c0150046032a7f3c7311fcd54be007952ea7934f246fb56a7842e15bc1085585ab0a2b54b52c4fb15c92fae41d883f17d55a4e2379582a2ab12a42599154ad230d049b5568b8aea16ca086c60502195a26350870aad0f210c09b96a69267099c0748515022d11f6499847cad0304d40b455e18dea51c441a929904ca0cf41a094812ab638d4af0567f8e9e0e42b3ec0e909b959e6029967380664c2ab27c6ff062558e671a8516a0bb1a7482e562b84b2031c08956278d76118aaadc2352ab5580eaac82eea5c308d497055e18e5e578435e82eeabf71a6c82e55e19076210c41a8f6520ba19c4397558589de13a456955599076210c41a9558a4ff1bf4250494b8da64404238927e89871144261894b128e25b44c596392b0956fe0498091048d56f69b280ce87df04ec1f7838c8b070174233422b8f0e11441158582ab53206c9b155938dfe0c3aab7c09d048d55669d982b4aa8707d406840d584660352a86c04301a2531e01081689f1f3e3c8f3831923914ab6956941c944318c4aa18a20a74f4e9c32754c18c0217ac6e152ed8bda06e49765473878235aa1f4c60507d249e25bbc7171ad635c45bb8d6ea8e3037c6ef54118296318aa01c4f109fa36f29e9c14b199934463968d10a79352745c780731b6d29c61298b3d131e27144288175295a29c4a4e50b986a610226e6c95d10ed2abe426860525d920961e0882482932abc0a4498d902e1e023edd0b9059e4702284c6bb2b7d08962ff814b04a201cc28486491b9a263411287daa6d32054389535584ea09cc1755339868e345299bc67b0d021cba4bbc63720a21f744bb532b82ea1e245aa434986924bde0db8870a5c7073418748bbacfe22ea970c241023120961298b3d2792214441252dd846610da45cc60911714b5e0c285a8a4ef052c5aa4b7789fa2dda90ec04302cd470e37a870c93bb09d413c83b292ef25dc4ee5167a32a19448c8505d8d661b827c4ccaf06d634626efc6f50e1d31263948c488b87170c2604dd38776503a6e6c5ff0296192468ed401033d346e00b802501a130b613494b08f171e2cb5e4b91808605a2538cc2d2a05283e1e58b91053e4b72412d6bb104a540a506ca0d141e1a2a537ca6f14e21a2a688c5172669342e23891ea8f171e1c4b495bc89e713cc06d878a99831b4c36c8cb0997309dc13a94b8989f20643be4c038e4e2ffe06f870e97f74cac6b44bf79f120b648f04befa1da11e493b4bed81320c3a4a4d051129241725f5c5e30476164a3edd3370fb50386070878b82fa1e2a45cc7fb03e322e40f84be59b7e139c6e648e58ebe3332086c10d28391e2e228878b11c92f4e2d88bd30b652f8616882b9217512fe42684be81bb049406e4bd38a6e529a5c4c2dd05860b3c8e14b638c3650e25adcb87171213a45c64b55a5c21eaa59ec8510c9d2ce60568c4e96670eec2194b2fa8061922595c479243922c60c783b890470b3c8b340df906a208c06f83a116562cbc59e883504c210e41e683a111612cbe4118d2e9657208c41a80df0742346a06fc0df1046304a593cbef06e20d9c5f048238d361a84411961701522c9c41a8b2b04ca10dc0c5881b1b921394411955107960eec1d080df0e2e30245bb8c04964f20d45958823164e0d9c350869b2c2e0e8406f8b2f2d62300a597c823106a2cacaa883cb07762c9c1b383a101be1c5cb588bfd17fe2fdc5fd4b2b964e0dcc1b386a10d36208cb0b88350742037c351871716722cc4595872d05da2cccb398cc1165d2c9e41a88230742037c5f8482381be1a6c35086710cde1c5c5e9940f077632e41b8837310464d5439788b1079a2d8c5f38be517da13f436994c10f0e11045f5859517d1208ea0783bb0e2e2d9459388230e5a269c1e68b5b155e2d54660c4f116ed32e65e9940f01be19c43378cb926aa) (ReplayFast.packedGroup 6 0x12c425784a71e5e5d1e839904f067e082ca1e5745820a3f8aba1cfe30d3211dc15e8051020a56542df94e90a9a0c5419284af1e5e521c83957418e8e0e0ab9fc8590865571619994909c0b1a64ae24b9b805e01f245dc03301a2032c18a80f52615125635780511232125495e9452823f048408f812311752d6e5ad8b9b1c1a13dc702573d8c263722b9dc793108957be05095eeae5f018cb9757398f221f3aaddc0132b754a6e94d82b4ae6f1a0c33a8712ae6b42a45b380b1167d42a605680af18992ce60578b389a1742a423c8d0aae672d4c0398be2ae6330240388b84ae5f1b0c23350a9a15e11bc854572d80ee01d4596542d87ea50b2b95c753071d5ca66dd97231b5d53d634b94f4ae4f2af4b918aa6ae4b0d6c1ae80ef05655c8e3af80a88eab02bc59f47518eaa1d4442257218f2a21143aa8592a3e715642a991f2ae3f03ac1ae571d9f222474287571b88e236aab8cc2e902e15c5e35c82b2a8471f34a11491d92ae24723a4c74b0e922112b8ac2e727895c4e3528780ae231b4c4b688290f591e363c7878d0d155b6638396d8ae1f102c9b5538f84ce4e3ab86c85d2aa1510e12894428107214c12a850d0c9d02060418001010134066808ce2ac4f118cb13970b8d7e2112b83cf650dc15c06b8086e8a97b217c7ab531397b60d7c3969626936b1b4c66949af84ea0d823d4c6d30e3e52f43d4496d909e4c4a39cc71d109e1b4c39c89af136a25b4b835709830606ba974c03d05064ba40a6549584ea19fc33b827329295c1e4a7822aae0b1d342a15703a47e156c8be570185d61ae437056ff8cf61b82b7ed0cd2dcb1adc3704a6794ce29a4015524d8cf6160a8c0d6e5249a157c8c054bda97a1ce2279c71d09e5340e23c90d29a03340c3698d00a48f491c2aa9182a48b49142aa9180adf7107c94c56f98dee1c3299dc84f0a0e4cea05dc0bb090d055e34c8555024a54120a8c157000a0542b7bc6b70dc91ede34d86790dee1edc37156f585ce525ab20c853049e5902359c6b32af55bceaf5946d0c595bc60f381eb22f55b162af82e0a91344f418f9210a60300c4980440f86da103a1a5c36706954bbe2f392ee8dff1bfca4455e1841657828e0c85723815ad63f196b4ad3f0f04b62531b8e464c6a0c4c79503112d8e3f18b62ab9b1e74b4f548f8d865732a32c6fd28c9107620e948e8c8718dc32148c384e2230ab06c69b2c19489e2379226aceb1af4b3a56ef899a2f32951c2670cb534761298d1c9a8335046a384f51a91398637e849c9c7f33a4673850119bd139e73092a309ce13bc71f56ed85c24752b75c69b0e1d398695184e71cc13a0e27e8d0889cf4a8c27d84e71d055ba630696e793062472b01c4a922a155fe2fb86031d1954ae04f85d503a5492634c80412afd45fe020952a99db1a5401f855f27da1daa354d60322fe4922242c6a919da140424256e58ab615648c2487590a621d4b5b56e381ce044aa09c6bd055d1926429864897132e24a09563982365204aad9638a967214ca59864cadc312ac44954898d7a5222915d0c924560b2c8fc4ced99e213d46764b2f84a62cbab6fc5590899422e845846f211d5b7623c847125053a5636c86d71d291e2e369884f0f1554fe047953ea71b0f849c651e5895647929f0d3e12be556261a3947697c34adc9e74b8997122f84ac442e191121a6402082e0a3eb1a548fa56db8f9a1b8a8c9d1990aa6464ab6bc2d321655b56092855527855b46444946b1f215b1e2a99360857f0afc16a82bb21750afe15f90e4a4070b5c15e9202857f0afc85a56b98d5e0afc38c568d806a4d829a9c69926a551de1659476a4d3157c2aa9268abc3010c2b49680a827504c86a95e12145504eb46941323795a3616b82bd23fd50be86a82d52145474ea1791d2ac07157c92455c980265722af0c2d7057e42caa14c73f0ed14336a14847708da4332a14d42921a151be301824f28dd564e359869b0dc954bea5385b0aa3b547486884792481547623a847721a9539e97080d5023238d42c15235a46a435423790cca46b11e491a50c38b6616a40c2859295eb430c27d850715e9430e57884fd163925068618940a417438c23c9266a383187432d50c3a1860b2c16b91c0a18747bc15e920a96572cac862847521852cae23b8b2aa95b52b4875847521d152b623c847724e152961a99592a61300cc9848282851f134c1475347a68600d49a35475807e157c9b051fb80a601448fd5449810e0c7ca8e542988e248c240fc24f103d4fd62f68e46a5af4b5c0d753c9829630a29d3c14b04964cae1e0932a903f214c40f534b802a008c068481f8a02207a99dd6b90da658ea989c6d30e7146d62a991b4a5ef1a6444952e38b2616c2956c4ab17b90e6e3c4839aa2ff154c8bf514f9cc211047484735a8521cd26bdc471229d35b6429881e8c9321d43244d6b863e5a3262cd3cd25c64eb2600c5e10a9514e62d985390b612ff63ec81b703e307c43fe4b979f364c4c25a4b818f0e4e9a3a1c85129ce1d0a5bbc6fd09921272033c8350742019a59ed14701fa438a59bc48122a12cce98894a691f7016414e4067a8e220d47ab80668e7715bc2d94067abc251c441a883f00ce0f2c2198439281e10542108249046a0ed41be88fb0e7631641b68c6a8e7702a439d8def1bce369ca2483488e770db46bd96d30e76)) (q (ReplayFast.packedGroup 6 0x3f247eb85851c11247634786370c62129c48e833f067225642248919123624944aa971d0a1e1cc47d44959894e18dc3198631000601042488f67126e1cc44aa850e923b1a3c25387ed123a4d0c75f491d8c6e18c448d89550a1e1cc478347ed80765d4449a84488a271a3c3f68f19096200ec289891d0891254e2ac8bdc8a27144c7e647ed862a0cfc7bb8fcd0e6224a477045119ec21a3c048862f0a2212c425784a712a64c8c823870f0d021bdc37a86fb25fa405cba387ed12b2410c2a6855f10223d344228587275d2566340868f2e8e410c3f6854d0abe3d3410595e1275e167431647ed8d1e5d1c82187ed12b2112c48c856110c6151c22a858520511fb62058faf1fd21fb41f085611bf55d1ebaa8959808200fc7bb87f91e99254e9918f188a2302447b086370c6213940c589530a2203d438786ed0d021be4ba380cf27222562ba3c6330c6207bc5b18e5892b31a3c31b86331e32123c49b892511c224644ac49538d1e18dc319895312aa218c492891b08aa112497984450006154c248870f0d021be482190291f4e3d32289c6370c621cc40818512ae3b18dc319808f0de6125aac5c0f50a2550c633c870ea8331cfcba9895d13724d229c6c585206d409e2c2906292af161482149298c6e18c408297470989245e00d81688d9704cc0b6468d8c6e18c439882d10646144c4ab827e87d7010c9c640919ec25d2c04890270ce619c434684e50d4624a425884af094e3e0c8238f2700824cbcbaa9063122e3e9c7ac855f0d960fac7ed4917808240cc90684551f3224bc7dc88cf122e3f6a494c6a3204e1a348f9891910c6115449451f39f2211142ac8f8292531a8c81389291ee65c743988fc892531a3481386a3125250c48f98f7f2ea65064222543180825c74baa87311fad24a62c286351c110246ba58f61204e19cc3468091125212c401d975508922464431892508aa5d443518f7f1ee63ddc2e485850ac2150a494c0911ec2409c34689292eaa00d43518ec692533d84813974b0122256c33986710d1a18dc31986a31efe54a47bb84a70ac250c47b984551252218c49c89190922000c22454318c6a3e9c2c28f330abe39124adc6a31df9256622a92f3088a154cbab4091ae963d84813975b01210c761a090172a524072048c31d0e120c54ba484a70d1a0104baa86730ce218dc318888922fe2314466854d0abe218c4ac84552eae5d64105862d0caa024407a85130e62256a048c0430c5e032cace8091012650c40b4431d863a062a4add7611f990c76ba484a7008218dc318881b2ebe03d418e873105a2144cac5895a863b1a3402097550ce63f34bb18f231e2617242b495ef1df23c142af831d05c15d8e34680412eaa19c4bb0d5291fad5d7e34680412eaa19ccbaf8f192086033cadd861b0c421522bafc68d00825d5433986712ebe3c8c78985c90ad257bc77c8f05063a157c8bf575faa524c9c7c980ceae931394ba4971d01ea1cc4baf868d0082112449188cf062a2222bafc18b2eba033c783575d8c6618c430d81ef1cb15d6e346902700825d5433984b108925d2448c89230206249446786452ea23f34bad881b03160c544e08fd72b863cf2badc633203a172470557518c6e18ccba8574b9ec21a6cba557599e9a54a47aa57579e463be47d38f14ae97409c3468ef12eae41bc25785592e9604147ef57578d1a409c01a975520ce19ccbab85691eba157c2b093b8aeaf18dc31986310b92412c25393431232246c492895509221444044808f01ea3cac7de8339019e186c0c553b98c66386a2b4c5692771570e2b495c2aeab154c22594192ea718cc31a873f0a595d2e31b86310a22247422250278d36265623b84751de11b3636689949ff30804b404f61ae96409c7fc8f610c6618d401f84b1095e129c7979073209e1be4a94906b024a15542978963123e112c34c943daa323e2a22ac6370c6a1152813d027287a1a6c83b543dae9618c431b8ff91ec200fc813868d0892246c4aa943cae9f0b5490350279ff23d84ba5803f0c6e18cc318974f20e6156c223891f123626144aa860f0a2207540f381e901ea3cbca419026ae9f3fe47b0974b2e9e41ac319862f0c6a18c47058e0d1c12172c30986530b0e21b4422575181121242ba7c03f0aaa111cba6d4192e8537560f397431baa183aba2c1e70c1d5d0e3198635024a14baa1ec50f0e623f8a9a2c05308ad3fe631b8635268a3e2c34c8ef508ee3fe481d805308ae218c48c9343096212bc2538f2f20e6413c7f180430416025c16788ba9ff34d147c58ef508ee3fe4ba29748a71b0824a1e4ff9a68a3e2c77a97431f4a018c21d827500821a6425884af094e3cbc839904f0086082c04b9531287a00ac2e4831506820ce4099906b204e3efc9c68ff8ae9318dc3188f91123a1442ba3c51312af255c464571d8c6e18c4b8e53459dea4d1483b974705ba3f8a9a2d7491e5e011c19f9345056e5d1c77a574b88ee3bd2ba4cef5007612c402386370c6211dcba380ff056e14444ad888d05160c5419995491f7d5d1e023803508ee18dc31897452e9201f400380511f4a5d1c79784b10a22256c4aa888d123602dc2bd831520ee0b949a25747806a5d1423b974900fa01447d286370c625d1c2888955123615ec83b82e528195d1e02384af094e5d1aba4c0470c6e18c443d89570a22) (q (ReplayFast.packedGroup 6 0x176c2ee883b1b5130ee35b85928d930744364491d89be1a3631886371ba10c7626f802d0c6e18d43188dfb0d1a0c7473a8e6f1d0e194e29b86172c010c7632984df0c6224742cc859709ca024401684df0d1a37ec31885b329420c7446d84db047a10ec2ee8bbd0c2e2c8a18ec68d09be52842d98dfb005a0c74048862f0c6220d441d85db2e0e185c2878e628d1b137c016831d012218dc319862f0c6a18c42728e971cfa3a3496585990b2e38b461d8ea50d1a36e468388db106a20ec03397071fbd37ee26f86330c622f746f14db98c6218cc31b8e7d187b03a45e38c398a163a8a5eec4df0c6e18c46e884e5012200b426f86530c622f7446d84db01d210ec5de8be595be281427f8af097bb02443f9886c8a7b14f462446538c6a18c426f86531c4d2f0e27f8e508ca718d43188e9b09fa394226fc6350ca6137c2d08bc31c32391427e8e8a951b139454686351c56395c27e8ea0978b13f461c4bc389be3d842d38653005a18d45f28dc0951b215c813450f894e412a26fc653005a3d8431b8635151a2f743098611187a2f0c73591f30a1e137a5e1cbc31ec21d7c5e24bc38c6e18d473c8e290a1e13fc26f8bc2978b3d8431b86351c5639ec27f850f09be2f1261ece551cae1d7c7224bdd8c6618d47128e4f0c6a18cc5ee4a8d8ca618cc31a8a8d1bf52bb65ee8e4e951b00b42728a8d1b7230f2546ce770ca7194c2cd859d005a02442728a8d10ae39a474795fb15da409e30995372d692bb631b86330c5e2bbc71d8aed09b6162c22f87e110893a3e2ce8653151a39a418e8f610c664b4430985531c16419c236938c9cd300b47b08be5895e154c25884a70abe411c78c8f4d2bc2410a546c6530b363d845468b9f973e5c8c7344bbd89b6236c2c2845f047a1f9c2f14b9f8ebe372a546ca8d0882194a546cf610b361654b9449fd8b1621124accbeb09b5194e2ca802d012218dc319862f09ca216c32989fd1c22386c56b8ad90c26143c26d858b08be25624fec5951b7e165442d8653005a2f94048863309ca13f427f89fd0a1e184c74749fd8b2a18cc31784db09be10ec2c5845f177a27f44acc8450fcf1f9c3f5868a8a1f0244436402d89ca00b46e48955095e143a1f5c34107d5154634b85510fee50a2287c02d1ec21a542588f270a1e54647c180412eaa11dc776450f8df23d8434a802d173e02442729063204e143c819804308da1c3c7ac855f12b1143e37c932f2a6210f431885850a7e14f4906850f1f3209d45468fb91f3a0d1c7ed4b9f9d3200b442dc4e51b91126e2a686330c6a139474f85af10b6196c951825d088238945cf8c77093602b43038f2728ae3d6274fc5a71c5213f474f4e778c6e18d471c8e130c6a18dc27e8e76a5cb11b481b468d80ee1a32968c55920dd1a361e1868ca2ff1a54baa402d805a18cc31a8e9922fe37ee6fd8e4e9d3318d43188e991ca145fe01686370c6a18448bf92d11cd6110470952d18122184c24c870a978b2f143af8bc2a3e7386427f8bbaa2ff18d46e04e999c4e13f474d4dfb9c4a2f7627e8e98893b38b472c84fd1d4500b601686f917ba127404f84a297bb18c401686550c66378a346c82b044608b441092e48b9f20fc2698592893b12742c486f90c5e091c04d8f78893b00b437c8f610c6618bc2e7856f264e12745ee85531c8e12c470d846d0d1a3c525eec6330c5e3c8c34684b1205e11b4705468d8b1a135412345cf9ec200b437c85ce8ba318dc31986311cfa165473645cf8c6618c499384a30136173c7aa8f230abe12c472c85951c8d173e34a85532ea6258c48f85cf096200ec22645cf8d2a18bc77c803f048e5d542c6846d1e2900b637c831d1ec217242e785d10d2a1a3424d8bdd0b2a1954329859d0b3618546fd906723e60c74833843d012218bc7f4802d0e22091c26a84d70b265c84afb402d9ec21a5418e802d22fd37ee048862f2e0d2f7637c8dfb0c2e2f728f9cf5d007e45febaa8ff988ee3bc26fdc68d09363d84048831d0df2173c2e489290abe154c7aa9067087a18bc31884e51bf63c8c2588af10f2a1c2c408975d108a134c2c9818527d137ee317863100862bd46fd468d9ec2024437c85c90c6e18c4997868d09623c8c2a9870b0c2e184c7374fe9802a009c0b44e918022531a57acaf515bd37ee21e87950e22164c35b84d325a21b825eec0910e151e5635a87950d1525563188dc4925318c448ece491c3a13f4748468d8c6e18c471e85950c26166c71b8e430ebe3902289c5850ac217247bc86810a8514464c2860e8a1f312426d84e1012e03c401544458df21a2a18ec4751ec21a3c288891d0a26111425884af0a1e0cfc04b895512b2157c347891d0a260cfc04b89550df20c544949529063a5d647bf8fd70086082c06580f50d1924a67ed8f830e6224a47764959867e0c544ac917f1f05256619f86f9062a54a48bf8f7e92ab1a3c31b86310aa65d54ba9802d008200fc4af8f831ece3ccc4aa820b0e62562c065450f923a144c37c868f1e4e143c7919755006a3afa287c5c91ef20044010809b013e18bc2b093b90a8a157c2c48ef9048e06a47fc44459ec2247428986f912b200d4020803b088a0cfc75f44458d1e18dc3188f671dfa1cc42878955123611148f985532a523dfa4accf610d1e18dc31897550892246448d886312aa115428787310c6a) (ReplayFast.packedGroup 6 0x1b347c295191e523bbc446895915bd26563668f852a323ca4777803512524d0c491888115da0c544ca4aed8d9a3e14777869f051a1fe47ad88f70d9a3e1415b82e900fe066c806499592b2279a49cd62520c9224e2808d548cab18f431f86548d9b3bbc49488f70d32010449c86cd0c7218fc4498aed20b2147407a8fdd059e4c2a449ceef12521a64366899511252bb631d863f094e4cfc8244adf816e55240448fbb2cb6412249cc9391ddd2a36b0e904893fb157c2a995771eb5279e4f39342932b0b3c7ee495981fa3f7249ccf291fba0b3cb0e90490d9a1a6449496e091ef18f431f805100a641a2366c8f70d9a1a847ee83231de6408a494c63d0c7e11e423884870caa40d2366c6cd11ef3eec18b8fdc8d9b1b34b238f288d9b025449483150d9a58147f946cd927241d442d891d062a157c01e869709120f7c1c288f711ea23cc49088cb1372112c14187690ece1b3415b87f30f4250849ea8486927324a418a8f5b1fba0c947948095008655f2494d02306463f7242dc1250246216a48ec7410e7e216e7f9965520c920ae09285570ff71cfc299468d8d1a46242a991868d1b157c2aa925c8ba3198c46f82fa8b9f5684140450fa91e03ccb9741cf8eee1dbc34541a3849e37e2016c4e50c6a20841168223045218cc31b8827105600b43ae81a30a1e073c73985d10b3a166c6188e7f0b9e324493b83bb1b9225649b688191d01173e31b81cf034618cc28786351ce6166c2ca802d09ca173a32ac6b708c5173e0f7877c839f073c2728dc90a1d073e28781a3005a18dc31a81cf0b361f044ca8e12839f143c30986111271072e0e781ca8a1f068c34644dfadce183a24dcd9d0ff5068e01681a30f7a126c350880b0ef51376350877889af0994218449b834600b424d87bd101624e224dc02d0ee21a04b44426389b6247446d41a3805a126c2b68263034624a224ec56d1d19126e319863104c6378c24d84e5093a36a42c28c14893b126c131849d047a135c28788390b0e177a24ec49b04c600b431884e50d6612743a58af5088a00b224ec62f005a126c26e84e50d66098c0d18631088a127458544dd8e9a177c11d84de893b126c31784e50a6e177c11d85cf13f9126e6dc8263805a216c2b68263034618d4272849b177603a41338118893718d40d182631c8a03d48f9426390b600b42b6885b005a19542cd8c4f086d068e24d84e5034612743d0854d09ba196c13185ae89bb137440a802c92b3052c1a78b5508160eec9b649338c6a320a26ec49b0f422b7a0e8c1d10fde101226cc3d904c210d224ec1a31b71126e0d18db90346153431a84e5093a3e8c24d84d909ba16bc74f8e5489bb068c31a85a7178a309a26cc1a3005a15340c985af0f82265224dc02d0eba209c1148223104218d47048e2918ee169c3e28c1d029613645468e2b0c26126a26cc34f08164db224ec1a30c6618d47128633034618d457641a38c66068c07484dd09b224cc2cd849d1c6124ce3198631178e30e471644d98c6218cc26e84d91c5a13740d184d90c6618c461e44d989b21374499847708da3b7226cc1a3046e139432d87a10a9a00b431784d90e92558a26ec1a3046e153401684e509ba166c32d86130ef913760d184dd0a1e161c26e81a30a1e1e4441c862f005a1d2411e854d2ac6177a287c0e9048218bc27288450a1e10ec22f802d0c622f9435087e68a1f164c2e984da89bb068c0748241005a18c441f84d90b2610fc3a689590b361f0426e850f1c19256641f81a3048213642c9802d0e9a10fc26b80e9047a153459196b512b21de2591c631176a383426ec63112b2312458e85051409068e59181a309ca1acc5e08b35177a13725e0cb2309ca1acc2a6802d0b6606145e08b3509ba13842e78bc38e9a111259ac02d03462cd427285850b162f0c26988151b512f0e3f1862f10892f06591863115e927f64fe84e0966b068c0168b3509325a225dec499087a00b43188af525f52cd627288db12b221b2591c59b0a9a00b4591877c869f182466a834e9647068c272973c95bf153449cc77d005924ce3198db2834718cc0d18db28d671ca422f84e08a1f11d497241a38a9a068c287802d08ea544c7fc450f8c6618c435941a38c6618c428781a30d67166c6f141a38c6636cc0d186331d4e13f472e41a3805a1d3431781a3030a137e2e78748834718cc0168db30e9e1a042a685b303464c9c49984de834718cc0d183bb07824bd46cc41a3805a1d744158223045a20843d589c9115611dc0d1450f8c66139496588db1b6600b433986b308ea00b43a6874f0e7a143c319863520963fd4833812d0a6a258449c971d2ea23ef47cc8f2a888b10f4350844492b31a8401641cb839600aa48ec23d09aa178a27fc3c1242d137e61484ff1669127672e84ff179100b6318802d09be18cc24e453d89b6137441f831d8482164a048c23d0bc500b648e802d09be0c744ac843f012218c474c8af50a79256631a863109ca236c26d80e90b0a2f045e18e26863b2f7448e84df005a024431884e51d32256421d831d11b62ef411e8b2312ab1f8c2f1431d923a00b426f8e9909ca2564230843b012218c441d87250bc6073c0e5831d15be38cc0158e0d0a0a2e8ca31870e863b0c7427e84df12a90c7626f831d0a9a18c48a74db98c6a18c46ee4c1589b6137441d8c149b53)))) (q (q (ReplayFast.packedGroup 6 0x41c5828acd16020dd43268a54820f02b412680db090212ec58d8b19159e288c4298107296606dc9bc892a95970934014801f004a005c21d843f15ee2b945798acb1432214c27a863701b64d7c21381b726f2265c57585c72193529c5605075a06a2c96210936a93eb27d4a538a00935b26b44f94a3b93ee10ec28f8eb0935b28ec4d64b21a0ea2c844298b24a0eb213c4288b1ea0db096c8328430a0d309546b650658cea1a0c20f870ca0b3096c21193aa94774d9448e49ad804a005c0658a3a8c9b06dc3188a0f049a3fe44d6840b187241643268997152a2a8c50980db0b8d416642388512d2e10ca4d6c1b7135a2aca828ca35294e28fa824c831086d3a6e2088e9a9f7710f421f96009bcb140c2768b00948f1f646f64a3ba06a28ec48e8ff9087a2164210897b26d608cc6f28b1f16362c147dd8af694773fe481a891d10b210844bd936b046614746f28a3b154210f428280ad22a22a8c2408aaa947710f451e8a3b148e530c52150358cea1a0c387502790b2106496e93aca0471044a0e500d8b6e43fa7fcc72d087610f407984e29fef08ec11a82149fe71f04a8945258052005c21e843f15aa2b742f784812516155429291ad290a2b6a7eec0f325913ef695092ae9f771474a614fa3879e10ca482c3cf0f260ed411a932c8693094c1a489052d3d3e7e9598de09f0b095ca4c4f618a1e0d727adc3cd08713ca65da8e3e9de7204440388449ddf1a841fc406f882201ba75dc26526593ab69b585209d4f131caf94d098ea2152265fccbf07ee1fc25afcb5f1a113a962a685b29d472024a10421d8f1208720d1c1b70c06103405881a288fb214c369847c9a2b3454653836b1a9137b6302824f1bd92d7e5af836d19793a8637a86f71089389671284369cff19bcab54bfb8d3239fa0a4c14917f53366419843887f34e5434586fb06b90eb61d683f8982733646094e9f8dea1beca224e9b909a181403747739bc249fc3b94e998ce2555a74bd42d085e2112747c237106a0d723b9d2cf06b51db63b687730d153a2e20f939a9cff010473f4e87846e0d72740cde70a062e3a73fd4df089539ee6f092ce9cef03ac04f824690332064b894e69896200ec2244e5d88424f9a72ad3ed0ed1394e06f91c29c6315ccac648838df6220a715c337292138a604480b69c4b08dc1af4dfb81d2038c2504df98d221abca13488389120c3404c835e8cbf1a6475642fb8076021c05b8883111a237c49182fb0cbe11226eed48f25662adc97a93dc9ba32054b444db982ee4c0ca6a496f81ce0d7a2c0c6fb0672295a260c78702ee13e438e80db098225bc2c043838e820e0a458c79d11611bbe23c86ef0af531de1309708925724aca844b3996722daa2b3c56718ed36ce2518d9d2be136a6263972e9b3b57bc55b849e9b3319ec33986e09aab0acc962805b06b90a6e1a3829a99ab131c2334c91aada2332641c4b72bc931de3a685c90a9130f614f835e98730f54a694c31849a02b49ae4c1d8bf2502226cc85d09b12cce59992f48f0319c43408780982b0b5cb504bf58d361c2a5f2c55920e125ee2108436922318f49fe48b78cf619cc3734117896a06dc5cb891109ca22dc08b80a324f125363a98394865b1a8438741bf89021f740df9051065a25ec10f894d09812f7639f81252a352f2634b9606978b049497586612c15171e214817511790cb6326832d0b8d2f060679082977b10549b5410986ca03640844bbb858e0b2c3d64b9f97ea4daa5adc4212e7d2d56a1093d4966b212ca0e4b2390b2099420c843696171a4423c95748e6b19bc33d8780869b143439a935e86170c2c04c956e852f0dd414b80d90e3e0d34a34810a85770aec15e90c895eb5b5c8fc408386da1c7c42980830a1a58ea0d9c24d03652bb6934919291cb239466b4a1b973e36fa50cca1b143200aa56fca9d01522a8cb5e8aa8951b04b4ba049fd8df2128a4e1d6ad048d26be34286770e25256633f86770dc1251634891f4850b00e41429515016524e634d870b0cf219c437149298d0a19dc385491d8d0619d438548f78cf219c4370485b84ee26ba14dd5db05351c8e07e80b6873f1abc36d40e18e46038210ec8510db20efc14b9503225a270c10e839e8d9b5bc488481e922650e0e357839905921b744d192bd11e60a740048382888f1b3442d844709ca091431c82390c7e045c5ad46cd8d9a54647c24447888e216e4948eee888f24e43668f85088e22fc01f84870d22112c47b8919123e26a442d8f9f017641d448e9349201a0b8c54686cd1f0a12aca068f2890b7210c122863b0c7e0a5442d8085093e4124255808f1e5225147dd49398d9a3e1422388bf0a9a27f42aa893920e923de47b8eee90b71b347c28447117e00fc42d826d10c2394c02c903491ef111c24386910d9a3e1445f803f0892246442d88f712b24124b2d8ff71f763ca44cac26f010e21824acc8f7088e121c34886cd1f0a22fc01f84491236219c48c92bd10b602d475d862f12b202ec13682cb299a0a6c43094e90db606540cc80d9011202341b6947892b341d448e891f13521b347c28447117e216c24386910c7218f49e1906d0ecd111e3668f851dde24a401a961d2092546479484ab132a111c491888112b20c545764995ac3a41243668f852a323ca404484ab132a1a5483a86390c7a15343e085a892b3) (q (ReplayFast.packedGroup 6 0x1e2e31085168b8710ec21f894b294e18845568109123a1e2c21e8f11122614f42e189c901ea21443c58029003e009400b89472c1e191c51185e91431251e21d8eb11316251c4c789c510a2285c55f8ad502ea0f043c496bb2d5652745098bbb006229c41b7931a8b872144318843b253a287c51d8eb11316095450b8ae315ba28d455f8ad5128e05d43c4871d01b621c42e1899c943f583c07c89ea9427094cac349138c422474489852092d331b438748c18d220fb435688c0929716c4310c6830cfa04242d186750d0e165450f8adb162a1b4c48e85a30c3a165456d8f110c4247043c58b11087a252c28a8aeb15f612045f7847121ed252e21e8a01129601cc87b46218876196475841098c42168c5568621021225a42d1843b1e221484758443584c221642108434821325a4310891d142627dc07c89910e2a09543c58add0b46009400b843d15a6397453480cd015e04245408ff90a322cdc56a4a1393ee140c56949c9939240d457149c989de5a924b4c9690c42168c556496990a2188412f8787123a1e2c0838c6d11561ea49b28aab14662a6453d8c3d144122ae34380290d06106462c93ab079a0e42454c43b087a408a310c6211425192ea00864a8f53109c2158a7e8f17185c7dd46218c42005c014816714661e2c3d4967091472164aa847a9923a10f421f8857115e187455585750eba2a743d489f325462acc7888aa10a2a1b4c2fb8aa309024a323d4cdd315463fe453d8ab306da1ea23c5c91d09ca1e2c556861d1b911e2e272843b087a22a43c589f28c432474509900d0c4213940f78aad114627cc454c5031541228e27281ef155a10ec21e878bacfa5612310c177123a18842bb9065155a07bc54e88a3288627cc28a8ab30f162a8a451ca9d114622a445589691362272456f8ff90a2a29ec55989f3109e0db4b88506582ee10fc42882530e86561c3ae96c8a01b0eec82c47a9909e1ea261ec71f15652c5e0738c3c897710ec21f87870f1212ea27fc6d309fd28d62158a3492971a1c33a86830cfa10ec21f8a1f162e280458a8b1100e61b4c806894a97df10ec21e8bee9ba701cc1288dd32d9d2b0e21d843f1586529c57d49f5887610fc4fa4a7d887610fc53e94a71511414621d843f0f0e1e24828497b90b225ea81ac43b087a139427a967d15a9408e07484e29f7b041c5474f638e3a1c7c5808ff9151d2a4e1b681071422269c5494f5b90ba10da14bc071052d37962828c309a371a648784cd98856041c53d4c1d847e2112589c0410d3212a4ae39078959f1a64b474acd8d2a1d0454688f9137e563a565c6350c6614d2564c7a11ec5125e006893f092d2b1e34c965094bf217494c43e9909a0fa251ac1071501276e42e8432935b1c7c38e8a831ff22b9247dc6b111f52556238914c925702ac084434f8bd225220b9c43d087e2552083c10702e626b40738265125626ec1a7936b086e20d4a2282f714662af454c8aad022f104408b434f9256099400f867d069e52c499682b3143a52e21a7c0a908161a1c33a877b002e00a44ed8167125626ec21f8a33157a2a6450987d9109206dc125834f0aea4c5c05185e51af10d3e1258abd2e4e0d3c55349db8d0e00a449589bb0726039c00f867d0dce276c15994b906be20d494c8a1d866a4c5a4edc0e7074230e4a2e8835066a51124d6c913020d24ae68d931692271a0c63686750e1d22be3098fba82e7041c3438029004a1a0c9b2942502e60e444528311288a20d483292ae82e74d94507906501ce0094a1292b104b2007c341867d086e10c441a95e3288a229418841079ff226b42f289f3020e05cc5198aa315661c744578a4f06ea40d4a5e8f57155a2174b1e86d5015122be4f98ab304b6179433a868326ca52c455e80a90f121c344258ff915461c7431b89bb297a2a6455694e313164d7a452c4171f7905ce0838173114a28cc457906c917b0eac15948af952a0f3450948a582e621649b28a0b146a09847ad417382e64d9451944bf84b652c20b9c67502e61a0c386417393e63fe43438029087610fc4dd8393152a529c507890514662af45518aa9149e02a4a5e817700e20f0c55684f7097d041e4d689f3020e5cdc4dd8173115e2a54343802907263fe421d843f294e283c48288a500e2293a452c24d15462a645548a4f015218dc06d8427036e05dc1e188a4915f05ccb9b89bb13e63fe455e8a9902ea10a412685e5036e1044551863701b621c445794d9154105ce4f98ff902e6036c5514173ae6e26ec4f985e502e6284c343802907262a54373c261079a060c66c83b482e73fe437389bb02e606dc54c46e78c6218d431b8b01143a167457d4173937605cc50989a715322af44ed80a91092408a0b9c429072e26ec1268687003e19d4341867d087610fc48988bd02e605f456382b314be1b9c50a8a1f096a164c17b883f06b51b9e00f83970cfa0acc4d38675002e0a4433e86e71255297e33a867d002e297c51489a705221b9c5c44ac7942610ec21f83a11066164c5544a55887a10fc56486c915b9104e55e8aab1096104c60e4107820e40d2495cb89149d193642c881b0865041e0ea8025002e032c08389ac89772b1ca538b12820f21642108437046639744dd907513e617947fc843b087a10fc28e8acb1bca02b48a68f1d22a2455c89c8815100e45742f1873f0aa6) (ReplayFast.packedGroup 6 0x11c423790ea803f005c3b787770605005e00b8107056e19d433e8ab30dca007c07c8aad153a27cc2d081730dae01d4328843e820f007c07c8aad185a293a00fc01f020e005c5598a9d13e629ec36b8082803f005c08384931566007c07c843b153a27cc5278a7b01060f5c9134493956627cc1b68a7a802f124c15b810727b2005a249c0f92976293a21fc43f21fe44042a78aa6887b1a54225443587b24162209c85314250e561eb8b5a86970964b53401781f2217407c8675002e0d2caa8434fa16e11bc85d434b8f9a0a445c4422b866a50b20d9c5a70a4105ce21d8eb0803f03e44d380f9082652ec0838395069e007c1dd86870cea1a0c33e843b1422289c4f5871f0a1605cc50694b116b63a2c13492351452282c51286c70c0a59020b9c01f144e0d3c07c8413297627ac285810714220eec0b98a1503660d2c5059059145105ce00f8a27069e03e420994bb13d6142c0838a1101b21c7c42e8395077605cc1158a291bb2282a209c395069e19d433e843b0dca48d21cac01f077603e43d0885d2aa2269c4f58a93144d0d3e00f8a17134e03e200fc01f0776104a095c2bb15e9007e083801e804b2424463401f804a007a085c83b103900a623c921a804b0d3c07c868700520e4c482401f93e629ec128834f152a05d400f867d056a00a43438395086a03e442e80250d060c4c3d483bb087a042c4cf841f15320be4531410b81b20eec0858a991466503c5ad81b7155a2abc55e410b804a005c064810b146e2994055907f07324212085c0d90052007c012801708760be45338a2d036e04ac76590b710e211b4447810b06da29d2095c0d908760d1c1cc90d91daa11b4095443da17a0e64858443580e62a721a7c3bb01f221741a78432877b1e4c1db434f877603e442e822b146610fc21e86c9077605cc07c885d045610541de834e88275c3407c43bd887e10f4364843b294e03e40b9885d020e2af45558a7b155205dc21c8cd904d2099455689f3109a0364976434f94662a5412580f9077a293c53194bb13e62acc05584128457105c4cf417388325cfa07ccaa1156605cc33a8683069e1c2c115843f0d5203e4014801708374d940b7434f81f21a1c33a877e82e724740b9843f0f0a03e421d834f218505ce054884f045605cc21e843f083624742498501097610d42fd86470b6a1b244c78a65138a14f40b980a9109e1eb43698a548a7b0eec5ad4435923a106c24985010152213c11584350c8e263c4e280a901f219d4341843b087e21649b286250e1e10845ad8e5d086e0eec2d682350f56164c3ae85259072207225dc36706e6041c4f78b2314fd124e34386750d0619f42498a6f06ce3ef2249c107151e31b41b68a06886b17ec2f78b18883724741a7c173069e041c53f936b06ce1084532434fa6d619d4341841b0e1d06fe128932a8347109c42781be82e724740d1843f1f26124c1a781a3290205ca1a7c1a3087e3e4c5198aa103463eec2f288af13e6041c0568aad14f630d4559422b81f22a9a0d1c4270152068c55586330fba12ec292834f09ca00a400f8025002e10ec21f8af715a6213c4d684350da625c44a7822b15d6529c2ce8ac114321e2475e96aa89ff213c27f434f8a4a12ec2728aab0fba18cc0d18427015210ec21f853d15ca3fe45418af715a627e438f836d109e1b4c1a792c68a7b145457245258976068c29e85250b86146c7fc84e5015203e4310844113fe2a1c2f48b0e8c432b8c54089f70bd3213c61845c381f2145456a844115f11496555853d0bee12ec0d180f9096e1204788843b087a194493a928d08de149456c453d955603e429e85ef154d14f625d84e515561f7431981a3084e02a4083936520a228bc4a48a3d0a2a27b45248a39109e0db4369871f258d12ee0d18dc90346206c9b541098212455a249c025002e034463680ca886b213c21d843f135a26841a7c7870f12432457541bf8e3a25da0d1cb21084e02a407c843b087e068c0df8ae915e62bdc4d68aef13f24bbc31885e70fba4d7c2498aea837f02a407c843b087a10fc0df85c3069e2c3c58f8b1b25de2c54290853c869f06fc2e18ff91642109c054834f0c661f7421a84bb151e3d8c503882f06da14144d8896d15c110d63ee86331ff22c8421380a9087610f42f485010c8e264c21a89a10e2e148426d44358f0e1e2453e92ab13e90d3e07c8b0716322a2c50185fb0a020db438f8434837f2c8407c8107069e1c7427581bf160e2c645458a030bf60db421ac2550c91068e21a85c30c424d940838b21069e1c740df8b191486068c6368a6c869f2c7c58d8a9109d20d3a310c6371642109c05480f9087610fc5748af315ee26b457792ef0bce13d43ee8aeb2d6e124ea53898b09262b020dfc6210bd213a40df4621884e02a407c84bb14ee2c322e1cb21084e02a407c8af916022c1457e8ae50c624bbc28085e70fba2b0c32387891326268438f8107150910d607c843b087e22a441f90c2843b4b0caef41098aa6457207cc0a90b8616643108aad0212247456d878b043a22ac500825501f2264438a810715120f3421a905914d624ac51f48ab843a170c48e825f0d0e00a40838c6d0dce22ac1c9421d8212188455685c30b322b6c10e878b8a0e2c5210ec1090b8616645628adb0c422ab448e843b1e223ac43c58ff91512087452c88590741))) (q (ReplayFast.packedGroup 6 0x39642fc8c86897312e464685eb190903ee2f2823f047202ec10985f30afa18e431d863f01f602ec77d80570afa18e46a3869b0e1e1becb2240fb86c203ea25cc5ed0c0a397a1f1c57d0c7218ec7f040bb8bca20f441b818b01762074211821501761794ae4863b0c7a07842a5857486c313d464485ed1cb508562be863b0bde08542ff93f4842b32142f38c8083c31a04339870e8177062c31d863f267e15f42f28843107a091431e8239047e1a8440b870f042a19e434086fb2b92526c203854b26ae078402b80bb052a0d841f190191f6207a425c43e387c620f411f84070afa15e42db85ed1f6e12e66388c5105f231721f1c83d047e101c2be863b190a35147008d8d03d20be47d541e18bca08e411f82150c7618fc99f857d0d8e0f8c0f08f4b202a40c40f4953c83c3179411c823f042a17cc25c81e08be715f431c863b0c7e38ec71e85ed18fd078631c863f01f6179411c823f042a07842bcc57d0c7218ec72c8c870b6e07a480f41e18d8e18e431f8c250afa18ec31f85b71cb6321471d871d03c25aa21f1c83d047e101c2f28239042a15f431c862f0c7e3adc7a790191f62411481581e903c631c46438c5118fe32242bc83e310a60c6427a871d258d15f6b0e84a90c7218fc257857c80ab014402980548bdf18e431d85f31926321c2f78c988be718e431d85f30f5a3922426c63910ae1f941fc47158c264a8a2bfc84d0afd17d634f8a28843b542416f821c8a63066c5ee4277824a155429840c98d3201042a98e54804753046e285f51bc500564f889af0806008c13b8015147a28dc5308abb0832108c38a8a31019202ac8924a37935e28dc55d4a3d83de0db455849af93e21fcc4d78a9f15621e2c0f7840f14610ec613c827507a20ec251dc7cd171128e629084e0946f1084201498d8d422632030c061177128d60508705061d28ce078802a945f526c0894a2d817a030c4fc40f7812a03da514c2e9269d289e34e856b0e9a1f0c3bf427f8d2e0b549a494f104fd0006000800902a5289602082d32a722b3a511c1250a65024e049954294432cccb9795cc92db20fc41a87ce912f0944039889712d90fe635d970a802f005c1fc4a1f802e3bba3b6c0170ed9286600b96d8839f005c0e747e7802e1f9a3cac0170f29072e00b81ca8383005c0e0478d802e1e3250bc017283d0e1e00b8386942b005c6244a11802e3c323c1c0170f05283600b94c88607005c1814943802e250a505c01728f9282600b931e940f005c9ca4a05802e5182501c017272d030600b80c093ab005c4ea4a01802e4d624ffc01725f527ee00b933c8437005c10d47e1802e1f820c3c017030d27e600b92b68e23005c388402b802e00aa345c0170d1525d64fc831712e927e68e4831b223527de9678d9d1cc25c7a4fac74129e90dfe1bf88609187048c3a088c2821b093c08643e9849e0fa24f9c54f16250aee15c82ba8fdb12ac3f64495858e12523d8c0411c090afe3d882be84fb010413e49ef90ba3e8a4f6c039179127ae34a8be4928b1a644a249c9879a31da4d6c6932e9d08ae04a822a933f00b47a8499b805a3f4a4c8c02d1dc925de016905a92e300b482b494f805a3faa4a5c02d200925260168fb2928f00b47bd492d805a3c7a495c02d207d24760169052922700b482f48d7805a40b2469c017068a07bc9ed44ef8852584a261c4ef098522be2088bfc915b093c5e8410d909a0432455c03928910dbe239836e8fff18043ff48a986325642447c74d1159216e2149380905f214462b47b185a6480a3d6c6072afd1eae16b966c8f5304ac8de91cf058e428a3c5c41f08051c560f78a9705f22982366c505015e26da201c92926ca100a343cdf1295513b633b867f0dc910362fb89488807100c530827904ee24a49e6840d269613b2342c9b128091a0e016901a8cfb0f5c4ed41ef94f209d413b94b903dd10365308a97081a28c228ec27304ea2e2227cc359106a13de11b843883df13dc53c867d03de147227bc4f7149a29e4a6e827704ea0d6411b883b108620d4139867729625c1c17744f794f219f465c86830d0a13e450484f716051a1633b867f056e09cc13a86e512811a0e53c8cb903de09cc13a8b1d140a0dd499884f983de29e433e84f90d06281227cc1ef14f219f428684f915fd1a0e27a89fa8cfb03cc396885a8ceb09cc33b82750cfe1b94324c7cd05d507be13b827514f20d64a6e8237106a378465c942b03de187449441ef94f232e413a8de104ee537441a8359046e50ac0f78613125107be53c8cb904ea378413b94dd106a0d6411b81ef28565ac431582730cee1a1413b870f10360d0a0f7c51b03de24a2276c27304ee13b43108643a22e0c6c8e24621862e0c9489444ed84e609dc8e844838fc62072201c27304ee100cb588342880731b44944401880208cc824840288b70f643be4381802e046c9f980e528c106ee4289502833b005c5f041978e8211c43588695006a0144136839911f6236446b88d3125a21fc49088f513361714aaf807d0892116c1c08721090613b406d819d032e06ec32145fb8b0a2f6a2f4c40508021c0c79c45c38f621ef4422453d8416025ca2b44bb8d321a448ec4493807e0494b1f844a887f10fc25784a7247110fe91b84a9247d10ee366922e82e7178c2ee87e30c59041e0f28bc481f3063c3ce966a80eb) (q (ReplayFast.packedGroup 6 0x18f423c84710b5216c4243854d0ada15840c986550afa40c47a5812513a6055c0a9817700da227405388688443087c02a822108f211c424386551e2d088602a848d043e088477d8f310cbe0b3c784446d80661e843e6862e844302ec22386390c7a06ac2b785aa843f088402a8ec100ae087c49188cf11120c94769422180aa3b0424680bb088e3b1400581ab0f9a536a10fcd1b2c3a3b8a02ac0590176111c31c863b00aa3b2434c8041112a3b1402b80b50ada158477b8eeb024a087c46688cb113e26a43ee8154843f015405d8447112a3b1405a85611dd604942b68ef70e7e015c02c8ec900821a642468acf111208843b489bd113e054c0c98ae7043e121a110c0bb088e016476486390c761fcc314820f04423b6a05ac0bb088e2254762805700b23b2431c863b0c4a07541078edb016a2334444822186463b4a05ac6390c7a227caec815080af02ec223855f0aaa3bdc3b08eea80ab1fec24680590442121c05a805500ae3df4020847905ae579c32f8719119a15343d0887f260a4eda02bc059091a1fec1108487108622542368057105e229e05d84470c7218ec3488479114e15342b6856113be3e347c08923123e085409288a113521da44bc8154914f02ec22386390c7a18ec2d686230f421f143f98ced1f19225605d89c7088d210e2438055091a016431c863f032606ac2368057107a0b5caf388cd10fe593403c483d8176111c34884792daa3e043b096551f1a17f47b542218c7218fc11085171ef908863e681270caa02ec22386390c7a0884238821f0b523d2c0c9856120623f2c167815684431a643e68127044220f407a8c8f1ea6210c0c98071276e216e2a6865e824f02ec0938446908702ec22396d520aa1d84b2a90610bfa3fb2110c7cd0caa18e431e800900a6087c11085a903263d2c2a693c2907b20f434c9309059e3f5241ec6390c7e145a417c69900aa0b5c23c930901ea323a3fdc6390c7e4a7427289508fbb25e4a1447ad8176111c7c084591e691e1eaff86990ee919b632f82cf1f95123611c82430cda050c0d78ed90176111c31c863d0b5615b4246466d80b23dbc76c80bb088e18e431e8f450ade19b42d4477580660af4568466d8176111c7a28459201200cc3d0866d0f8219548098fff0e7e11c4b63466d806618be24380b505ae11e438c45fd8d2a4faa246d0130176111c41b86390c7a21042b0856f0b6240247a287a10f9e1cfc32a947508e23ffa1edc6952785016602c964885373bdc2a98eea836b08e412181af023f18e431e85fd0b55016605d844700b215b444a80598eea016431c863d0b560f6c9e540598eea0adc17488bf05c619b408f84870d2200fc05a854d091a3bdc3ba82e9090e1a44171866d056e22fc08f803f016a1534246824510860d7c1dd80bb088e18f431f85611dd6049402c846f1dbe1194b29804b00323b8cae2829b1d9d016639f81250d2200fc05a848d089601649e194751232248c4ae88a104ee4bc41258db8823f121c348803f04da02d41dd80bb088e18bc7698eb300aa11e43c38fe50abe10f4aba89191246247c48d92bd12ba228444089a910ce3b347e2807f0dba1b6c38f80d90f12064c0cc81950f421e9408f93b710c205542b081b51fb24dbca1487d70ff51e1e05d84470ec215b43e28fd9276e04942aa9570853709b4047829a86630cc49bf47759e3658b22f7c7cd2e29123616285ee80b301641368125016a18ec31f83ed118224649e086ed12ba21845118085091a129477141bd837a216a3a1d5fd11f517fe05d84471866015a2fec0bb0ada111a2f9c03300a20af403f45ef88f217ae9e089de8623008418845e78ada188a2dcc00f114d16de10695a48afb3bdc238903c8af31f04a4544c38d3e0b949a7446d807e00d4762443585865652213c6b90dc90f8eb2f84a486c30e8c1ee423f88da11c477342218356087e31c863d0f9a16c210ac73f0e823e04b2a8f6a83c72d345a385eb16910776348803f089905de979803f2ba50586567869928d65aba07dc73d0e7e1d049da8fee817702ec41b8239086e3d5c2108578817702ec0ea83e2817703ec31c857d1b8a02ec0a1857d0bca20f441b863d0c7618fc0b081dd10a605dc71c8e3b184617ac2f382531c8638dc2119059103a25f41dd875d2ad239020eec57d0c7218ec9b28e6682ef214c27a817682c302ec2be85e5107a20dc31d816103ba108c21a81e1103a1a843bf41dd83ba17f42f38e5e83bb39342f58e4682ef02ec41b823908720eec31d857d26ca376c0a18177035607720bbc177142507760ee8c2881f702ec0a1857d106e18e431d85f3042a078c6438c5119120d8407d8bd70b4a322c10f83710742311a10fcc890e7231ca07dc57d0c72321c42981e302ee17bc50940bb8afa17941228239047e18ec05d82130be616dc1b080fb18a2322438e821f17ae094c6b6837302262d0a10fc83d0af220dc2f285f30e3a214c110881d0c7615f46428c67042a18bc10f841918e2109c3ee85a51702322a10fc57d18ce08542f9821f0986169464544c38f0e130c63942218c7615f46428c670af20854317875d0eea322c3c385ef105e1d0ca5185b904423af22f7c837047250da07dc5e5047e08e405d82130b6e18ec2be85f306c203ec31c863f03ce145c79045b78afa18e46e245798afa18e431d84b91cc6) (ReplayFast.packedGroup 6 0xc323a2ca4f061a56f45184643856a0a6c0e2949a82070c54113810286cb1634232430d8c860c6419391128207299453583a514520c543a2810309ca29c418c8327222641f4a4886fb05ba0064010830d14c60d92538c3a50e8a4dac5149117214e0b7407e836517460f5c1e58c3905de2e9c5ca8b31052a5afa081c3a50e8a29ac081832714df446c83e8731020a2e92081c3a50e8a479c88b810314db1cc45d24a6b874a29ac7cc8a690632472c23c90a094d329a48f44a6b874a1d14535832708f241f2535c3a514d311e48534a6788f641f23a2d1e9064e4472310c0510d5e0b7401a86910e890e9631083a514520c543e4c69b04ca4d8c21b94210f921b82310c3a514520c5452c869b06461884527c3150df60c34a48802116a2293cb3243a594c20e94532c31514b10e961918a29062a1884a4886fb0042026404e830d14ca09949b18437016a1c344188673080a0e941c84a6586460c5431094910df62994186436596ae0d9465d4a6580420064514831516a2298e1e58a4f28420ad41774a61a6c628c2527c3cb28e2293a52ccd97019d2956a1082b4949f216411090268e8b1d1436d83652749293634d95f8949310cc42e86e0945328a417a82eb0d7210cc521c85d2b2d28fe37b80fa947b50c43704a3782ee0ad2518c315031528a626b8b50941304cc015449b83721f5c24d4a0197162cb40a58b3e93e302a4a398bf893ab1c442c949c7901208fa4e1d1d522720ca491649bfae1a1ba24d7c3bd076e1ad437045338d2e481a252c6690dda14cc2da84a4826f04dc05a4979807238a24bad45b014625d48ea831f241d0886110839089cf139c4bc45d78bae30724c4c7e70bc125f63f181d292f336dc6d684f51b69254634d951e822b283408a494d846e519a45fc6b72c6d1fae12f80e70169024624c87eb0122138a0e6c309039a4ca41ae48a78d365bda44ac6992d5d017e02f805b0169224e09f87592bad21a623c82d70cbd216e39f8276908b014c16f8473033600c403f484389d6224a420c69527f520f62af898926e610f241bd6751ec2523a417c2430ff707d405a47dd8ae654423dbc7b70a9e15648db47b7a36a46e23d7c7e5083220723d6d48f2a6a0f4c97a43f387e60274244478787560ea43178775813a02d23b4c79316c11d8e8ed924f05ae435a3b0c4a1093e1c042ef475393aa2fd23a8c3532c9d1d2634d89d52df10186b7f87788017002c03043f980160fe22e1c00b0b851c66005972a8cdb002caae4655801639da31fc00b1d4118f60058d088c77002c7c2463980163bca317c00b1d2d0eb600583ac8c4f002c4e145ff80164b4a0d6c00b03590c2e005830a8afb002c4a644b980163aaa246c00b2e0d121e00595be88db002c3a8445980161d22223c00b2c4d0a6e005929a848f002c3db424580165cea121c00b1ee108fe0058f648473002cb06422180161d4a10fc00b293108560058a088273002c09c41b580162ad20bbc00b2765030600580c0824f002c500411f80161eba07dc00b25a9032600592cc8177002c42240b58016091a053c3bb1d6a2fdca17406d801607d4aae4059801601842334057993612e202ac67b0ce61b92005c00b014e016402b8ec100aa197c2a680b480ab029c02c80c900a9015e053805900aa0324053806d00160164924865f09560a6cb308ee28017029c02a83bb0176111c31c863d00ae15b408f85a927761f040a1800b016a3b0202bc0a70176111c1228639047218fc02b856f18f2195476f823f016a4f9202bc0a700b23bdc34b8055077602ec22382430c7218f411c81af1d8a16ac2d880570ac21e84775873f0ece26fc4678acf01930b3476940a780b201541dd80bb088e090c41b86390c7a08e4420803305a601b405380c90a9a15bc2b081af0b621e843e786550afa1a5c07d94f28193029c036805500b20b4c01983bb106e18e431e88410b5216ac3d087cf032619542be86970506232c4d4890b078e0e5c06440fb8e7e11c481840c980b21a5c02a83bb277602ec22386390c76188c31287f302b21d8c39e839101f5029e064806d00aa01641698033159e233443f80a70c4e064caaf8786814f015402c82d30cbe18ec31c80bb088e032431187f30c7a029c2af95d9159e233443f8699006602ec22387752abe410422c8e151e95032602a805905a6216a053c73f019101b603681430176111c2ff88150f824dda036c055077606d202cc0591d920154053806d03361e8441e84870caa1f047ba8f8d08e20854a3a406d814e1e8402c8ec91e6a1eb403684870caa1f047ba8f8d042a154c238968c814f016405d84470c72210405384870caa049c79a84590ade430a093c05507764092053c0591d9201540368f35033620f2036c0590d8e050c00588951dfd015602a805900da3bfc764848d014e1e843e687c5090e002c7c68479042a157cb4640a7a79601640368ec9091a015477f80a7090e19547ba8471024e3cd405d84470c7218f42b685611f1a3e0434a90032da9029e0938f35005e20f40c988a680db015424680bb088e087c2368221024e01b4053848705ae197c2a69666814f11b4093803304d61954053805327961534a0a82e112320c9479f80bb088e158431d863f2c363f3c7ec808929ed029e05d84470cda3d2c2af8555207a1d84818406d806609ac05d84470c72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc941fb897d197d0ebea8c80df02060c541d78b5105de0bd4216842f11060ad40bb8809075e037c5a882ef05ea040c18a842d14aa220e0078c9d00bd18864418516875f037c3109657075e523c54ecb8915292a6602f82ac952b32dc1b38cd2862f0ebc06f8315149e539c18b86791e722caa310c0df062a0bbc310936529360ad4321c66f2861188606f82ef2a6a0ebc18a94bb05ea0f54081842f04ea099454a810f0c86109405e80c303f6083c05a829b00be1c44337867b0ef61882321c31528e2037ca9a82650206102c20b86430cf21b0498e932709c60d5254bcc5b06ce31f254ac0df05de0c5413280d528420a6a109c25904252a2640488132b622a121d7c0df1a160c5c7cc8028874f0ebc1d382f2950b05dc14d4191846e0642192c111021e02d20c8cbed0cf20a6a06fc191062a037c51888590206202454a8c0315250c6e014831b0f0d0c26542832506360c24544847321412a5642c80df02060c54404947106b60d7405d8237075610e250fc103062a287c42c880915270d6c1ae805b1515287ea108e532e4927e602d82b2910716742324787a11611e46bd46e7801611922a5c42d0f0d122631686290ac21b22146c34503de07ec06189f885170a2c146800f143d037e0c88103062a0fcc51888131012206c40b841926ca4e7424485e10022006401081e12bf255cc06f80bb11062a2c45e89050dce1e74a0781670543152c1504a91ab924872547cc47172e3372545c17705652a2688c831b238d1ede2ad87b6950f1edc2af9294950b44ac18b83092c8641f2541c6f70fd21a2a540c9110f321a2a53fc60518c529c64c788ff14d302a460b94ab1b3d299eb5194448edb1db44b6421d8f4e0872532c0fd268d290e0b58261048524562b186ce91e304e49d4479b8ab6157c93547978ab246520c8c31503221a8c08192bb00221e5c51888130f3651c474384388f370b8ca38835a8f2f298c20c84888e8b0fe423347018e02426c23891a68e0311e423790988c4b1e6c3cb868a8c3f201405d458f8e0202ea1bccd1d2c110d566308dbb1b6e24546d642a38f661efc05d42a18aea16b20c8c31502060bd4a3883d5085a10bc17782a1053e0a8c1aa83f306a202d45188809083202ec2c7819086ab2adcb978d0b062e00a20c8c35107e6122405a802103210c268e5831b22390a8e1aa82ef05420a7c15182f502060c5430f9471061203cc1a8851b02060c544ba94b725390c261eb83d5085a10bc1a281ef06ba1bec1f98379016a4bf4310858f0b1218bc05d830901422024b7c85dd26e1188605a85af0c4e064409c85748c3f4c5c1aac103062a51c41aa8db11b6d0e967f396be86ab58cca2243279012204c05d43198f721f2c05d410382060c64191c31528650c66081831905d20c54b9f8a4308650c66081831915020c8c18a86a325760044ae28a7f14ca11e43108a6705c6004c007973f086210ccb7c870d284208cc11a8833080e1a0431243198646040c18a86a325760044ae2962115020c641939081225e441c23c8a6905c6187c0cd8c3918110c8e18a810306aa040c1718de105d20c5435192bb001e0c8c47883a500ea52b45e684670a3e0d6c441884d28410e96a3f8745240a49c431090e886470c8c081831506ab51c4b9f8a708647040c18a86a32576003c17182e9064e0c6454083a5150637845e6912b06aa0c8a541c103062a1a8c17195f906b50e9618a810315020ba41718a69074a298a540d519020527e64fc87ea94875084521425784ae084253fd14b0636486253ecc3f02a900a653e8029218129f6237847121891f7e38987df0d1514e629c92e28f1b1e343e74a7b816202bc5a04a79834a06a405a4a718862298c743407580ea29c20f6c1ed228d0e0e3d3868f070529de36287e094df516495d4a6986320c9c88f912f2102188653b83670c41299e8fb831b2241299685f831b2111298e3519664943f19bc15948bd8d8222f2312c3932261187e30f8319064e449a30fd145063648520b9c1730c490c360c380b484bb165c5ed421f9bbe0d6a081c30d143e040c18a947103163cb49b1818b0a42146c06680cf04ba187c55b80f300863fdc10f858094c320e441887ce949f5acc23a8477215d287e1868315031656f499a810291e3039c74f8a628f9316149ee4323a8e20d7a186ca610646293c7568323061a0c9c88e911b14ce0c8c186832714de44721bcc6a1143e1f24386430d86460c340818de128fe37843a291e6861b0c8c186810308060c541bc869b0df629921bcc32314d20c8c18686fb062a5bac191830d0206445c85380fd23d20b741a2837923ce23c48f1952d23ca2e62478c691005e014c03e94e910ee47944318c83259d0de634880fd05ba1cc4734892311e20de253bc62106e651da53ac6a126d129c6937847921cd29ae12b896a94cb1c341a986b914510c8e530832294c72ffc1af438b87161a2a514c6e10a071e340934323862a296419143a590b251c4712432386460c9408183a51bc21d14a3f9148874b0e94192832302060c541a9850322961a6c3a486b901f5140e192832326d6140c29091488a070b4423a8731174a38cc28192488f93202c22c43a582060c541d28103156e146c7c78745a6d64a721d2ce9f17fe5112081c10314520c543e483a5062a28a4081869b0e89293e34d83152bf2) (ReplayFast.packedGroup 6 0x34f2386c6a10c7e200438645d781be0b445fd41398bae04e209dc66f0cf225a209bc13b026d1b6605486d9198e1b546db46d98db226d2590c6d50cea583a2c7c58f09452806500837518252c0606f82cd25ed1f3e42a87ce9547216455146fd98da51c4580458f8dfa163a58fce3f19e6141c6784b1d8b92151258dccc91ae20dac6e344eb99a613ac6654b199d325a2258accd71562310a589d28909564572588cdab2806371a587c81726c52c3640b9688960f51c431c4afd95fa4a1a3c0c7812d112c168ea92432d8a45f2581c0df1a29049e093832708052c06193936292d325a43854ae990ba3d5a1b4c36919a62d4c1b68cb686d32ba41b483751aed2ba65c7836b16f51efe06f8ae8877f0efc602450d9b8e2e1c2868dc4839f1efc0e7478d90aa1e3257fc77315d52bf6255915a914b074481388a50c512bee7cf920c95f3448c255920895ef213c6f24af5956e4e747ee4af38aa648f256ec04115b907160e2809c95df45f42ae924295d757bc0e895448eb71d6c50a4ae996da329c1ba8d4895cf1a6c37286792dd52b9612396ea95c74b0ca804ae181be344c9cc8ca495bf28542704add8076445250bcc890daa322a1d3c6a110160e9a437c625142d1ece4e6886f2a4d073e3d9863f039d2aae6268d3308223482531c0332b3510d602884348a63155c29844938aaa124a00fc9e7003d005e4f38016851b02f4146419186a2064241ec03f10791d4e37b8752903f037c40f473989e21ce2181c9e70605280e4f38a028657037c195437781be0dda1bdc0df06f51d5e3ab8aaa8f0b213c3c24725849e4d42048c725012107361998a6281d703ac0e647af90b21eba38ac8570e292b6e02094148f63037c3d843f3866e0fca4f3ccb900291b3601a89e686e70dcc3664675909e52ba23ec67512b1041e283847c807b00f408342478dea091a1c3c279070d2b662b19520951f4b2ca47438ba2c245c418f9108821b372c6d18dc5021a318a10fc21f246e12ac89c41c983920e2a4eeca8f19e10ed61da89dd030d095e201894304ad28ae28e8a2a95ab218448c844a95a70c8c94284ab22b10c8e257832295a3438c16791de942f277450b4ac5a50211c48814ac3a8de31821c5c4030716101a547ca8f19ed29360e4832480af015c5264ac18806283255fd265244a0b74870431381c60c4a55ed65d24550e361a0929883130e340c4838e87170c1c1c58404957754d4177409d813a0c4a09cc1390c792ad6b7993c6864712c41914ab3904a34d2540ca8101752ac6208810c955f5a1c1c64aad8256473c85282c3237d0aee35c93d4825704ac15d82cf059a42d2555c3f1071d2aa602f82b0954f02f4061802a95471f8c05d4aa182ee0aba54ec54115392a7e458948f294d2a76a4794c508c52a5e28193d48397072c2ee43b9830e00ac05a813b07712a5601095f294df460466642a38d420dc41514a5daa3a331a52dd235198d293668385f71895029e05391e08f332e2466346c58f321b1250fd139248645f490f89cf247d090e02182429387482c23b847521c903e607c85b08ef319bc33d87788a6300c429849bf88ee1a6415e92b4900b1c0c05d474980320ab21b2c00b06ca02d21fbc0df13850dc640496f886cf0ad47518a36843f12c42539136820728349f840df862a040c06f88050d36087c5a889bf149a0d9c1e78ddf143d0d9e526821f100a0c5408180df137e2d4442e8439046e564c1ae421f862a037c10f810306e20f5c34d82eb0e920d9a10fca4d01be0b9418a869b043e0fda526c0df062a293252ac7952185294604e95aa947b0d7c1ad85ff01d650b21fbc80507ed271e0398b8a937f2d5440989c716a920164df80df0f9a201218dc69b0635201640286e901bd271e4e393d49457294452e8a5b021a28aa4dfc0df100a26fa4b9c2091521220e37b85fe900b52ec06f8103062a0dc23c2c85110923aa23bdc2652c711da634e88050919116634e84590ef519c633880fa8bc31a7c3fc440d9e8e4e1417543af8d720a6a1d3c63f0e1d0dc634d95972842204c404848c86cf377c2ff4093864a010c04943638d3628f20abc19b02ad0c8e2539152863718fc38643178e2202d2185d55110b2062a184c6a11d321c32068c48701a10a8623693a883470e9c11040df862a365c06f83f701be0c2c0d182a129020994aad8e3502360f2c20441a381be0fdc15080df02060c540d1955110b21094184830b952a0dc41b14309aaa220c4132811329020c5418b82f3075e0a6a0d1c2a104ca044c07294812ab638d406f8103062a10bc51884190616068cb2b83230611068e0818a31085e52ec150811b29020994aad8e350a2e0c54a3880df02061064185811301c6039427288092be602ec3a296b50f0a0c6c54b840d06ce068c6c5440d9c1e37f470b8d89081a38ba0d1c3671afa36046bf8d850bee068a204d40f0a2d0fde5be9628875f0644337867b14de1022184c30910121d1218bc2650226039418a82ef05ea0ad42178ea302ed0a8606f8103062a0ebc18b8b51079625cca07804526fa32741d480cf2b7654cc066825b0412025c9c28439090e27243398831031e178415043a990ba1da218bd519062a365c1d7897301be0fdc13283af12e60c54ae480df2cae0c5ca4d9471020610bc1d48a9c87ef2fdc54a43a9917a0ac41d480bb090e)) (q (ReplayFast.packedGroup 6 0x216438485b10a4a10dc11b823526ca10ec290831515f20cfc199818905220f740088013055622c41ac83fd262212e46248a730aea1c5c26985e5058910ee286929f0a0a14045d142c5858a38347078b2b10e90aae384852107f22f4c07c89fd103a081c1558b2b08750fe664c948e83130ccc19f88590e0e100c38485b117fe149421b8237046a14841e582e306b20ff41fc87190312134c033821f1b550ff638384030e1216c45ff83fc87f316142ba875b07f12be65b083cb15f12d86290897d198e5b04582452590b210dc11993650a420c54b658d3127d2159496c852507ae58bc1a195ef040e14345b045258a4a216429085b109b6314457ec2071b550ff6b3583fc95f31484177897d1b6a30246db8d9101520a541d296ec858b2be410f82c515f92c4e5c38dc706da35c22f5caf915fa1abc5898695182220f401f85eb21b5304688784ab23552aee1e58aba96635b04b764a838baa54c20e4c3330d46100c541840103920e42086c10d01521e146088b311a2a5afc3008d9e982330446348da51bd6092c05694b49a2b191c598898b2d7e24346cf8c5f096a363a63ccb93171a2cfc74d8b8295ef02a46ba8c691bce371457b8b8c984b0da4612421784ce044c0728c78813b085c9cf809c9a13099cb714d07956e57bc7ee4ced899251ea081d481020651b21e9c2ef07a654d23c1c1650f0533aeb6891da922f07e448b44459e8639fc350844510da138a0e7cf431cfe073c3c04cd9a43a5b2c09781310649330e17783d12a691d6e40386a304e61d6c31c4cb9842603a4af64c9b8b0a151a64ccab72e5e280c9268358991f0b8c9a04b9583561b2a50bd24121a22e548fe443b990610ec50b4c83990650fc91f4c83896612bc89c487390e63f1263fc23d046e084263ec62918e1040e0ae8165020531e673f82b0971f2e3c1564c77ad8231ce8ea924105ae43425c7cb8f261931c68eb924b05ae434a633ca0d28b9150604d95f28727118c54e84470a82119433d805d0725317662180ad16a5316e9c4945e839f073ca2f4c4b85c247a202dd48f055a504c02d84e293431c7c4d04a33989602ea076c0ed1465043660b810c98b34a4c23c90fa8d672fec8f644db8216207455186b308be03b44fe84da96c33f845b0410b906a042a62bcc09170a1b6463080ad00e2423a50bca17188d1496419852498a34f84b0d46c588be1b1254ac54327522a54b614a1982ee286214bcd6f181236dc5c28d91198e094414b4b59981e2d624a0ccc70e5e2502100d2590956450a0fcc20103f202d2624cc4919bd1cbe6db8b850a0a36aa1fcc8070c720fe43974c4b82ee1cba624cb5719d231146758af7197530fe35a863892035b448574475920211d423b90f692034a1c23c90f48d0b1a144804b8b847e4f5253bc0a918ca2e2c6b98dd715ee36fa40ec4030e121f8440e43fd88061c2453b4393816a0ff41c94a77903a20ec53b4c3d8036578a61ac46d275d18266dd860918c130ce60d8ce300e22e72618d15f09564a322eec1c70bb9245e0078916984b3ca46698cd116a632dc38f9068984704f4a95440f98c22e146dd8db7081e35ba60bcdcb18c610446d14c13a21a12ac8ce4b43999202b46214a17942e31745a18c890106321a602c77110020fe450c4247848e2fd2601c03b22352ffe41c883f150125f64be850c95a731ac6f784111b4d25f65698e809287250c9d84703855e05dc3f282af055a2a640bb8019003625f22bec0a91a5a347c4128bf087f75b7487943118e060fec188857c97fb1f9c2f14bf98b0e02ea5bacb75015a31525f7cbb30156321a5f6c0fd24452f962b895128eeb434c2389232813302643ba4a7b94f64e425d3c58b174d2f8623184650cf2573a59cc59b08c929ee53d8b3897bb029c58a4b59899602d22bfc1750afd2cee0e8862295ff2cec62380ab16b101960c6806494af44f423c90828f3743448ea8869248103c60508afe80cb03c403247978f361e5c8cc4805900a295a5e8ccf119ee311c5588cdc979b05740fa800b00552f2624380ca972f334466b8c43172e33125e3c2cd05b242aa5d6c04527a11e0e0ae878287931b5c6b44025879200941414b45975a02c40578b44975b32040558bac978b05dc55443b7ae5e0eda59ec137072128b6104840314592ab617090a2827304e405a47a9a3aa4344169922882571ea4556812b213d1afe8438b3d24510edeae684630a821afc1db4b3b816202bc59d4bbb8cbe428a5dcc6b91aa92e9e05d83f90f3d189600c81d300bd0ece31283b2974b00d401f909497234bd4959476b81922e423b2c76b0cc21d92547ca8f27b92e6693390e305ae477a5cac6af0ddd2e3e0fb805e970317e45e34b7d8e3e35b21c9c13707252b4e282850117190c8e2b6862c840f0c8c1038ad296f718fc5fa4b61ada247b25aac85310963a4a103c4b32c0507f610381fd01692d4627d8e82969b100c1048fe89497037c5254203840607ec05a4b498cde4fda1dfc0a9077e02a466183c117c529ce1c993370971292e0f78a4b06d629ca5a3c0df193d2d0662e836b191113a62748d56874f0e9c0c54a87819205b23dbc7b7150d2cde400817713fd2cce4778376962b331458a8cd09663305c5ea8b97180d2cb66dd8da1172e31821dfc3c3077d2cae7078cdf06d635fa591c41f043126d66528d3f0daa) (q (ReplayFast.packedGroup 6 0x4341804067802e070c12a806706d248d2033c3d700cd06ee876846f21ed019e00b8255246a070c1b480170a3606ec7a18e7f0a42012412a923503860cf4177806726f61054216841f079622cc1fe82b5047608f42dc84e30df22d6461185750f6e29da12ac1c300920d0419e82552ba20d34a47825a869b070c0248301867a2aea155c8b1153909560e181bb00920cdc1a0833d2a3e09541fc825b9712551c1b4947b199109560dd870b0a42070c024833d05de54d41d586570c7d070ea26804883771084024c0490f9a06ec1c7804883770124a4b936b00921f340e180490d8e0eec9b28859079610dc12481ba8387012417387cd2bf60d7c11b897a80934dac02441c183d2424a086cab707a503be98980ef01e61192034ca0328aa0aaa024c06915d2005c2908eb12a3a01240e0833f0219070602480170a4254741b48255068601a47ab8831002e148412d80491d62547400a83d5050e16cc2d896a71e4a070c0e084611756127c4d58b13095611d212ac049002e1484758951d06660432024c0170a42547403480150a1a0ccc19c80491d62113c5da96c11356334c5a98cd104aa02a2024cf57106a096c18083d505de37a42d985b106a227ec3c1804880d3005c034850d0a42547432380170a425474034850d06d2005c29094ad00d2143426d8eb107762aec1ea83cb050e12242f5834d0a4a5472244c0172a3a14347588abb0d460eeca8f8bb509110d361a6843a8913122429244db802e1484a8e80690a1a136c323c3d706d1136e00b85212a3a01a42868369002e1484758951d00d2143400a806715760f5442c833f0b6616c460285850b1618e426d8c51040e2c4a30bc401080e1fa41c846099a06492a2f5cc5b08024c642de968a8a4b02a421d8ad30f0a1b4c1b68675297e35d2286cab70a3e3ac41e9cc992e5e19bcb3b425584aa03f4083434d8a162b4a131c0a903921e14162841104c6358a034c333002e1484a8e8eb100d20d341e98368869b005c1998521149e0ce45da89ab295a01a43e28c5913da2324477951d2d820d141eb8b4306ed01a619980170a4254747588069021b2aec1b44069802e14841998bb52a3a5b04758833913560c0403482ef0ee60d3400b8a4f062a39742d9854d255a11d2034c2ff0602148417b82952e5e2f6c3a892cb0b1657bc5518b1518f20a7c1ea810c802f005c3e68069071d12ee8d784ab222101a6592801700d208e225cc1ff1799116e1ec83d50dd110ee5c68b93167e2ac45c1439b85860ae4855438f91ee2fd2034c01700d21f3437487cd0842216421b833926c64d9411b82490d8e0eec1e582e706b206ee4be80a915ee2144327898f0cea27140dd8d9a80d3005ca4b842110b24d8c00b869b07ae0b9c1748343071e14842468dab0fca01a4103438f90b21a6c403848c86ff043ca4f43579002202c24640a5801e4f42034ce7b2a89005e00b936b04d20cf41a0842100d24c5ca408e7f07fa085c3cc4069802e4dac2108415066e0d0419e94bd062a0e3c03483cf079a2e1466386d918ae3024038890080d30c5400b94bd26d60cf41a08337084210541c7826910be36ec54d8b851b6e331c6c88c611b42212c5c4837506ae2b7425d839b0a9a0b8422590a3222a473448c8069014a0dfa1cdcc61049a36ec6d786091af222bc056814b0abe302422d8cea871f1cbc61683cb18c2217c177829507420e3a1abd54d0e320d5c557438f9b7630240548b851b6e36446d0884904a223a4214878902ea1f640db8d6f156e0e3c6d64017802e0e6c1a0931501ca520498b841f085a1054210833d1cfe0ff4158840f97122c521fec3cb05360bba1cdc017083e1054210840b087636ec6da8c61148e36821c7c6372cb1098e1318ab114e10d3661289bb16290b1662f8bd52d7e31a2155c8d306b10a5e8fe924105964342131c24f0c9d005e00b8c6d253239fc41a8263079a30e414b833f067251141578798852f1dec00b4263802e4a6441a8c6d1cfe297c18a877b067e0ce4063944504c60bbc3cc426384c60f2c1d1840129c21b647528c4a84c70a54132829b01aa139411acdb5181202a4b5f8d908393363c60396bf1b4906260c48c69082237aa0c4c0a90c8e34544c7898b07c223fc486839b14d23f0462f40f9a9020a6a00bc0171cba136461c8dbb1b6a36ac5c28db7198e1b6430083750699005e2018189039e06247a18e7f0876148418a80f913de21741eb8f57086e08dc0e48b610d46005c14b41c9ac5e16e4159894081f3062473f8521062a08d42d885b305560cfc351870b2a3e21b437b81c907ba0a4400780f90b0a119c2ba88db04c631fc31440f981f22bf20e4c189062a08d415586a32a3e0ccc19f85b30a9a3d0c73f843b0a420adc1e582e31b560724501821f071e103c0ea85ea855710ec2908b0516c236d460480a91b6e0f2c1778d91052a0e9211ac1890a421cec11a833f0d46547c57e4235862a16cc2a6873b031210ec2908dab166236ec6da86010d65062620187090e0e216421b823503121f142d885b317fe3014a204189831227bc1eb843b10b210dc11b83150a4a2d8419987090522003c97c8359052d062642c8437046a08cc9b287070e1210ec29084030b6216cc5ff81891376409c3f293a10f5e2a041998339060a1794b3586170e2e2aec9a089fd058a31220c4c5b30a9a) (ReplayFast.packedGroup 6 0xfce959805b117a36cc2ea90c287a316a406f8b891bc2207c91a8585199a1b6492342b1a302223c922424382fe01e412f83d504860464ae5894c84870f540bf810f00f2097c12188b325ad05fe12f817f0b4e58e20bfc97b281e25ec2ce811b0ca20ec437481ab2866097c08980e901ca119407380e3290201e40c9949102fe062c0f086432be65ad4158854317121edc46e878719c50ec6459897a87030e0460e43af901a200c60e438187fe2012185d1e724e243a43d5926c8393176425141b18bb2163a0bfc82f00f301e44e98163818e365a0adc6ff017501e60ad85a50dd2274c0b1807902b60f34636938f09ae506c20a8bdc82c701e40c189d304be1bf44e4807882b701e40c1825f13a6121c1e893cf0762282c15282f31e8e26ba03cc07929a6005c03c93e7031501e64e9830b06760fcc2d185a518da105403c86e917b901e60bf830b082a4d9c4e9833507e6299c63685710ade058c95c85a50b460cec12f859902b6050c20580a30a9a064c07a82b705ea4d5420683af070228145ed86250362139402585b500f236ac5618db480f301e40c0c181039225020c0cdcb14fe371203cc8ad158a110c03c90dd215a43f4a9d89652b6501e6238807924f649546e695b282ff0fcc20589d3279e05fc0c085a3061631b420a8a0526aa11f4515430b87e60c2a37ec16301a10fce4e99519002e16641f983d513a6097c2d181a708b604ec19287eb1c6a3ac454c8ae11712339c6708cbb188a33a427a824f16f90fce2cc89d32a320f641ea801707e603542d1818b08b6145c32181e129362adc158879f08d22e2437e8a5a93fb00d4abc49b58e7236f240fc81f19bd0f26a4989b519820f2240fccbb188a33a4673881f19491e1e6858029063e1e1a4fdc27318cd27c6177827518cd27b634a886a87c704f41f149d38b4625ee12f96388e1b20e4418870c80eb342c3c3832900e90f8e04f85d507c5250663786031bd524065a88e3e91d3520498b8a9891bb524caa988dc908732f46828cdb01c233ea40fc71f103d13a66a0884309d2359246ed28324fa469c4e991ea8c43314c31048ad8152372c6318dc5109222b2469c6190431127e2ea849e912f52248ec482f8d4220ba14fc29f1bc121d68fd957490a31bfc317484d8b962fe20fbc6a9160e1eda0b3c1f702cd20be0f0877e903b490cae18af28fd318fc51947d78c6218d431b8e748f531ea43cccbc715a11e163e193f8858b1f643eb8e00839318043058c68831302a416281c9031210444288dea8a1b05b4a7c850c8e0f0b4416e90908a071c1c281478397321e0c87c82d521551e0e16f82d323dd1dc640a87808ed33a44b4092d913f91d6e2088dfe8ea31dc4400880b14310e2e06f838a8e5f1f045f247198d2e298a384c41711b91b1639486c48dcf15cc6274191847a064235ac27914111aceac98a968ceb0d0454441a39066068a323c0c7156918ee4078768893717e424d4629808620ba030c69d00c101b6119806c8a17142c44b46219ace35842fc8c548c3710cc74784308bd710cc218883529ad164e2b28c9a8a4b037caa08d2e8a1b04bc2c944db93e2598c1b69668891302b45b844839a0e074457a4475862202ea223c8570c26120a207c0ab1a49100673d8a3487f340e495481830c750f4e4698a0706b9065e163819680b74acc7ee805a87732bbc91f438d8eae0fbc542437fa4861fdc91f434f864e39fa180c5652a5d08e65c28db706da35ba10bc5a10a4104e62c485870271074e8c1924f0bfa48820e7ce1f0daa3882033d531068501662018a8080af186ca9840498b1a16c200bc239039e012400b92352a3a015c3e5806700b104ee71a86e680cf099c28a859b1672118c2238019003603940058e7f109a1f8cb1581d280b3015c3e58049071a0d3a02bc1cf002e547491a804900ae016409d830080b3073c00b8057034e012412f951d246a016419f83390682031c087810d1986523c5c482171e860f3459e840116290166a8e80672469015e02b9691002e073c91a951d0092015c28a8267290204ec02c4057839e005ca8e9235009216c42c6834f067e0ce41a080c70222043c08684030a2e11845028c6d149a2aec520948f0c522e24304805717a10d3e3bd8048839f073c3e68049039e1a6c47b896884c7215c95141cf839e005c0248eb1042e39fc13294e6839f073c11cc239042f31b402441cf809203d400b8315039e31b41328a5f07ae0f3c19e8341066e556ca409317262a38d454c8b891cfe160c6858029069e1f144a241cf8092098c1a082652ab6520471a9317066e0cf463680f5002e0c541bf877b042e24a473f81cf171201641fd8d0b00521a5c1a7c041050223244778377068e3abc1a7437fa62e520413283519cfe0ff2131c04904ca31b400b929926d620cc41a8351067e0ce40638e7f017e031408794451e86098c1ea83cd167a0abc200840e84c7100c9b585171e865114087826509ca098c1ee8187064a0ee41bf85b11506529a1dcc403291e0f4c1dc4263a6d60bbc1e58abb052a2cf403a840104c50f4e03285b086a301241a6d36b0ef50c0628a95ae84b70434a9a4255a51a11bc93a406784be520471a800b0c41012603387cd0092019c34d86e10d6a10842178b7a838718dca544067802e012419b80671d620434a8e8369002e012419b80671d62)))) (q (q (ReplayFast.packedGroup 6 0x2f4186446ba5be15c4b4e445b8a06220c5fa442f8f22275220ec95911ee1a6cacb87951875103635b8ade87ff210c67343fd8d3628a21e8c6b719a90ec62a7889487572d24acb439b80720a021c6c03318410d463e0806084ab120412a434fa442431c16b91cc869b341c3a484a286771b143f3430b87560aba176d11521060b5c89e42b589c6120c575415b8756056a155c0e5145d0a6ea4782aa851b0d044b9420f841233620fbd4bb01ab07dc06a418981be4d4c0c440f98cf219c206ac20f01aa005c321962104ca0f2c07c422b883e05aa107c20f04550a26146829b1a6d083e06a820900f20d0454840d581aa1f3406a81f791ee005cb7541d3ac620d1c59988d48323037c3ba40e19b2636f46e080e11ae1062643a8bba8303099c074851502310506414959e81ab07dc08d80d526ca0354063818a81ab03549b1814081ab05040fb81d305de204c404817701aa099499a83fc828307dc0e981410302005c13283cb086e4cd499082ef01aa20c4aa68191080d06060a081f703a60bbc1d18265266a0a220a0c3cb03a605040fb820f29760bbc14a92e101aa0eec03c80f504ca4dac99a8e3503022aec2f484e703120c2a107c1d3028207dca5d80d505de09949b5933500be2aec10741418796102c0fb81d302821094132842f266a0bbc06a8abb150a1fbc08c80e91d620d520a0c1f703a652ec177827525c20354a31807904ca10bc20a933526420ff402f8a37141a1fc40a0853b0a7e16ba14dcd3d0a0234ea146c29b05190a3e35d828e853713ec27e8d64851b351c2838d4884bf49048ea90d10f5648c207cd31701f107de0fb822b802e089a0fbc3cb002e190c115948103a60bbc0fb8265053508ae0fb801703a604440c582ef079608ac007867483ef4c5c0e9801705da07dc28b80e7031604440f08b3d156e409c2c0422baab20ad4360834e81f303e417741f7a6d6074c28a81f701be0adc07a82ef034e2514b97822a83ef1454146818b102620240e982ef052a07dc3f483ab0f72097a0fbc51503a60bbcb978295128a0a340c592fd1012078415b80f505da097c2cd85a106321ee454a947103ee08aa146c26703a60d04a4096e318da0d42144c42f0719097e05480791a3e34bc5f889e31a4508ae91a8bbb0cbe474a109d0c5215e43dc84d86672209083e13a80c5017e01e42d88711140a0ad4360853883f720ec115944483a7546406141a78ca246020cecdc90b6505662c488f081870d340619481067a1a8c97e92bb0aea004c6ef818b03c21c3c1b883270df2161c60040d180a62192061c0c32902084caad82591c6a57b408d40c3a976046ca40827300f216cc13385150cae194408980170c861a8c2a085832576377c4c480130c7a1edc60680c301be0a2491a8daa818734e4651870081271f040d3407981a201e412f81d30186056414680d103a602f4061809308060672049c0d103a6083c0fd828d00f2024c05e80c304be25340ce896b0d1213b4a4a88f10f821edc552428d88b6024a0e9c09307621ba427687cd01a24fc4aad80e301ca250a049c3d103a6024c06880c704be190ca7341d38126034403c825f07a2030c0e9839b02b3056419d41d3835601e40e987c50efa4d9406841d3934e0a3406883d1018e0f540498eb10186100c03c825f032604649998daf141a2b84354813f0db2074a146c0d107a2031c1ea809300f23ac4107828d15c246046d743d18126046a0b1c7c52d39024e06881630125095e20e8b3a812703441e8809327e203a412b409387a2069404943d181a24fc4a408cb8867728b419d439b929a4fca19dc6291b9e2b0212bc33b01a205640af825f27e2520463380e301ca095c525851d14a60834144433b81a205640af833a812703440ac815f0676024c4fd89f086770344063878b18cd090e1cd87da835f22c4a62846a834f3664a8940d1934e0f4412180d1034e1ba40d780a70676534a1f9c901163d0f460d7938f034e06bc0688c6d09ae105458a42438236269c121438187322b32158d15518610a26089854128f5090e0d7938f035e034403c825f0a2e4b5cb1c80e9018a290a0e4c4e3013e072460e41b18f961ee42718319013e06c20d7c01701a1069e12f94b1034e03a407380e501c60904068807904be0f540d7938f26aa16a4121804705121ad495c92f505620bcc9d188f714a90ac615a972f0d82430a121c2f505d6073e35c9596834f0344a2e80c5034e11f405f83d5033a01e452141a781a2069ca2e833b1871069e1ea82f482ff340474a81ce81a3269c121817f26fe034426b840b1146503c121817f00f21ba405395c9034e32cc6558c41196232bc65a8ca70ebe1ffa0d3d40f114618b406f92970efa29ba068c17f04be069c158804501a10ac612186e90562035412f933304860f3454c83811712327a1c0c25f05620354999824307020f3454c8b8901be29721c0c2430dd10ac6121817f26fe090c374817f021e069c12f83cd090e0ac41c0851526d6526c64f8b89117a214497c4381856205fc0d3832504be121c1e6824300f2526c3748517193e0fcc5c442b182fe069c19283cd04861ba408781ab00f2097c06f83d10b3a145432b86512936119491a82b1171222f497c86ff07010ac666f8ce3188a181c15843d182fe069c192825f090e0f3412181ab00f2526c374851707a2) (q (ReplayFast.packedGroup 6 0x37cb0885cf24ae1a9c45386490dc103ce05291dd012a480493090df01e31abc3d888c710ce231495e86990572037c23c8529277e16fa050c0f3228612cc050925f01ea551a050c0f3014a47748a1809524020ae43d882010966232492f88ef014203c4909834706ed028605291dd012a48043d888c5257a1be415c881b0142484c1a3961124ae574438540a1a59e02846f08e2a81e702948ee91430072025490082b901be0ecc34c87b11ad62334909888b016e03cc04280f10ee638aa04ad22304c202548a183b381fa437a173c0f52d310256911809524c20b9c398925b04c203d452c83938a42005ca0742e7812a498405291dd0d26488c16880df04fa231c433969324ae018c36190df08f211a417380171a450e36a478ca506f70ce408642e785ea2e42130d0df04c2025405291dd24c2488c06f8c1524ae131446488ef05a20bd41bb83451575098605291dd012a498491180df182a495c26288c911de0b44a47834506ed096e46488ef06f5025691180952286437c07e80a523ba0b3c06f869904fa233443f888b124203cc0c2925b042a495c03183d0842b014c2388b9a830b11dc73440f3a28602948ee9259040225e204ad0df071a488c06f80a523ba0b3c04a834125fa497c97b8bfb0ab6181c8c48209189902561c6847124ae018c04a82e7117a523c287967506ba3cb419a862e812b11c492b80630d7211a4b97838d2446037c92892f52a6a096c0798095066a06148c4890304ca08520c2c14303362fc49de818504c202d21c6c69b0d72565c2f789da850f1f344ed416f8d260b5c239805307190296052833d02de02941c9925104e600ec1f882870d3e05c42f082e521be4aec8c492010022488c06f947101fa4c0443d8887016e5524044921324b21c1418783b3147a0d7c4b7894d2cd10a1e93090df0d220fc41c9925105be11e414391890336299491143f181460294259820124be1a8c37c9598850f588c052c0a50726494c91180df086210cc9cd973f046620c42028aaa814b02940b7d5192285029686f80a3062a494c1c99251014a0ccc911921301fa0b6404383f1050e074c90082e524c211e40b7805324ae2f6c97a825a82df021c0178b9b10ee21ec4408887124602cc0ea81e52312277c4ca854d023a05ba0e9c2d900a222a41a381d30ba223aa1f8c6a304021be44b48b52814b0ccc18a9213005e2fb4aa4888d124622144769253072649442bd926124460b64454837724020d1417280a5288d0e4e91190df07264984a8c914301fa037c23c83b703ee005c5b543b7802e50ca1c9c2e9002e05c2196c5c92bdd0c9634f82e928450c5e68f8d231a6634b45b3857f17e10c063ec84111bd9076e05d85c303b6086a158c855166e1e32081c40302050a6e3a783f90d95090e02882bd0719090631a86331c9d08ae03b8bf082b3056405a406580ca146a097c12f0649083e1db94a683671a5ca918282835f1f14a4541a18912350a0c4c079031219b20b6cde10a3d0576339866f187a575a09dc07903650466121933081cb0fc421240e38e82048c53e40c981b21c7c1b6850a817b07ec47440278df20cb200ec01d080606241328079086e217401380bd01c603940738a0d0d6a04d409d40bd84ca044c05e81f5062d009e132801d086e21742018189004e283408c8113041e0322013c265003a10dc42e936b00f211fa00ec01d083e0824a0b802702da05740648265079e23a451d416d84ca0824089801d0312283433f86772db61472013c07904ca082408980e901ca038c98b841f282e00740c4802702da283433f86770a3a165c37140278d6a009c09a815d153e2e3c1ee8b89274610ba00ec01d198d04ee54f83dc819301e42d7406d84a6192c0d0401d8312099403c801d0ade5634ad2816d0416032498b80e91eb606ba00ec01d10be372413280790826520400e8dc910be01b437480790312145498b81af07ba09942ca839302ca585491a80e30ec204ea0d7c16507ba2e542d7829b294d05962b294f88277005c06f86e905622c0a036c01d10be01e42d0816b00935bec6cb401d84ca01e400e804910ba104c02487c50f721f341e7885d003a13940c48265077601e498b9315047a0904074843700da165c286816b0456160c08ad365284101b6132814300f204ec1ff83fb246a037c2408c6d17c62dfc0d78a13165e1fd46864049803a062403c85b10b660f74180818f00924c5ca4788b104f205942de404980f2043c0368324803b01e499a801d0dd216c47588049291e0624132807907ba22c413c81330b7a28343fd8114803b06241328079079e1f3424385971d6213b400e801b0b72045400c84b889db099403c846501d24d3433681f50c4d121e3e683cf10ba050c1dd807902d65bec24080df2a39083e03c820f08060592240c07917be32c46508caf02ea06ba0b2c079031209940b2815d07ba283442e81130827083c21b41af8a0e104a0c4c01703120356a5d80d5161e0c220c4c487002e120403c83dd031601e40b5854d0022010c98b949129020994aad8e35008e004c00780f526c6216420c881710124bf45398b8b178a06bc5c495f30312329c158c3c9056106265c48188890f010c240948104ca556c71a811b00f205ac241c5a10a2d06263c3818889034d94186c017031505960ae816504ca01e4506811300da) (ReplayFast.packedGroup 6 0x5aaa1e9c69502461d04ae043ad93da10f21cfd51d114e43321c6c02f0e450e2627a960e82631e843b2412f8086082c1c4847f026204bcace43898416010c0d243778d225a4a1b7c2750ea10a76418829c8697027c24f40f7813a03da189c34125f9068e41f81a286232aec17a42e792521112153c9e707a50a7641d831084b34dac4524257867e0bd20c2cb2d1b6905be57f8c4d27be2d3a04ec185013a099c12b818b013a099c0c280e702de4ccc08986510f5e160212bc3392dc502760c2809d262d07362c580ee813b095c0e68185013a05bc19c81110556190c12c8de10a2d096619c95190df65bac20985810222039c15983ad204d095e99a8184848705848ea4185830a07360e6818a842332dc6218be319a6334438f824b1ad9074e00b84d6839b005c19b84d6830b31b40c241c587121a2c1538390830b05bcad487af134902769b2948d039a096437d8f99038a0614a27809d042239fc7a1818b17ea005cb1582f5023637ec328862306262aa412b86c9255204ccae693a8830b1bec0e28f99289e0d2a0b7c6a10df625a20b6c26517124c5ca408aa881572e140558c6081a3215c31c865a8187131caf640578d3e0dda025c04b2376015c23c909c80af0344061916900821a648c280df0502231c433804b2376015c8d495010f4223344908adb0a9a2314431909d02de54240c995d480af461406f80d1018645a497b816d2366012c8dd8057002e427417a8243071a36a425d416d809646ec8c2839f0e6236da025c057018645a40208699230a037c0688281119a248443f869b213a012c8d9839f030a041497b91110b7e01f4253834122de014c8d784030d7246a4a8f86f9053a134c1fe404ba13a1a6c02b8017018611f402584712352229c35b82eb0dc2142422d404b80ae005c173918501be03440619169213a1a6c02086990502233443f85bf00fa45bc02580530d721d4c8d496ef01f5015e0b68057236505b60e980d1018645a48c280df073e142c97b405783a61a6c02b918528e2030c23e831b05961ae417588a302d90b2e3f080fa83a746ec02b80d10186461406f909d05ea074a02bc0d1230a015c5a341d388f23292068c0c322d24614167909c80af07dc15b80572366296488884c101a2461406f8b6d01fa4272068ca592222461406f84b30882062c29091b90c3a34a202bc0c322d2461406f839f00ae4bda061d51901a2005c84e918501be444407e81d305d2030cb4a91ba83a70edc068d09d0d46461406f919901a2546488880fd059613ec199833d22ee469404381d322de276c9e242cba8660dbc06886a305ca140c8b7918528e2037c17b82ca86df12f40689199213a1a8c13984ab096646bc8dc951f264a1be4403881109f608fc35940d1a13a46148cc82d9006a037c8dd84790a1e0cfc199911122ee03f413780872b1211ec279916f095612cc8d791b91b5246a4029836f01a22c2c2bb811d0a4e153458e91b68a1f46ec84e918523320b6435180df2a32444407e850f09e711e434884f28a1f12ac38786f9235d1306260818a80af12c425384af031644448d791b900ae033a1ffd53f25ce0ffa23dd1b3023611ec53644f3a9d2001c36644bdaa3244421cfc47721390b2e1ad9338853b037c97b84b12aca4442121d16f09e606fe16586af00a200cc25e88c5257a0a744638867119a21fc34984792cde01f41cf8243109e06fa286c4c72ac9142e2539325235d140eafc917689f70c5419f833305ca0cf48c2911122ee45bc8d280fd010e074a279c0df230913b637c85c91ef22ddc01085490c7a19cc408951e863b2facaf484e310720c7219dc33b1501136634d95fb0dc230fc73f44c1a6ca29ea212c3270849019eaf7806689730cf4199861a88cf1a8403186c308d2162c23382750f7a18fc345874b0e9e244439687ac82c715c40d5816302d512263028b80890f15bc7484297852e285a240c20b0ade5674a88447f8ade05a220bc6cb1f2a105ca4540b9807602e21abc6a106ad0c6e34d942106361b82070cb1101c110d66918d2716ce347c69784f31a5505be84e816f2351105e20b84d886371f1c3da831a885f1cd49f141678262059a209c1f705e9101693192710f4e49ca1ffc039063e55221fdd3d318850ac6158870a861720e4419817706150fe655f82db05b243aa1f8c8150ada29d479d94210dea558c35085c30dee1f7a0b6cb65281e05b21e8c0a70d7204aa0d2c079035206945e443b38abe21021bbc2e5084d0af606f82cf2ce5055e1698156857303d418a8a05009659ca079c2d7135a066c07942618d3a55ea100c69700660b4c14140f3a60e0202052c81706110286aef95832bca5424260955e812b080407a80a523ba025490080a124b6437c130914308ee1a6402882bd01e655d4a7485bf0a9a12bc18a948724bd098625880ff137d080604a920121be014405291dd057a03cc050925b0d3211dc10094e9020a488a100c0a124b612bc25384b124be496429e914281e7437c079820124b2025490080a523ba0af48c480a124b611dc346855b2492497c25885c92a62450a100c095240202948ee82bd0142496c23b84a7249103ce91180a124b6025490080a523ba1a6421a90de8143488c04a9201014203cc1a283471f32484a079c0952402437c02880f30d3602948ee87b1118a4af402086990572))) (q (ReplayFast.packedGroup 6 0x5cfc06280bf13ba12e43d440e180de135c3df40c5881602fc03784d70a4102fea07806f831e371c037801d1376368a037c3df00de00741c3931701ce00a43d083dd01be02fc0629471033223446a6854b26c5031605f838718da372a05fccc900521b5442783df00de00741c393170146099407387a107ba279c1a280df0fe63494605962b018a02fc0708c1718c606240c38a05049629046ce8dc3093627a43ae8dc526d60604a0d833506aa1ba403b821281c309946f482a9106a52e419a843680df332403c834880530e1c054802900db1f34b86402981520b140c7806d070e01bc1d282c100f20074073826703021684684972f0ed602fc070927f06a600a45eb8c19042a1c02014cdab003a0d1406f80770e0200a40dd87b30b6a18ac0e08c89191a320436b85f122010e9600e80df284a3492162c387003a063c1628d1101c10b161c393170039038600e9445066a297a037c38700de168466f8079003a037c6538d0904ce039cb158c4717ce33bc3b5814b0e02166c077406f870e038467b801d01ce037c653962b188e33c43028cf310965114a2882f700de3372070c3871a220072036c06d01c20b141c3ccc906932e1c1ba8dc6858b215400e896f18da4d94132931726c63aec15581fb1515040e053832f07f1038606f80e11a9501b6a38806d01c3399467a837518da2eda036c01d0e4e1caca3889e7002e1db200ecb1301be349400e806d018f031c070406d80da318a070c41f020501b658d8079181652ec0548dc7031e31b400e806d271e2ef46d583bb0796372c369884f01c20b146b88d931b861c7c319844481c316543088dc90a2a0382036cdc518da372c1328d7100da364c1e58431082a2ac46d1406d8e4a263c4e2871f1326262c3028631109e0f041a4878902ea0e94b5594e3257e10ac03686af0da21f54461401d81be349400e8c6d070d00762798b03099631b420f94bd1d16007432344f381be52ec27993650efa063c0fb8e8a89e752ec03c8c4d17ae32046458c6d191a1d7c0b5877d2822012a265cb41188d0e1e0ea8079042a01e40b58265070e012c50d94b116350e1e132877d0e6a52c4b868ebb0f0a0abc1608cc8842b302c0e0c14b1b7d03a607490d11c3e070408d8b9d0a0a381a0e0c0e9070e062c18a833f155903a670381c11c4603a486984b30952420c86780971d4e559426582e70316435c1a087f7219503a63288e070382388c28b8e1d0c02434c316852101d258ac0c541c1838213cc841877b1c0e2e74056936518e907069b2871b18ea381c0e09083015a12b45ce8215219d070625490cf012e0854a4194570382432a279c3870a420e1c28b8e1d00f2306c1298e1f070e139404e8ab716fa360a1c3d0d11c0e12bc25390d3219e0c4c40a9531088e38742808e1e85c7131c5f042c99046426a160cb8905920b0416d8386858313cc1648b89056e42ec16082e289e70b245c482d9070f2af415b83b685930b2415b8b89070e0b8a22dc74d12290e1e16f82c723fd0b2686a8b89056e42cc16482e3876e2af20b2c1ab02c90a46171815d05210c161c382a50609107609987dc857b1adc524428988e259e2113d637135d063e06f8d2481f7425c0c791a308f203ea0c7c18f044e467c07d84d908e2466caf687b50f8e133431c8b7a844f089c07dc0fb1b55089e23b9096831f45ec06f818f233e089c4be81d30511089e6e4818f831e467407d917b01be425c9b585170a4212dc04e91752a7e24fc49288e3119e24644e6857b068e468c8b6869b084e015c15b827d22c9063e84b936b031d085637c81811bf65594b0a418f81f6145c263971b233503ee84b917b01f60adc16c82cf23160edc8b240fb81f6063c35195192646304a0c7c0fb22f6037c8b2827d119a21fc0c7910d182603f425884b3042a467c8d080c32335063e1138a5881f713cc27a81d30672459434c917b01be03ec8cf8477094e12bc08285bf233a468415e8b5722da1be4ab2952900a62adc8cd953517b60c4433e818f083903ee19c917522f6037c8b2827d118a4af44318503233611c4029845b22da13ec8ce95652a96519425b95e523461a6c3a980fa8a0714348ce84fb8952551c8d044f5a2f6037c8b2827d119a21fc8868343182603f42588215259e467c263919a89e70cfc8868c13096212cc8cf91a10ca257b426593150a410c1e0568c4480d30bfc0344305860e0c1443741a1968a0684626442b88562682269c7c320b9117e92086ad2461022e92791832422022c91043af8f4e012a0fec19b03ce05420b9c74d1f4d04ee328856d027657b426784cd018619442b685850b1a162c22f83af02e6134ca8581fd0b86100c40186230d422ff2269c56d0ca2030c2c295ed099a162c1d78173099e29aa1d7c3af2bd5130641f86512bda1334861413b8b5204ec2d544bd8b0a560225dc7590d550f6e0cd83da893f5394009964a835f15b40d7446b8f8a11aa161c4710586171423fc9e10429111621494ce87fb014c2388ad484e316142224199a8e25114581408b8abe1d04018812304e220f42fe83b328ea0eb40cc8919109223cc04593ef286a06dc1fe447d8d064084061901688f700fc2af83ac88b7014c35882c32c6111162b08b1d0042144a045c04d01162182118c1b7283a35e403789d9132a013411843d38abe0f4a1fec5c71396) (q (ReplayFast.packedGroup 6 0x1104255892b0b922e8407e899080d70c54017800d00d6023c199833d1e0e266c7d48fc70166156408b40b38d2a021c4cd80b3022f551c7ed40b988de10f405bd2ff08a902ce0f584b30171023e035802f001a3c1c7b3808f016612cc7ed40b3aa8e266a047c69700720c544a98fdb1112266c46288cd124a2484ba8844d1f9a15342a984ed1fad01ae017806b001901ee03d8ec705be3e1a03dc2d505a63bc2035c09d01ea0c54783899b1f5201ac19e8f6700f63f3437c80171f862224466892113d63f6c40d951f17ea029c7ef87a7254a57447e4407b8c6e12ac1ff406b9e0e02747d4808701ea0c541a1806b1f9a5c7449f888d007612ac05b406b8d4601ea017c00d005e01ac19f8341011e266c7d48f671f8e3b4401989b3118a218c492971d1f9a14341548fc8811f01ac1a0833f062a00bc318808f002e0e4c4a489471296222416688c5124a5c744959565156e5a445af867d16b60e3c12b408f838201aa03dc6f912d101ae017863114b2062c03586f92aca54c4992870f0d46023c06f8ab700f61c544bb8d3b013f11e44c8408f933601ac37c870f0d464c94ab28a590c62143428a84131da248d47ef8f6705ae339a03dc0df0a2a104c7c48d6480d7296404f810f022200340c586370c6201ac7e680df011e01ec6a785151ab1023e31b8635011e14542ca8d50811f18cc31a86311aba194c6b0406b94b2027c006802f03161fcc318806b011e145c55b80b301be359468c88a306d607dc5a340b38a9a3ea4b8e893b12c62614ba980951fae15847ed408f8c8618dc31a85150c3a16542d08d511c72384cacb80df09521822035c10f0222062c32180790c6e18cc03d93652936543403585152bba39b47088e371a9e184c254819080d718dc31986311c3a2c246498e49186e356422180df1da23ea479e806b011e1bcc0a2849680f707840c581870abe154c03d8f3d1eaa2044a38813911e1027e4958a5900f2003404f85590aa6157c4b8891d2bc2267a04fc02f12925c7449d898512c626a449f88cf001a062c3f98a5900f25d4c48e809512e20c4caf08683133e00fc3b289b30f42251c26c940d03ee25dc3d3894a812b18cc31884a90c1901ee2ac855f1eb1012e2378454801b0034797802f1f7e50f4489800d1e5e3f8c06f8ef50d320b3c10a827d2076231428689252e3a413a017c09d06722962006c225013e413c48984b320e60034061903a801b045c7c584b320e6027c8278ef5005e014c23882a9125e220444681bf1f7e09bc043800d058a0c541988fe320d603f4092812d00f602cc0258095032607549c542c58d464c8a0dfc6a30df202741998a7b19fe1c4a08bc09f209e244c08b8fbf2a5a40ec77a869905fd045e043831f04d6027c8278ef509661a64839833120d6045c1808ef5122636a475384c71f4a00649d181bf20ed045e04f904f1dea00bc4898555024a045c1fe8051058a40ea198c913060715842764117ae860494b1a409f8956089204dcea7098e026c04f81170a2d0c0681d82ff842a3f8a162cda91f490aa631b863500a611c422b426781be0b3c1404225803a3f8a10ac0df008218dc31a82cf00a611c4140845308ad067ea228413055d01de03980771122067a109c18b074e1f3a0e0c34103a506ee23484d512d50666a5e8d96831f212ca5a418980be2a2a0c3c079150e010c089414183ee1ba2094d5e500a604a208bc65906c90386af380331921026604c942c80c31f042b18060818f32b46588ca90e7232ca062c0df1a262dac1b68d3c817f02a45b38d231a5e347c27f8bf080ef09443e9406f8846007c0678079017e332460580770f9a332400e806e817f108c067949b003e1b1c211842d10b233246e382c10daa02a41e78a8b03f61c0a03bc01f00f2007460586e900df435403b8daa803f0f54605801f26ca01bc05f8dc726ca318c1eb80a9109e03146df93a70eba07da062c265003a16548e08dab1b8214544da40bf87ae02a406280bf1b8d0316129824b190d02fe1dd801d1b8a00a46d5406f8796364a014d33b0da6141c0a0401f8796364c1ea8c0b07ae02a46e380bf170d00760c7801d003e00a40ea80c709e5007600f801d18da00a450789bb00de52ec6058d930152372c6d187d91b8e212c07082f704ca039c63180c5022e4dac6e240e18f1210a400e80e7156e51141ac8dbd0e2e0a5431b8686818b007c50e801c803f01bc0148c0b170e03141eb801e818b00a400e8a0f1b2602a46e380bf89fe36aa037c02907aa01ba00fc0df003e3a2c692401f80de007c42e80be803f01bc00f80bf9816503c014801d141e02a46e28d9312fa209200fc06f1816318c00e8029141e364ca078dc5170e3c0c0c78b5b003a10e411b8029003e1b7c7a18302803f05d40c78b5b003a26ec5c38439046e10cc60b940f005236ac1128073017e007cb0b833706b902fe0e08e4b16aa0de2037c01d01be01bc4dd8d2480df037c6928e8b00520e8442c88b300f2372c4be8dc51b460c04631402980de00a43d0801d01be02fc65387bf03324c5c3748331014d02fe05f801d030e038406282ff031103860378e8a818b06ec17b818709ca031405f806f00521e845ad80e113b906ee0c380bf003a062655b8516830f007499a838681c31ba408140c5881602fc03784d712fa0074205806f0c360bdc07089bb2736) (ReplayFast.packedGroup 6 0x1564003801d1fb5001e00686950072000c08585530fda12ac059806b0c6a18c4003899f1eaa19445788e5101f216147ae846f1e91001e01c80030956001c4cd80df010e2642017c01d1335001e01c8003095601ac31986310ca23964057865125fa062c29093d700f24fa2001c039016601ac017800d1df2000c2ac8f27024e00bc496800d00d600e40598ef90006156479386510c623cac75f8479000e34ea001c92d0c62000c79386510ade3564003c0df1e0d000e31b86330c6a18c425480031232247c431892512ba2614248848f2ea6183400386631e461fcc22e80b91e29000e25486950c6e18cc44a844d1dfa000cb1184911e2624ec3fb8985012902be408818a807302cc01c806b005e003478c8f4d015e40a449580bf208e00ec32892fd080603e482581910c6a18c48bf89571c4d02be01c892b001a01ac0178f1901663d3405f90470c6219442b781390806405c07c904b08de383469d80af06422e8c04e8fae81f31a6c0c586431bbe0b2a05fc9eb1232218c05f902905523b8205fc0bf0ab227ac48c895d2ea6410c3f980b99e763e9a059c03900d600bc00686330c6203e40e981f7006e02cc2af80b92052095c82389eb0966045a12bc5e50286194497e847d03ca095c06f8fcc84af18cc3188d611ab2234c62640b3801a00bc035803903a61a3c05981f6844b18cc31884ad2e8907de0e98f1903ee232c49d971d1e0a1bec78380df0e1e27044ad41f78c66258c4158f23130a23d444e89a90abe00fc05c8f15031607843f980951e4e4bf478983d31e1604fc2b085852751074e0e981f11e55074e2af81d303e2412a08bc117123d07c634d96eb0c86377c51f41278d36136418d87b50c86377c09341d38d2a042a08bc1e70a2103e6496892b0d2a02ce2af810a807301ac017800d007224b4992897701661fcc05f897101f2078408b40f9807602e446b80f9123e277c4c840b380761be405989710e263cec3518947022e02e446b899b01f2232c2dd41178abe154c4cf95c3123903e64b19753022d02ce319863113d612cc2ac80bf1246247c3fb88cf130a1a0c30781e7133e588c4a385bb133500e637c806b005e0034b7580b326461a8cae88038817f18cc31889eb09661564b7440399e0e3f7c7b38fc9007211bc05c917f0a9a15647eb84ed1fb502ce03586f90e1e574435180df2dd618dc31986310166354c6b084a31a0e145432b865900322d949b5843907960d9c17740b380d61be438795d128e2037c31a818b0fc602cc32b8651088e02ec07c8515017e2dcc6af836d1a2e106457a40bf8a2a51c43f186570176037c2cd859d0f3a02fa07cc6370c6a35442c38c50816701ac06f86311a59021e044975125ce0e32035c06b005e0034043801701f224b434a810b1256074c4bb801d030e02cc48e97530e7e25744dc87670f421362059c02f129624b40c3827111ae02cc4c841d381f2021c017892d001a1a54085892b0076005c4a5806b0172235c00e81872832045e138891c821712acba8893521e103e600b808700d6003407c810b0076007425581172096400416d87a70262064623c8ee082631a5421e9361123619944934117822e03e400680870076042c00b8191201e02e40984191822e03e4085806b0322074c061903683a702cc7784191822e0034043806b05b61e9c0c880c328320c0c817411781f201ac0068087022e007425584b30806042c00b802f20de402c82382db0f4e1be40c890332a5a131c1a186a303a61e3438541d38c6e18d43188e791ce216547424117867a042c07c8017010e01ac00e84b30956045c8058f6d2002403c2eb846f0263030c7fe411781f201ac00e84ab09660cf40858087062a0034098906f20963e1c08b88c512ba5d4c1819066826303e4035801d095612cc19b833d0816021c18a800d05b61e9c0c881311eee3e0c0618f7282630b6c3d38191003a12ac259803b104e08a4410811704fe27d446288cb0cd21cfc46f89a90eca1ff44e8890d07ce4e4c7dc8fb51f5e09c47d6410b80d6021c34d80f9002e0c54006801d096612ac085833d03a6402c8238f832a3e045c3f988091026232c24689a90261074e34d881b09b2051638587b50f8e18fa085c10b13b61362085c403003a12ac259869b2016411ca8f810b05963bb435b80b3206503e60a281d30dea1bdc07c41d3828a005c0dfd40f0d3625a42904145805e021c79581450df21bec78c8f052e3a249448c89df1d7d05160178087002e3c3c795806b05b606fc3518efd028a197a0dfc01716b61c2a0c8c46f15c611520c3c92d096625c20a2c4791d7d021e006802f010e01aa08bc697059a0e6a043c559010e3c9c00e85590aa6418c4b884ab208e023c819801720163bb4059c2d901fa11fc154408f8b0a0b8a043c5530a9a0c54043892d1e4619442768f19011e3c14b8e893f126e238c47089cd068e3c042fd8f1505523afa047c09d0a41021e2a9854d010e023c00e84ab01663ed42768fae81670274aa3408f9292247400e84ab065a24aa043c5530abe156434a854d062a00b4413822904462084043808f01660cf440d8117128e267c2db87990236264407e8285115607c42208ba8822f206c00e84ab027213b408b8f548273206c7a68117841a545a059c683203a13b400e84ab202d023e2a9840b03a6551c48e8633003a))))) (q (q (q (ReplayFast.packedGroup 6 0x16401786330c6218dc0088e7d098e000c2b6903308e23bb202cc6330c62004472c8059030d01de1978ab68023004403b80398006205419140118c62004418a80bb0006049c09d8e4900721c342ed413b8c6201ac03b8bef00f230ac64380df001a052c79e412780220c5401380028177000c0138186802301dc01780030c6a18c40088127190e325c63d8a45189a061c22084990992076c3508c9301765a241b7833a824f0044006806b024e04ec00e8fdb03ce3cf209dc06b000612cc0c3902109322c32093c00d00d607940f58f5880ef003403b8219000618cc31886a1102e049c38983710df250e410d4127801a2c8c03bc003102a179c00186190ee1016600186330c62396471684410939004628b802e801b05ec008800d024e061a006c17b03220164008802f001a2d8c0b580790a41003602c86310322004409d87d11c0605ec724814300061d744138229044620847318241000600343a6817b0276007402c863115e218dc71e8135275e06440088143005a088c116822f2872071c0af883b185607e48118bb300ee38320fcc00302e6003209dc0590c6218dc71e8003001a1d340bd93af032200bc2e5813b0c5a09bc0fc859105cd09be26885c326ed057e535815f01d904ee00681910b9a016431886371c7a000c0bd8011005e20345b1800709a229e40b5400d82f6064402c8011028600bc00186370c62003471e8e4904de09f440185e3047a04ec5f584e284fb050c0088059032218c40bd8e4904de18dc71e800d005e000c316813b063909be36486311c06000c3ae88270452088c41096010bba398c120c241190d064602c8011000618cc31881910ae6086e0c38e58832318cc31880591d1a38b408bc4411cb101660018571022e00bc02c81990022000c0c886510b3a5554b00814300061d7441382290446208431a95551c8a24cc72b86c90eb622e20c8c02f002219440c3411780b2066403c806b0b3a045a02cc0030ae201620c3c06b095612cc8234059802200bc0358059095612cc328904680b301643198e0b0c6a064470440598022050c01780030c6e18d402c821b0a2a061c71c421b805e050c02c8011000618d410d8187184d086e017814300b200740168223045a08bc03b8635175e06460088003030f05ac5b1859b0ef9016600e802d0c6e18cc111822d045e38ec614851500ee2ec2008c0030ae2000c01786f901761a8413780590e9a4ebc7cb81870ba617542018a81099249fc2a0886d002229e49b2876880b3000c37c805901771a84405870a80b300bc001826f0436132405d81f70df21a840c88817100201620fbc6350c6207dc713421b8df21a84628870a81771be401780030d421454b44801510ae200410d80ba84df000c2b9812684af19440174241882222e20fbc6350c6239442208e8882f715c4001411f8d42000a04fc29b1f2900be017817b123900be0fb802f04ae100c00188150d42267c2b9874d1f2e027ca9085cb023e25da0bdc1f7005e095c3418003133e05ec4a785730c6618d409687470a6a259c47c88cf2a1e000c3e087c512ee252c1c28f6907c2090212bc003102a267c2b9875d104e08a411188210c6a18c42058e310dce08342cf85a71d3a325c45c8e88848325248088946830f15ac3a6898c805f061c01741f784ae25dc00186a1048224740fb835715b1095e120891d00d618cc3188691013e061c4b8855b03ce137c838409f8d22000c03582571256027c3f642578df23de40108566848301ac00186a10482205401784ab2a3e24aa120c5552e8625844c1806b0c6618c40c3974512e108fe3198631208e3d346ea904283ef1f0400141db8d3a1be40e9951f0f7627fc400823e823f284408f41598d4220547a18dd110da1bdc40a856d0b86137208bc6330c6a325412080ad177d02be22a80af1de102ce3a3812d159501ae0598003022e3be42b8878100d6000c35081171df215c440a8801102e202c79384030952153c78c8f230df22f0caaa8f9715021ca42ea8541094229e409cd3651d2101ae00186a1022e3be42b8892d0c6e18c409c95550e9a161c0ed88151002205c405806b1e4e02ec20184a9142a3c642a08e6f069619640ac41db822e3be400195550b0a3c542b8863106a25484795859b08de3872035c139022e3be400195550b0a3c5431986310fe62054793860d1d7e01ac4c041398166000c35081171df215c449681391e32049c0c88801102e202c62884030992076a0c8c0030d42547a09cc003022e3be42b884a90ee23c9a08bc1170a9a000c09c89632e86158c791413991960644783869902723c6437c80030d42045c06f870f0f6259ec78082d106de2fd47954191822e153400185631e465d0c4b388a1024a04e478c86f90d420644793803f1dfa1c3c19e8f1303d205520e9c6f906ae2fd20c8c1170ada000a09cc117000604e42b68f26827312a405941178006045c0498f2a822f049c79381391e2a156c08b4139824e3c9c2ad8ebf024e3c9c23c892d0c6e381c70884a9098e3c62093c7710005045e23780bf816e0fb205cc13b000502ce00e8f06815f18dc31a9344812b002c7a64087a5fe10f2035c863055100e631986350c62394429b8e58801b18d43188e508017161426384650fae0f8c32c800a800f15bc2368c35109a15a2001c039001a1a5400184ab0216) (ReplayFast.packedGroup 6 0x3d74021800313e63fd408f84172099016601780b90016004c047803b001a18dc23c82d701220164831807d1eb2010c07b82f51fb620dc0788f9c80b311e402c80958a9e21a202cc059200d02462638da905e2338202cd04309522c047eb402f8172002c047803b001a000c31b86330c6a3e1c7bf8f8308f201f42a78f33008615c47088ad71c32386c23084c70395002e009808f007618d40058f871eda16142fd847905be00ba005c03b011e004c048800b0c6a02e42c285fb00b241ba048c5fb057d002e009808f007618d4005900f0b0a17ec02cc479005f0bc4672400b8006002c010c5630979002e0478135027e2b3c01088cb08f2242c7ae8ff50bf6002c0cd8ac91f41008632f92490ab612a404a400b8172000c3a685630b0a12f40058543003604f4a1d877908d1004e047803b0006004c4a389770f8a0b5c23c8021133e01f448e874d0ac6197c2ad956312e10086047801312ee11e401d8947001a000c0d581730012226448e854f12e1004e00186370c6a1f1405c8163002641bc7ae855b0042419c2b18585097a39ac2d7813d099e06b2010c03b1f0e003402c8963123e0ec4254850d2095004e001816301721f1404784790026008403e8f590a9e00ba010c08f08f200ec7aa8f7f20c6156c2eb8fd68027003400186370c6a158c2c284bd1c2616a400980210a2a0664065408f8076001400186330c62023c76e89911d8e024405c81631dda3b0c2ad88951232247c4ae898500b2183477487f30ac6569a047ced7007600140018edd13223b1c03d80b91dda2b3c4668921012222541d8854d0ab63ba40478ec2812326440028edd01723bb400684a90a1a3b82047c74d29fd01f62aa974d13bd0006000807e80cb04d402180792d022d340fa81ff154e28340c680b4805f000c319863513be246495e895d0a5e02cc08e8f412cfe0e5c1d1802e8077546400640098d2200d4225891b10ce24644ae800d014600b44168633044608bc410863505ae175c7eb852f0a5a00243329575136e1b6a015c135008600ec032802a8077010c09a945701820332002c01100760012025c1d52b3900ee23784711de1001601d800500963dfc7eb8699042a3ba2025c0050076012c821800d00061a94030c6f9067e1c3a025c273000a00ec7eb800d00060cfc00e83f10952418a01dc03b023e000c2b1874d001a1dfc3e287c1201e02bc778892f006a2204025955f03b2064c7ae804329f1012e00682b701a601ea01dc11f0006158c3a686c70d221ab4025886313461dfc01d87a10f8a1b7403d8f6d2cde3b5a01dc00d00061dfc06987a1056e1b7201cc6a704c100be7e28f36800b00142a785550a9a148c017803b016500be227800d105a088c1178821005e00d423882a900a624bc4318881119e24644d180610af6023c7a08f5904f200e40228f3305ae13141bb837300f900e64cf865108e2113c006809f007202dc04895ec816f18cc3188e2c8073267c328803881230244102831d16b2025c388409f933e19440fb408f801a000c31b86330c6a010c035812f1fe209e49538133209a027ca5394cb01da39ca035c00d0006253c20e897080c30034030804300d604bc1058f95129d01ae001906f1fe21a742bc4061800618cc318899f1eba3d047ac83510d3a1f0413c86512bda200c40684c103ee38b40488a80805f00344c88ec3025e3bb2002c0051232218c0174005800618cc31a803b2e8614bc29680050cc21cf4225846f08e23b0c3978ef08077257c470802f85520044778846f015d00460938002801b00bc008865101760184017806b000618cc318808f096600ec00681e70c1e261448f81dd013602fc81b400d805e0184006809b1e9100ee03584b300c2003400180b700763d7405fc7c103a500ee03584b3007618dc31986350c62079c3078981130e261443188a1123e41c432e845d00120552047c00d1eb202ec030802f00063bb40478f83017e116c831974312be2384154809b206502fe776800d1eb202ec030802f2016042c837847913be02fc24a90331b523e72085c0031dda023c7c186a500d618dc3e086e905ca1b847ce8fdb0d6e03f41619032811f00347ac8699011e042c80582d3240d023e0068f590176018401788c510c6257415497432066023c831410b80061f14085906f0d3a5c547ed87b11f39042e0358003098a191418f90211ebe3ee205dc10b0ab615548318117206602ec837846f08aa24bc467806b02763e0c2dd8fda8277042c2ad855520c6000c008845b281d02ee085855b0aaa418c05d8002821700340358f590966153c7aa81171e9202dc0858f5c822f0184005802e816f1a44035803b08de02dc224410b800600347ac854f1eaa02ee3a6854d1fe5018605d8187001a01ac00186330c62042c8238f4d03ce156c11f860f130a247c0ee904b0f820d5c030410b8176061c03580032ea224ec4c281170216049e3e083570755042e035810b0d22003483782251eb9045e03580bb030e5d444928919001a153408b81271eba15ec76141278126000a08bc54d0176061c008802f000618cc2ad855520c6049c8378351022e4d94b82859d27923212093c0bb030e15ec77641178cae1a741a887c10fc6123205dc257002101662aa9742802318cc31880111c5a045c319863100223a343198631002238b40358e590966)) (q (ReplayFast.packedGroup 6 0x4dfc0538c9e803301e413280190036037c1dd80552666139464f8d2d01be2fc459080a880ab037c0658c9e8033015402d801b168e0dd49b5940f10be09a4a3880df0dd20f24160805f02922ca45b583cd16d20a2c959801916de13c4b42878902fa24c422880ae80bf01e4a2280e70a960f7202dc01b16ca01e4593405583262d1c9b5940f10be51c41ee9683019606044b79317288a07ec0ad401b81be34ba007c00f05821f3415b82c102e204aa00cc0752566028c57a400f856e217400c801b085a01d402d828b2566269c01687a10f9a1f141a787630e82017c11d823d00da2a2c18c800f06a61cb40b380550b3601c464e8435071648d4a3a405580be006415b885d003610b403a806d06321cb4016828b0f9a139c02a4075817a4d94381407191d2080ca4d406d847a08ec41d809906b9017e15b8019003610b4036805f056621740c4811510761ee4212406d856e006400d842d00be0acc20c942080ab145c639401b856e0a2c959801910ba10e405382332e2e4b1400d807100da01541c84071a81e2174aa88af5253a02fc3d4406da58a01b441d83f5177101b685c85fe80b71d5c1f7818880330adc14382c105164acc00c885d086e09949b5802d00b6504c57a929d2a9e31ca02dc85d13b61ee431f82b7050e0b0414592b3077610dc1328237255e4dac4d3802d00b6033c176806d062e01d4055406da5662a8c05d851880b71384036401993b61f3442e843704660adc160805b055e0ab433c801900360c3c30b405b856e0b04145885d086e099411992af26d6269c01680eb00e20acc00d8617294a08840e893ad00b631f2038c2b705820a2c42e843704ca08dc957936b134e00b43c786bd02ee4c741ae829d0fca016c12c8c7080db4a74639405b97b2188404a80712196428c1948bc0805b217415b80c100da0b0413a807728e200b402d92b30516029c0688437046608dc1328b65156e2bd438281b501ca1a2c0ae82b481cb0b0415b92b328e21e3c23a82b481a34acca38842d01462bd41578a99061619e411e81c88147016c20c80a3156e02f61578a99197e2a82051c70514a20fd40c4402d80ee51c4036885d0f260ea41e7890513de0914016937501c901de03682b700ee0ea41e7890513de2fdc20a849e80ef01b416080c1056e217402d810302ee042c21084150fe2176403b83d1085a017c54c80bd01a2028a03bc0771ff5034610b89a702060f4442e8f5700da0342085c0c102061ca403682c1056e4acc42e936b086e4a6411b8a3882070adc03682c101820abc57d885d29de217415b806d01820b041578ab702061cb415989f9256610b40d8805e820710cc205810281f70b3c16c916280db01b407d82690a4203ec134823700da005406082b70f9a01544be87990d3e103437240fb90ba1f3421c40d19a620342079c74128e903465008707059103366db83751709032e06f8d0f1a5d030615b80df10ba0304065947103160334a1980f309d209a43dc80d081e75b04074d6f50231033615b9551281e4a74a1987988197030442e80172aa2503c219929d067a1e62060c51704d24cb415b8517281e4dac78d851b01822c941a08e7f048e05b2060c09d056e2b9c0c5864328e20b0440b819e817f5544a07851e81770d3402d40b9a9fa161400d82a10f8e16a205bc5472b9a4c6205ad24105be4342059c04708365c4a057c2cf05ba47aa051cafb0559027e91490d122fa055c91e409583c612245e585ed179d024634a96de8093217c0248cd3012a0604665871d0121025604a8c6d193e037c42f82690fc61c5428a8cc70556503c3a29497246902566368cd3199e027c65b8095109e02a42d08cc70882333204fcc43199e17dc42f82692666039c9b581130a2a0aac0fd8cc7199627dc3a292fd15ce095204ad70f19a61c7c62181b90bee31b464f80b101be01e45f1824b04d207cc45a88e713620cac39b82f909ca33148e0826327d210641fd80fa81234dac2058c4319ae182c669884b00f22f8c1258a31193e2ef46628b35115e06044eb83fb09d626c42d086d90e65023e0f3917c81171334231407d868a07bc50340038006022a03dc003046101ae00186ea80cb000c2e34059800613ba025c00328f100ee0018870805f000c4ce402d901e187a015d22922fa117c86892312a0e27840ec401383560bd2008c6b50769003661980e8801741640b540098ac65602002c69d0d6e55ea001c011007600140058f73206e235c047800d08f2004c0018f49008604bc81981650011000e01d800500163dcc81b808f00fa40bc00190330ab621a2001c0030ac61d3400980218f8a558a009c0050016000c00981592065004e002800b1ffa40dc047847900763dcc0098f490ab633f2009c0050016000c0098563206e023c23c803b1ee60b5c46b800d2aaa019400a9249095240a404b802a802700140059037011e11e401d8f73001340bc2a780088017023c01d80130016251c4bb894b005a008404a891c8043000c0b98021133e04742ad92c0805b002c4bb808f08f200ec4a386930026252c0168783001a000c017891d02e600844cf811d033603cc97480f5009500be03e899f00d62b3c4b280b28017002c009808f0076000c31b80b9005e0164837900f20ce01ec0ab854f1eba15c4048904b098e36a41788cf881230034047900f02ae) (q (ReplayFast.packedGroup 6 0x490c3d087c7247a00fc01a86950aa61cfc8be80470ff204cc9b3822107be01a41478767246e0c544dc89bd11be24849c3844d241e0ce410f400b80a249042fa9229006a020c92192a7243e0e6401c88d910fe01fc0c985710f82002c3be40398072514a041c051248217d4914869f006a1a5421e95751232248c95e888100fe020c1cc83c1243e4d8439e92a881070144920945305321a9c3708df71be616840418df480f747f48688035072e011421e8919257a23eca2992310d4e089a022d0cd002322fc4d74001a1a209cc36389df1232237c000917d008e011490f813300f648a405a849523fa0264921829328161a943a792a7209a0c5418281a3054e0a9400883df038a483c04286ed05f9026623c8035017501ee02389df1246220423c86c7006a0a448fe82c1017201441cb807f26ce064c36585bd2a3215bc3844045800245f48688045008e11e401a8daf00f6490c3a083ad013215bc91f407b82c648a2022c00122fa434423c86c7006a02d46d780bb0ae2490a000d0d10286000490f804502464e0c9144001a1a2277c4918881114211e4363803500f648a405a819b000101ee03d89df1232257443184790d8e00d492180c32462117c0299507127a02fc91e882b0e7e2a6c09284b712ba14ac46080850916129491b40bf8d8e4c64449839723fa0b043a1407b8d4a06bc0604045a2fa43444ef891912ba1b1ca8e80bf22fa487c09190d113be247c4d489231142246447980350d8e54747e880450e8203cc41e85fd286a0f4c2f2847b0f4a0654125807a8187277c49188811232257495e83bb006a1b1c1be8c8f018647f4160923d04da02e40288529024a20ac42d8b0b10c201fc06c82510379011691f875d22fa487c50f8741008a026423d40c3a632323c1cb8fc523f902fe92180bf0ada0306060922d26fa02ac01b40c1a47e07a4a8c805a817f490c22d923d0f8a1a44367873d04ee15dca87845b247a48fc05f8193092607a4055937d245902fe3e28dc90b5902f62c281350a8a173458e8593243e490c3639229070647f43e480ed14f2236c0b4896d0c2a16b2026c04d073247f205dc7a7026102e643989de806f016c9219139006e050c91f83b9017248b43fb83b705d2490434780e3185e487c91e83cb263102e60a183b9247e490c89c80370776320c4e7869513d6246495e8f1b0b820adc17491fd052e4344920951d1bf2533495a8fc50a521e940ca86850739016e3e2805b0172050c10c8c8318c502e622d923d0f8a15b49bb93650aaa3192055d139028601dc0f2923f2b6a48b204fd0cd007e1f0434e80b9247900fe34d90d1247a490c34a80ab2dfa490c91e90d10d2a02ac04f803f017347542aa865f056e4f1408c403f824a434401f97190d3e0ba419280d3219a48c489c83b300a6246449189951142483c877832f2459027e91e8555024a43440a19229013e0f6c8ea90cd015f1a7cb7240ab8f421f342989228814f475456788cd014b4904914887f23aa050c86882f5013e54743cd819b108a17ccb81923123fa16141388a8e809f01548fe921f0776048c15b90d10336013c17a91d50d721a64a82855f04c2490a040d0cd2abe48c2027c2b700aa47f4172924121a2066c018921f0246050ca8e8691270617f42aa854d2e06490c91e874d009a0e5c027923125b61e84ab1404f8f921614a9a95612595013690f8123270615340a19703033617f49218555247a1d3440c922d00623f44026814d113624241e2404d833600c40ef81d703ca013443e890b0789013603f8081009a013c0254055a43e0eec09182b7052a0e6417990d11e8e00c40cd805100aa21dc483807f078e1e84b7e40a38ac202da04cc7f7245a0cf44f2409598c61d54626408f8d720982045ce8b02d501de047913880eb03d406f8525003234bc5f88a0f09fe347a038d72d2e6500963d0802480bf54d41754055a57a23ccad194528037006c038910b00aa45e400e84ab231e19344a8401ba32e45e484a80712216006c8c88055003a03f416e84ab231e1be46e880751616014c02f40758036464402a854d09da2bb2038d51922c64254038919705ae11e434c80550626100c00d919122f20bd406f80f1003245ac19c969901ea044408782b9051204dc6ee918c80e3006c8c880550bca01c48b381c10a4101c602a831300db100c07c405f8186463202ad17900aa442c8ca84b3003901568ca801b232245e400e84a9231e1434ab286f9231a12dc02a81bf232d015684a847122f22e9434882dd2bca04a449780f5119e2964133833f22c5006e00d8055232e1cc48bc4055a12a017c8b1806d221612c402a917880db45e402f916300e2425406f806d00a9017ea8c805f212a442c07f807108ee139408d8b6a80e3425423b831522f20414038833f0666442c8b984b105f6015c1a3916a80e345e418a909508ee458c07d805517f612c425384af2216463c8ca86f92a523744576406da12a11dc8b184a7095e463c8ca86f92a5229d457682e08037006c8b180410d3245e484a810501f6096c133401ba2f2006c885801d094e463c19f82c4803712c400d405f81be45e202dc33d0149015606f82cf25ee2b1c23b84712322463435b82610d6e153457687970b0a194404580b8803700748bc401981be00640168c9e80335a0c00d80df2bea006406f93170dd2) (ReplayFast.packedGroup 6 0x490c005c74d016500268fe85f5000e1b1c15b90d10ab2002a003c0090dd200dc0028009007e490c2af917d0ab248fc3e39593000d002601b804322fa00240358021a1a249048ea917d0a9a0014af388cd0e9a02940109702801300dc2a68005001216142a3921f008645f492090d10106116ca8e92290bf602d402640098086490401b800521a2012c041845b00120b7c9144083a2fa00dc035c55f2485002601b804300964344920923108e6001422d86a5005615dca768008809745f492091d50d2609ac63b90d1246211cc0298031000a148c7e895e704be038446288cd118e09440a3819510c621fc43388610142035c04680890095010e0218c7714b900ce868924123aa579c4638867119a21fc46288630d2600cc1358c77000a148c7e8923108be097c23995df2bca560c4cc80a10f461e9439086f100d5010e002804702ca502c01b9229008601de921804704e649042a680052a3a156405e923e8087502c92192410d1e011c00280370a9a4344918821d0aee25fc9d74037808a00dc8be804327fe016e002805b0106433202dd1d50f52197a021c03722fa00142b28a270f9a490c02190cd035605ac9b29728808722dc7d34037a1a2010c0cd9229008a1f3401b86b72b2d00de8688043033648a402281930286001402d80370d3e034c8668561023630ca02dd0d10086066c914804523aa4334074865e808b4904000879a8087010c3cd807721a200c4022889d0086054c091921f2dee016a03bc0430d361e6a02dd1d5000a433432f931902320e8c3d44043800a010c00092410d3e5bdc8688031248601dc48c88630002490434f8005219a48c42fe921f00b6151c60d85770b3e4c3c9e291fc80b7050c00092410d3e490c022889d1352434401880050ac248fc02d8121006e48a437487a10b4a16840a881fd0eca307c0f483e8806f2eb401b4045808a232c86891d5010a490caf3803f248102168ea891f1196434401880050a66046421e85fb2199011648f90d1006201149218077800210f492090cd0d3e5bda022c0050087116c05f803f8f821ba2002c0430a9a00fc9218005000249043e080450dd1016e8be814f01a601da022d0d1008600fc921857122fa0114914819b0a9a001400092410ada0adc172804f23fa00e4a66951919050116021854d007e490c002800124820ba402d4005808600fc92185710ada153491e91d50d32001463b8096800b010c01f92430ae245f4002809e807f00fc02280430a9a1e6c86891d5040248a40748ace807f48f439f875d008615348688001006a490401f917d0ade0212005c07b001502163ae854d2c4648b4a8c8090806f48fc8be8077006d011602288cd12421d74021854d21a2000401a8695089a490401f917d0ade178419f8c82808b232c4d488cd12421d74021854d247a43448ea80330d2e011401f844d22fa15bc91f8c83087e15441f5922c808b010c2a690d113be4902021d23d21a20214921873f011e47540198697008645f40928557008a231446688cb12ba227c4d48a2302aa50a42da81d50bf21fcc315923e808b010c8be808f23aa02149218533007e31da021d0d1011e475402192412bce010c9208085248648f486888cd124205e2021d0d1011e47540198085248648f42a98043243e04b402291fd02321c64adc88c50732257491494fb0f9a559a022d23d010a490c047855323aa1a6cb7a87a9008a197a021d23d010a490c2a9808f0156010c04c8243056e1ea43e681ab06c10266641821f0d364c944a880170fe6206c04c4043a3aa010c5ca87a900d3197c03490cc8157490c2a991d5023202ac0218b9505d60e7c32f40ab8232475434d8243043e02ac5fd8045808a4332055c315080225d2047c0852486023c8be923d0aa6000492085f52c461a7c04c87f3015643346d740ab8d3e1adc0a286e0813348f4921873f21a200d42a983ad057a4332048d2430d2a48fc641837f10d60242047c085007e0214921923d0aae00049204085a47a026405d808501560a4cb1180c10cfa502a042c0bb245248f48ea87a9010a1f0434e948b243e2b3c46288f3151a0e6404791fc8177026491e8163015715548be409981320adc05d805b0232023c63b405b82c645f435280d30156016a05dc09921a248a43d480b5058e1f048fe82b70d4a4f1204cc0bb22fa058c05f87c10132475414980c196b61df205fd2410002021205dd23d024a434401880b92452066c0a9889b10f202ec9c1924081770014040c08121a102e604c91d5000249041748ccc813309ec32f879b000a433204bd1d522fa48fc0b080dd190610fc0f495ad24590216042878323aa1a64868951d05ea029c04c80972272046c641821f0ade02e49b2820d07ee2fec3b88f43103902e657f83072ce5025e04c8783010a547405390d123aa1a6402180b91176069404b8487087d02e6104939a81331e0ca8e80a721a2014402991fd013248c2053d24923a9026617a92b3291e1b0c0318085014e026403c81a90306120410f86f90caa303c0dd95f2814f320c21f80432aca03dc55b4099810a4fa4106939a810b1e0c053917c810747543d4865f0bf6547434d82eb2ded01a634d8045a1a21adc130924323aa1a64b7b86e10f421f3491482eb040217ec465923d1352154c33540398d3e4334022869f0d6e0984370931921a2)))) (q (q (ReplayFast.packedGroup 6 0x1046c880db164a094438e884f18c236ec0db87d900b100260048c088007000c01b8027001208e460489bb04a600fc21481751b5a2e146db8da10152036c1c4871d10a61e244c7898b11fe00bc01d83e52d3d00fe5078d90800700dc0138641253a002406f80c517e634fc0018a0f156500de06f8d23001230241eb89db2962092425f80270c824a7411c8395082a36b45c28da118c2283c6dd80db036e364401b8f9a804f037c691803f004e01166168db4804f00fc11c8ab705ee378414a8ab9053e00240208db51b2230246d080a918c22c94a558dbb004e23f2020d4bd1b6900fe11c8ab705ee378414a8ab9053e0024320897d046a2ba41ca8b2c804f243c25a400981be348c00483a110b230e445983d51d16105411c8ab705ee25f40c24009874222cc61c89a70012009c11c40299c662e8c1b68d86804f4a741ea8e8b10b210540548847141e31846da8dbb049e3644327898b0f1236b46db81c31b41007e003803f04ca228c26b80570315005e74594d302d5005627c835a801b23ec75c81d88017503c003c017002a002c006830d003e001c9b28815004e011200ac00b0a42005418686a1000d00569b5801700ba062c003c0170016001c9b280cf001a0f541e583d726d6206c6e4801f03c2190c28d8029064e1e7c2ca8d31002900a6a388cec802b16bc28d81e10832202440d8859064e2e9c2c38af50f6e30346b981a1002a34bc69c8d5b01922dc2003c017001625f429080070001003600b800d00a60102006c0290b4200a4186936500a6002c030816b019e00643e2804900ca069c006406595ce006452b406180522e7c18640538052169c005830d0052168c00b882f26ca2b9c00c80610356014a030c0cf003205fc0d0913c8053005c030800b00510186005897c802b148406f8315019e420c01a801501f2295c89e8651227651ec04d91350a36009c25b913f2bca1564043405d902e1c4c37a881705460c2202dc85d2e71015e1a0963880930254b9a8048808b033c103404380864d94021819919ae180466840439886010c3058cd68087015c668803f00b609a4621860710ae2d7467180ad0086169c5f483fb02d601cc83d80cf002e10e2021c6e902fe0114021405b8b46168402140578c06310a02acb5b003100a600c802880a71ba436c924f0abe460a027c7a723e1013619e8430808b0114a074049881e2e1a023d0a916f202c45a54045a6d601e41ea8cc9008a006420a842118ba0122022c079008e4dac1ea83d9227a05bc210804501521df4472924e80932d4c66b8c4319a63314126818e808f01e4b4880ce808b168c021d40f0083002c36c804100e25cc466340418dd2435400b8018807f217c00595508073014ca68403780ca265a019d51f040d00ae4be80298a420002010c69b084d004e17b8b96801f010460140038006001e00c80df07ae0f5469180a901be01d45b34003a8e2006458b807901be003c13280130006001c06f857d0031004e001940e801f52ec00c400b802e000e00180d52865002606f8d228007005c001400598d6369c5588dee8007000c00294bb079e003c64f4005800a36640a094070c764d8a003c4e5289613a2002c3bb0006001c00580d500320012003c00326d6217c004800700170adc1e4801921aa01e41158d228013050431d84d308b1001e0c0800301aa00646528ca72d9a031a002c079195e32945ef8cb31962094c0144003813a037c18a826500f20354321818b26ca0aac00183cf001e0acc6638cd3199252e427e80490421000e18a80d503164d8c40d881726ca078457280df00f21b6444b924b21aa01bc14695c92ae612a425780032476000404d923480030014004856100021dc492140018002004c01590cd0016001c15b80212452029c868923100a6475400280090ac253440c995e1043e254437c81391ef1008600980210011004e015800b00020014003801305ea0bbc23584bb006500ae005800500020024018803e8017000400280090ac2010c005802b006201dc02240318ac21614b0f85cd1f4e19ecb1b94fd00ba29e448b402b800a00242b080010016490c0219229000e43447e8923100560b948fe81970146487a015d231000a00242b080010016490c34a90d1006a010c9148135000e0adc920845f0f4e087437792db0aee064c58e95e1043d000601b8005001215848be8007000248a402785470b0a48c42bb90d1033600c415b8081219a21dc015886305ca4c3c8fe4037a1a20014004856122fa001c0009229009e151c2c2923100a6066c8ea90cd14490006004800100431f3426c4001a2fa000401b924300421e6a01bc55f0f350006003800505d2116c92092430abe0002004c037001245f400382b721a25c0c00092410d3e0b9417491fd245201540cd8039299a320c030843e806f001c01b9243008e012e17a87c10d3a5c02023c005006e490c2b18009000e0adcb8180b8806f00248be91d5247e157400382b700d21e6a004d23f001200da021c04702c9002e09a800a806f00142b28135007e01142ac8036807f001c002801305ea0bbc23584bb0bf600ce921921f0e8200ca004c009007e490c3e0869d02c65c0201fc009000a159491f855900b606ac3e6819c8013001c0028565247e0adc34f85f500ae024c91491fd24861564004807b0072487c1cc8d94806f) (q (ReplayFast.packedGroup 5 0x1a6400782b7050223144ae8003039a03bc2bb858d0b0a001ca9289ab22ae049c6cc915d0212216ca7d910f25524502006c02f000e049c8ae800d0046443c8a3908d004e455c00082d90062453403194fc801b0034093915c801b448c011910f228e1a7c0198397211a0034008914c8067448c8468017228e008c887935b2282009c98c91568063157c34a847113fa0762013d1470046443c34a80170a625b543d08032801b0b1c238800c8047451c78e908d024e4574011854d021215648ac8031229a130c8918197016e4502011c4c3228e049c8ae8695211a00d400b9123058e01440118923123e22044d4807f08e2453445f80af077a1e84a759141263200ea011c12722ba423401a869f087a11c48a686b72c46292200bc0010046005c3d0908d004e000c019c0af12a9009e4d580028047005c0039147211a066c8878023006607b2011c01722361a640078007228e0f0c14188cd1242008c01b8f910086456401388c5257a0f043d08127021200c48a688fb0576448a01bc027002e001c8a380230f4242344d5819b08e2049c45b910f229a3e9c0844027802e446c00391470786008c0b0804322b21e840c9908d0336443ca07873a8047009c0114033824e456c00b8007228e446c84688690a9a066c88787a103265a7496f4023802e001c8a381ed22361a6400783c30506231495e83c10f42423401181cf2245008ea2986a72b2d005e0c9908d002e446c00391470336443c01b915b135600ccb4d82d3006a456401f915d00464b7a01fc559026100ce8ad908d2236451c1698869254a453401f91590ab2153c019915c807f456c4d5908d2236451c16980352d72448c952914d10d200fc0ac8108807f100c7d386810ce60ac40544037a236451c1698699024e457410088cb135202a43e387b5006e450401d85650b264534238865f0ab24564ac68286807745748ab81090cd500de093915d05a600d43a081b30fe62dea00bc007032600dc84691470336443c017915d0076064c01b908d228e066c887802f22ba046c01f958d002e01b201fc19b221e00d48ac85592c4645243fb8765137a24844e3843c8077451c2b2915727fe0b9489183812c4645049cd938a805f26ac0174037a11a064c01b91470336443c1498571011500de3e280a8806705cc8ab4023a2b24d9435087812d1200cca8f8b190b421bdc6e59439004500be00180008053001c2044027800e012a004ceb10007007c00180cd198d000e0148003004e011400440298006283c1e5940f0051009e06f802726d61054691402781be00a44dd8d3a8013000c6da80090006009c06f8dad1a462e146db8da10152) (ReplayFast.packedGroup 4 0x92009c013003e00843da87c7002a2dea010c00705e6000c0068eb117b6119c02d4015800e2d6a009c013003d00460088ab7002600641a1893900520dec00440138022001c016802100261dbc3bb807d0b85004e009802d004200645ad873510ba10cc2e1872d2b6e0cdc00a4013805a008400985c30012503cb0c402d906220ec01684f706bd00b6009802d006209742418008806300b4014802d00aa004c418842f2b6e0022016c055004200b4906825d0f0100b6a07800c8043004c4b68a6100323a2c5ad89bb10ba00b41d4940f15260bdc0184013803200846f08e8b16b626ec016940f002a1214009403187e62e5a00dc01b236100ae01591ee80370ebc00d402b809e477a00fc01f005500be00f8046804f007c26d4025803e10ea011c01f12f9005e00f8b748023007c1b4400f803e033a006c01f0a410006013802322ba005c006911b0d32003c01282b70506232c48583c5072e0eec000908d0022017c8a6402580464574000800d22361a640078017211a009c00882d304024534466948f10fe448c2f989ab004a1ba2013c007228d008e093802e802311c401c40018022008c00040118022005c000800301de165c2c2859f181a042409389aa80230004008802380064534238908c8023004400186e91355004606f800d2236))) (q (ReplayFast.packedGroup 3 0x4e00281f08023001400c801e800b0014003801316b62c62002c00d002a004c00380050d365c02002c01f00220d040118001000e3a2c20a8b5b0026000c19b8025020203f40548eb1089e0434b69810700090046009800729a616c42d98015003e000c5ad80231cfe565c0548eb10b0a004410789c305ea0efa008c0031d621614003802b080a15342198831086208cc74585eb00ce16d42ef856f00220ce4000801b03ca00f463586d3251d00460038b5b0c360c440084015800e2d6c19e86a3001a0054a8f85ea802b0ccc19f800709720cf4a69804d0466007c009800d086620c420385b116b63a2c51080270d7e) (q (ReplayFast.packedGroup 1 0x1c9b28009003e008c0068363001e007406f8003000234bc6268017005e180c369864d25210026003801100260bcc002801f001a084c3c88bdb0011) (ReplayFast.packedGroup 0 0x2c002818b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36759 : (runProg 6 (evenMask 217) (s36759,get4 s36759 0) p36759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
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
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h26 h34 h68 h88 h90 h96 h100 h102 h108 h118 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36759 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u118 Z3208 118),Z6463,(R u1 Z3 1)⟩,⟨Z710,Z4028,Z7331,Z710⟩,⟨(R Z1494 u95 95),(R Z4963 u120 120),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2362,(R Z5675 u102 102),Z2362,Z2362⟩⟩,⟨⟨Z166,Z3359,(R Z6716 u68 68),Z166⟩,⟨Z887,(R Z4332 u100 100),Z7793,Z887⟩,⟨Z1873,(R Z5158 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2534 113),Z5831,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z367,Z3577,(R Z6878 u68 68),Z367⟩,⟨Z1052,Z4636,Z1052,Z1052⟩,⟨Z2044,(R Z5295 u120 120),Z2044,Z2044⟩,⟨(R u113 Z2743 113),Z6039,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3742,(R Z7091 u88 88),(R u79 Z543 79)⟩,⟨(R Z1257 u26 26),(R (R Z4813 u26 26) u90 90),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2212 u44 44),(R Z5465 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3016 u90 90),Z6212,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3235 63),Z6519,(R u65 Z28 65)⟩,⟨(R u15 Z729 15),Z4100,(R Z7498 u88 88),(R u15 Z729 15)⟩,⟨(R u96 Z1541 96),(R (R Z5018 u100 100) u120 120),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2393,(R Z5772 u100 100),Z2393,Z2393⟩⟩,⟨⟨(R u65 Z239 65),Z3420,(R Z6749 u68 68),(R u65 Z239 65)⟩,⟨Z949,(R (R (R Z4388 u26 26) u90 90) u102 102),Z949,Z949⟩,⟨(R Z1920 u102 102),Z5195,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z5861 u120 120),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u1 Z411 1),Z3639,Z6921,(R u1 Z411 1)⟩,⟨Z1084,Z4716,Z1084,Z1084⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z5328 u26 26) u90 90),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u63 Z2820 63),Z6076,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z588 u44 44),Z3774,Z7124,(R Z588 u44 44)⟩,⟨Z1367,(R Z4863 u100 100),Z1367,Z1367⟩,⟨(R u108 Z2280 108),(R (R (R Z5522 u26 26) u90 90) u100 100),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3071,Z6283,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R u127 Z3258 127),Z6604,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u79 Z751 79),Z4169,(R Z7549 u88 88),(R u79 Z751 79)⟩,⟨(R u34 Z1723 34),Z5057,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2454,(R Z5794 u102 102),Z2454,Z2454⟩⟩,⟨⟨Z281,Z3465,(R Z6784 u68 68),Z281⟩,⟨Z975,(R Z4436 u102 102),Z975,Z975⟩,⟨Z2001,Z5220,Z2001,Z2001⟩,⟨(R u113 Z2635 113),(R Z5956 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z455,Z3672,Z6964,Z455⟩,⟨(R u118 Z1122 118),(R Z4758 u100 100),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2125,(R Z5382 u102 102),Z2125,Z2125⟩,⟨(R u49 Z2921 49),Z6119,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z645 79),Z3854,Z7181,(R u79 Z645 79)⟩,⟨Z1404,Z4890,Z1404,Z1404⟩,⟨Z2314,(R (R (R Z5553 u26 26) u90 90) u102 102),Z2314,Z2314⟩,⟨(R u108 Z3111 108),Z6348,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3317,Z6652,(R u65 Z129 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z4258 u26 26) u90 90),Z7631,(R u96 (R u79 Z790 79) 96)⟩,⟨Z1809,(R (R (R Z5105 u26 26) u90 90) u100 100),Z1809,Z1809⟩,⟨(R u49 Z2511 49),(R (R Z5811 u102 102) u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3524,(R Z6818 u68 68),(R u15 Z320 15)⟩,⟨Z991,(R Z4576 u100 100),Z991,Z991⟩,⟨Z2028,(R Z5269 u100 100),Z2028,Z2028⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z5999 u68 68),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z498,Z3701,(R Z7039 u88 88),Z498⟩,⟨(R Z1181 u95 95),(R Z4781 u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 Z2163 108),Z5408,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2986,Z6167,Z2986,Z2986⟩⟩,⟨⟨Z684,Z3882,Z7235,Z684⟩,⟨Z1452,Z4922,Z1452,Z1452⟩,⟨Z2345,(R (R Z5575 u26 26) u90 90),Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R Z6392 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u118 Z3212 118),Z6472,(R u1 Z9 1)⟩,⟨Z714,(R Z4038 u120 120),Z7370,Z714⟩,⟨(R Z1499 u95 95),(R (R (R Z4969 u26 26) u90 90) u100 100),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2367,(R (R Z5755 u100 100) u102 102),Z2367,Z2367⟩⟩,⟨⟨(R u1 Z201 1),Z3376,(R Z6720 u68 68),(R u1 Z201 1)⟩,⟨Z903,Z4348,Z7802,Z903⟩,⟨Z1885,(R (R Z5162 u102 102) u120 120),Z1885,Z1885⟩,⟨(R u113 Z2538 113),Z5839,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z377,Z3582,(R Z6887 u88 88),Z377⟩,⟨Z1063,Z4657,Z1063,Z1063⟩,⟨Z2048,(R Z5307 u120 120),Z2048,Z2048⟩,⟨(R u118 Z2797 118),(R Z6048 u88 88),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u79 Z551 79),Z3756,Z7106,(R u79 Z551 79)⟩,⟨Z1274,(R (R Z4818 u26 26) u90 90),Z1274,Z1274⟩,⟨(R u108 Z2219 108),(R (R Z5470 u100 100) u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3025 63),Z6224,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3241 63),Z6571,(R u65 Z32 65)⟩,⟨(R u15 Z734 15),Z4120,(R Z7505 u88 88),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5024 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2398 u102 102),(R Z5777 u100 100),(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨Z260,Z3436,(R Z6755 u68 68),Z260⟩,⟨Z960,(R (R Z4400 u26 26) u90 90),Z960,Z960⟩,⟨(R u34 Z1929 34),Z5200,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u49 Z2595 49),(R Z5870 u120 120),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3645,Z6935,(R u1 Z423 1)⟩,⟨Z1093,Z4735,Z1093,Z1093⟩,⟨Z2095,(R (R Z5333 u26 26) u90 90),Z2095,Z2095⟩,⟨(R u127 Z2849 127),Z6088,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u108 Z604 108),Z3823,Z7144,(R u108 Z604 108)⟩,⟨Z1375,(R Z4867 u100 100),Z1375,Z1375⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z5530 u26 26) u90 90),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3092 u44 44),(R Z6295 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R u63 Z3265 63),Z6616,(R (R Z87 u68 68) u98 98)⟩,⟨Z758,(R Z4180 u120 120),(R Z7556 u88 88),Z758⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5065,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R Z2476 u44 44),(R Z5798 u102 102),(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨Z294,Z3491,(R (R Z6794 u68 68) u88 88),Z294⟩,⟨Z979,(R Z4476 u100 100),Z979,Z979⟩,⟨Z2006,(R (R (R Z5226 u26 26) u90 90) u102 102),Z2006,Z2006⟩,⟨Z2653,(R Z5964 u68 68),Z2653,Z2653⟩⟩,⟨⟨Z470,Z3682,Z6985,Z470⟩,⟨Z1135,Z4764,Z1135,Z1135⟩,⟨Z2134,(R (R Z5387 u102 102) u120 120),Z2134,Z2134⟩,⟨(R u113 Z2940 113),Z6135,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z656 79),Z3863,Z7195,(R u79 Z656 79)⟩,⟨(R (R Z1420 u26 26) u32 32),Z4896,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2326,(R (R (R Z5557 u26 26) u90 90) u102 102),Z2326,Z2326⟩,⟨Z3115,(R Z6367 u88 88),Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z147,Z3323,Z6664,Z147⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4276 u100 100),Z7677,(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1815 u100 100),(R (R Z5111 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2518 49),(R Z5816 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3536,(R Z6832 u68 68),(R u79 Z335 79)⟩,⟨Z1011,(R Z4596 u102 102),Z1011,Z1011⟩,⟨Z2032,(R (R Z5274 u100 100) u120 120),Z2032,Z2032⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z6007 u68 68),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z507,Z3716,Z7052,Z507⟩,⟨Z1188,Z4786,Z1188,Z1188⟩,⟨Z2169,(R Z5415 u120 120),Z2169,Z2169⟩,⟨(R Z2990 u26 26),(R Z6180 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z690,Z3886,Z7245,Z690⟩,⟨Z1471,Z4930,Z1471,Z1471⟩,⟨Z2350,(R (R Z5582 u26 26) u90 90),Z2350,Z2350⟩,⟨(R u127 Z3163 127),Z6419,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u118 Z3217 118),Z6484,(R u65 Z20 65)⟩,⟨Z718,Z4064,(R Z7408 u88 88),Z718⟩,⟨Z1510,(R (R Z4975 u26 26) u90 90),Z1510,Z1510⟩,⟨Z2375,(R Z5761 u100 100),Z2375,Z2375⟩⟩,⟨⟨(R u65 Z221 65),Z3394,(R Z6731 u68 68),(R u65 Z221 65)⟩,⟨(R Z914 u90 90),(R Z4360 u120 120),Z7827,(R Z914 u90 90)⟩,⟨(R Z1893 u33 33),Z5167,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z5847 u120 120),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩⟩,⟨⟨Z394,Z3595,Z6900,Z394⟩,⟨Z1074,Z4676,Z1074,Z1074⟩,⟨Z2052,Z5314,Z2052,Z2052⟩,⟨(R (R u118 (R Z2803 u102 102) 118) u120 120),Z6056,(R (R u118 (R Z2803 u102 102) 118) u120 120),(R (R u118 (R Z2803 u102 102) 118) u120 120)⟩⟩,⟨⟨Z562,Z3761,Z7111,Z562⟩,⟨(R Z1285 u90 90),(R (R Z4824 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2230,(R (R (R Z5511 u26 26) u90 90) u100 100),Z2230,Z2230⟩,⟨(R u127 Z3050 127),Z6244,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3248 127),Z6580,(R u1 Z37 1)⟩,⟨(R u15 Z741 15),(R (R Z4134 u26 26) u90 90),(R Z7532 u88 88),(R u15 Z741 15)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z5031,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5781 u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z267,Z3452,(R Z6764 u68 68),Z267⟩,⟨Z966,(R (R (R Z4410 u26 26) u90 90) u120 120),Z966,Z966⟩,⟨(R u34 Z1937 34),(R Z5205 u120 120),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u49 Z2610 49),Z5890,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3652,(R Z6947 u88 88),(R u65 Z437 65)⟩,⟨Z1108,(R Z4741 u100 100),Z1108,Z1108⟩,⟨(R Z2107 u33 33),(R (R Z5338 u26 26) u90 90),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2878,Z6100,Z2878,Z2878⟩⟩,⟨⟨Z618,Z3829,Z7155,Z618⟩,⟨(R Z1388 u95 95),(R Z4871 u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u108 Z3100 108),Z6320,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 Z3270 63),Z6628,(R u1 Z91 1)⟩,⟨(R u15 Z763 15),Z4206,Z7577,(R u15 Z763 15)⟩,⟨Z1770,(R Z5079 u102 102),Z1770,Z1770⟩,⟨(R u108 Z2491 108),(R Z5803 u102 102),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R Z298 u102 102),Z3498,(R (R Z6799 u68 68) u88 88),(R Z298 u102 102)⟩,⟨Z983,(R (R Z4553 u100 100) u102 102),Z983,Z983⟩,⟨Z2013,(R (R Z5231 u26 26) u90 90),Z2013,Z2013⟩,⟨Z2658,(R (R Z5975 u68 68) u88 88),Z2658,Z2658⟩⟩,⟨⟨(R Z482 u26 26),Z3688,Z7009,(R Z482 u26 26)⟩,⟨Z1167,Z4769,Z1167,Z1167⟩,⟨Z2142,Z5391,Z2142,Z2142⟩,⟨(R u113 Z2952 113),Z6143,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z660 79),Z3873,(R Z7204 u88 88),(R u79 Z660 79)⟩,⟨Z1428,(R Z4901 u120 120),Z1428,Z1428⟩,⟨Z2330,(R (R Z5562 u26 26) u90 90),Z2330,Z2330⟩,⟨Z3124,(R Z6373 u88 88),Z3124,Z3124⟩⟩⟩,⟨⟨⟨Z158,Z3327,Z6692,Z158⟩,⟨(R u49 (R u1 Z831 1) 49),Z4300,Z7715,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u34 Z1822 34),(R Z5129 u102 102),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2526 113),Z5821,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3551,(R Z6853 u68 68),(R u79 Z344 79)⟩,⟨(R Z1020 u68 68),(R Z4606 u102 102),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2036,(R Z5281 u102 102),Z2036,Z2036⟩,⟨(R u49 Z2717 49),(R Z6019 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z511 u90 90),Z3722,(R Z7068 u88 88),(R Z511 u90 90)⟩,⟨Z1195,Z4792,Z1195,Z1195⟩,⟨(R u108 Z2178 108),(R (R (R Z5422 u26 26) u90 90) u102 102),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2997,Z6192,Z2997,Z2997⟩⟩,⟨⟨Z694,(R (R Z3994 u26 26) u90 90),Z7277,Z694⟩,⟨Z1480,(R (R Z4938 u26 26) u90 90),Z1480,Z1480⟩,⟨Z2354,(R (R Z5586 u26 26) u90 90),Z2354,Z2354⟩,⟨Z3175,Z6435,Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3222,Z6504,(R u65 Z24 65)⟩,⟨Z722,(R Z4086 u102 102),Z7441,Z722⟩,⟨(R u96 Z1530 96),(R (R Z5012 u100 100) u102 102),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2381,(R Z5768 u100 100),Z2381,Z2381⟩⟩,⟨⟨(R u65 Z232 65),Z3412,(R Z6739 u68 68),(R u65 Z232 65)⟩,⟨Z938,(R (R Z4376 u26 26) u90 90),Z938,Z938⟩,⟨Z1911,Z5183,Z1911,Z1911⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z5854 u120 120),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3632,Z6908,(R (R Z404 u68 68) u88 88)⟩,⟨Z1078,Z4696,Z1078,Z1078⟩,⟨(R (R Z2078 u100 100) u102 102),Z5323,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u63 Z2808 63),Z6071,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z576,Z3765,Z7117,Z576⟩,⟨Z1343,(R (R Z4859 u100 100) u102 102),Z1343,Z1343⟩,⟨(R u108 Z2272 108),(R (R Z5516 u26 26) u90 90),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3061 127),Z6264,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3253 127),Z6592,(R u1 Z41 1)⟩,⟨(R u79 Z746 79),(R Z4152 u100 100),(R Z7542 u88 88),(R u79 Z746 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5044 u120 120),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5790 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨Z272,Z3458,(R Z6772 u68 68),Z272⟩,⟨Z971,(R (R Z4416 u26 26) u90 90),Z971,Z971⟩,⟨Z1978,Z5209,Z1978,Z1978⟩,⟨(R u113 Z2624 113),Z5930,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3665,(R Z6952 u88 88),(R u65 Z447 65)⟩,⟨(R u118 Z1112 118),Z4749,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2113,(R Z5375 u100 100),Z2113,Z2113⟩,⟨Z2884,Z6108,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z622 15),Z3842,Z7169,(R u15 Z622 15)⟩,⟨(R Z1393 u95 95),Z4879,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2301,(R (R (R Z5549 u26 26) u90 90) u100 100),Z2301,Z2301⟩,⟨(R u108 Z3107 108),Z6335,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 (R u96 Z3294 96) 127),Z6640,(R u1 Z104 1)⟩,⟨(R u79 Z786 79),Z4232,Z7611,(R u79 Z786 79)⟩,⟨(R Z1788 u33 33),(R (R Z5088 u26 26) u90 90),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u108 Z2498 108),(R Z5807 u102 102),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u15 Z308 15),Z3505,(R Z6809 u68 68),(R u15 Z308 15)⟩,⟨Z987,(R Z4564 u100 100),Z987,Z987⟩,⟨Z2022,Z5241,Z2022,Z2022⟩,⟨Z2667,(R Z5984 u68 68),Z2667,Z2667⟩⟩,⟨⟨Z486,Z3694,Z7018,Z486⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4775 u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u34 Z2153 34),Z5399,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u113 Z2958 113),Z6155,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z678,Z3878,(R Z7212 u88 88),Z678⟩,⟨(R u96 Z1439 96),Z4916,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2341,(R (R Z5570 u26 26) u90 90),Z2341,Z2341⟩,⟨(R u63 Z3128 63),(R Z6380 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨Z162,Z3352,Z6708,Z162⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4314 u26 26) u90 90),Z7779,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u34 Z1834 34),(R Z5152 u100 100),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2530 113),Z5826,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z359,Z3561,(R Z6866 u68 68),Z359⟩,⟨Z1025,Z4624,Z1025,Z1025⟩,⟨Z2040,Z5285,Z2040,Z2040⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6031,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z524 15),Z3737,(R Z7083 u88 88),(R u15 Z524 15)⟩,⟨(R Z1207 u32 32),Z4797,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2203,(R (R Z5429 u26 26) u90 90),Z2203,Z2203⟩,⟨Z3012,Z6204,Z3012,Z3012⟩⟩,⟨⟨Z704,(R Z4016 u102 102),(R Z7308 u88 88),Z704⟩,⟨Z1490,(R (R Z4952 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2358,Z5649,Z2358,Z2358⟩,⟨(R Z3198 u54 54),Z6447,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3209,Z6464,(R u1 Z4 1)⟩,⟨Z711,Z4032,Z7340,Z711⟩,⟨(R Z1495 u95 95),Z4964,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2363,(R Z5676 u102 102),Z2363,Z2363⟩⟩,⟨⟨Z167,Z3372,(R (R Z6717 u68 68) u88 88),Z167⟩,⟨(R Z888 u26 26),(R Z4336 u102 102),Z7795,(R Z888 u26 26)⟩,⟨Z1874,(R Z5159 u102 102),Z1874,Z1874⟩,⟨(R u113 Z2535 113),(R Z5832 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z369,Z3578,(R Z6880 u68 68),Z369⟩,⟨Z1053,(R Z4638 u120 120),Z1053,Z1053⟩,⟨Z2045,Z5296,Z2045,Z2045⟩,⟨(R u113 Z2744 113),Z6040,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3745,(R Z7092 u88 88),(R u79 Z544 79)⟩,⟨(R Z1259 u26 26),(R (R Z4814 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2214 u44 44),(R Z5466 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3017 u90 90),Z6219,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3237 63),Z6520,(R u65 Z29 65)⟩,⟨(R u15 Z730 15),Z4104,(R Z7500 u88 88),(R u15 Z730 15)⟩,⟨(R u96 Z1542 96),(R Z5021 u102 102),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R Z2395 u102 102),(R Z5773 u100 100),(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨Z247,Z3432,(R (R Z6750 u68 68) u88 88),Z247⟩,⟨Z950,(R (R Z4392 u26 26) u90 90),Z950,Z950⟩,⟨(R Z1922 u102 102),Z5196,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z5863 u120 120),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3641,Z6925,(R u1 Z414 1)⟩,⟨Z1087,Z4718,Z1087,Z1087⟩,⟨Z2083,(R (R (R Z5330 u26 26) u90 90) u100 100),Z2083,Z2083⟩,⟨(R u63 Z2826 63),Z6079,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z590 u44 44),Z3793,Z7125,(R Z590 u44 44)⟩,⟨Z1369,(R Z4864 u100 100),Z1369,Z1369⟩,⟨(R u108 Z2281 108),(R (R (R Z5523 u26 26) u90 90) u102 102),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3073,Z6284,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3260 127),Z6607,(R u65 Z66 65)⟩,⟨(R u79 Z753 79),Z4172,(R Z7551 u88 88),(R u79 Z753 79)⟩,⟨(R u34 Z1725 34),(R (R Z5059 u26 26) u90 90),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨Z2469,(R Z5795 u102 102),Z2469,Z2469⟩⟩,⟨⟨Z284,Z3467,(R Z6786 u68 68),Z284⟩,⟨Z976,Z4440,Z976,Z976⟩,⟨Z2002,(R (R Z5222 u26 26) u90 90),Z2002,Z2002⟩,⟨(R u113 Z2636 113),(R Z5959 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z459,Z3675,Z6970,Z459⟩,⟨(R Z1123 u88 88),(R Z4759 u102 102),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2130,(R Z5383 u102 102),Z2130,Z2130⟩,⟨(R u49 Z2929 49),Z6120,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z646 79),Z3858,Z7185,(R u79 Z646 79)⟩,⟨Z1414,Z4892,Z1414,Z1414⟩,⟨Z2315,(R (R (R Z5554 u26 26) u90 90) u102 102),Z2315,Z2315⟩,⟨Z3112,(R Z6355 u88 88),Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3318,Z6659,(R u65 Z130 65)⟩,⟨(R u79 Z791 79),(R (R Z4260 u26 26) u90 90),Z7636,(R u79 Z791 79)⟩,⟨(R Z1812 u100 100),(R (R (R Z5106 u26 26) u90 90) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2514 49),(R Z5813 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3525,(R Z6822 u68 68),(R u79 Z328 79)⟩,⟨Z998,(R (R Z4580 u100 100) u120 120),Z998,Z998⟩,⟨Z2029,(R Z5270 u100 100),Z2029,Z2029⟩,⟨(R Z2695 u120 120),(R Z6000 u68 68),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z500,Z3703,Z7041,Z500⟩,⟨Z1183,Z4782,Z1183,Z1183⟩,⟨(R u108 Z2165 108),Z5411,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2987 u26 26),Z6168,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z686,Z3883,Z7239,Z686⟩,⟨Z1456,(R (R Z4923 u26 26) u90 90),Z1456,Z1456⟩,⟨Z2347,(R (R Z5577 u26 26) u90 90),Z2347,Z2347⟩,⟨(R u127 Z3153 127),(R Z6399 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u118 Z3214 118),Z6479,(R u1 Z12 1)⟩,⟨Z715,Z4052,Z7380,Z715⟩,⟨Z1500,(R (R (R Z4970 u26 26) u90 90) u102 102),Z1500,Z1500⟩,⟨Z2368,(R (R Z5756 u100 100) u102 102),Z2368,Z2368⟩⟩,⟨⟨(R u1 Z206 1),Z3378,(R Z6722 u68 68),(R u1 Z206 1)⟩,⟨(R Z911 u90 90),Z4352,Z7804,(R Z911 u90 90)⟩,⟨Z1886,(R Z5163 u102 102),Z1886,Z1886⟩,⟨(R u113 Z2540 113),(R Z5840 u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z378,Z3585,Z6889,Z378⟩,⟨Z1070,Z4658,Z1070,Z1070⟩,⟨Z2049,(R Z5310 u120 120),Z2049,Z2049⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),Z6051,(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u79 Z555 79),Z3758,Z7107,(R u79 Z555 79)⟩,⟨Z1280,(R (R Z4819 u26 26) u90 90),Z1280,Z1280⟩,⟨(R u108 Z2223 108),(R Z5471 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3037 63),Z6231,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3242 63),Z6572,(R u65 Z34 65)⟩,⟨(R u15 Z735 15),Z4122,(R Z7509 u88 88),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5025 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2399 u102 102),(R Z5778 u100 100),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨Z261,Z3437,(R Z6757 u68 68),Z261⟩,⟨Z961,(R (R Z4404 u26 26) u90 90),Z961,Z961⟩,⟨(R u34 Z1931 34),Z5201,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u49 Z2596 49),(R Z5874 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3647,Z6937,(R u1 Z424 1)⟩,⟨(R Z1100 u54 54),Z4736,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2096,(R (R Z5334 u26 26) u90 90),Z2096,Z2096⟩,⟨(R u127 Z2850 127),Z6091,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u108 Z607 108),Z3826,Z7145,(R u108 Z607 108)⟩,⟨Z1376,(R Z4868 u102 102),Z1376,Z1376⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R (R (R Z5542 u26 26) u90 90) u100 100) u102 102),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R Z3094 u44 44),Z6308,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3266 63),Z6619,Z88⟩,⟨(R u15 Z759 15),Z4190,(R Z7561 u88 88),(R u15 Z759 15)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5069,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R Z2477 u44 44),(R (R Z5799 u102 102) u120 120),(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R Z295 u102 102),Z3493,(R (R Z6795 u68 68) u88 88),(R Z295 u102 102)⟩,⟨Z980,(R Z4480 u102 102),Z980,Z980⟩,⟨Z2007,(R (R Z5227 u26 26) u90 90),Z2007,Z2007⟩,⟨Z2655,(R Z5967 u68 68),Z2655,Z2655⟩⟩,⟨⟨Z472,Z3683,Z6989,Z472⟩,⟨Z1153,Z4766,Z1153,Z1153⟩,⟨Z2135,(R Z5388 u102 102),Z2135,Z2135⟩,⟨(R u113 Z2943 113),Z6136,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z657 79),Z3864,Z7199,(R u79 Z657 79)⟩,⟨(R u96 Z1425 96),Z4897,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2327,(R (R (R Z5558 u26 26) u90 90) u102 102),Z2327,Z2327⟩,⟨(R u108 Z3116 108),(R Z6368 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨Z150,Z3324,Z6671,Z150⟩,⟨(R u49 (R u1 Z821 1) 49),Z4292,Z7684,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,(R (R (R Z5112 u26 26) u90 90) u120 120),Z1817,Z1817⟩,⟨(R u49 Z2520 49),Z5817,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3545,(R Z6836 u68 68),(R u79 Z340 79)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4600 u102 102),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2033,(R Z5275 u100 100),Z2033,Z2033⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6008 u68 68),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R Z508 u90 90),Z3718,Z7056,(R Z508 u90 90)⟩,⟨Z1189,(R Z4789 u100 100),Z1189,Z1189⟩,⟨Z2172,(R (R Z5418 u26 26) u90 90),Z2172,Z2172⟩,⟨(R Z2991 u26 26),Z6184,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z691,Z3976,Z7262,Z691⟩,⟨Z1473,Z4931,Z1473,Z1473⟩,⟨Z2351,(R (R Z5583 u26 26) u90 90),Z2351,Z2351⟩,⟨(R u127 Z3164 127),Z6423,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u118 Z3218 118),Z6492,(R u65 Z21 65)⟩,⟨Z719,(R (R Z4068 u26 26) u90 90),Z7422,Z719⟩,⟨Z1520,(R (R (R Z4976 u26 26) u90 90) u120 120),Z1520,Z1520⟩,⟨Z2377,(R Z5762 u100 100),Z2377,Z2377⟩⟩,⟨⟨(R u65 Z225 65),Z3395,(R (R Z6734 u68 68) u88 88),(R u65 Z225 65)⟩,⟨(R Z915 u90 90),Z4364,Z7831,(R Z915 u90 90)⟩,⟨(R Z1894 u33 33),Z5174,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u49 Z2545 49),Z5849,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3596,Z6902,(R (R Z400 u68 68) u88 88)⟩,⟨Z1075,Z4680,Z1075,Z1075⟩,⟨Z2055,(R Z5317 u100 100),Z2055,Z2055⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6059,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨Z565,Z3762,Z7112,Z565⟩,⟨(R Z1286 u90 90),(R (R Z4825 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2241,(R (R (R Z5512 u26 26) u90 90) u102 102),Z2241,Z2241⟩,⟨(R u127 Z3051 127),Z6248,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3249 127),Z6587,(R u1 Z38 1)⟩,⟨(R u79 Z742 79),(R (R Z4136 u26 26) u90 90),(R Z7535 u88 88),(R u79 Z742 79)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5035,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5783 u100 100) u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z268,Z3454,(R (R Z6765 u68 68) u88 88),Z268⟩,⟨Z967,(R (R (R Z4412 u26 26) u90 90) u120 120),Z967,Z967⟩,⟨(R u34 Z1942 34),Z5206,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u113 Z2621 113),(R Z5898 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3656,(R Z6948 u88 88),(R u65 Z440 65)⟩,⟨(R u118 Z1109 118),Z4743,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R Z2108 u33 33),(R (R Z5339 u26 26) u90 90),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R Z2880 u54 54),Z6103,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u15 Z619 15),Z3830,Z7157,(R u15 Z619 15)⟩,⟨(R Z1389 u95 95),(R Z4872 u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3101,Z6323,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3272 63),Z6631,(R u1 Z92 1)⟩,⟨(R u15 Z765 15),(R Z4218 u102 102),Z7587,(R u15 Z765 15)⟩,⟨Z1783,Z5083,Z1783,Z1783⟩,⟨(R u108 Z2492 108),(R (R Z5804 u102 102) u120 120),(R u108 Z2492 108),(R u108 Z2492 108)⟩⟩,⟨⟨(R Z299 u102 102),Z3500,(R (R Z6802 u68 68) u88 88),(R Z299 u102 102)⟩,⟨Z984,(R (R Z4556 u100 100) u102 102),Z984,Z984⟩,⟨Z2015,(R (R (R Z5232 u26 26) u90 90) u120 120),Z2015,Z2015⟩,⟨Z2664,(R (R Z5976 u68 68) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R Z483 u26 26),Z3689,Z7012,(R Z483 u26 26)⟩,⟨Z1168,(R (R Z4770 u26 26) u90 90),Z1168,Z1168⟩,⟨(R u34 Z2144 34),Z5392,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u113 Z2953 113),Z6144,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z669,Z3874,(R Z7206 u88 88),Z669⟩,⟨Z1429,Z4905,Z1429,Z1429⟩,⟨Z2338,(R (R (R Z5563 u26 26) u90 90) u120 120),Z2338,Z2338⟩,⟨(R u63 Z3125 63),(R Z6375 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨Z159,Z3328,Z6699,Z159⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4302 u120 120),Z7717,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1828,(R (R Z5148 u100 100) u102 102),Z1828,Z1828⟩,⟨(R u113 Z2527 113),Z5823,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3553,(R Z6855 u68 68),(R u79 Z346 79)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4608 u102 102),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2037,(R (R Z5282 u102 102) u120 120),Z2037,Z2037⟩,⟨(R u49 Z2719 49),(R Z6020 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z512,Z3724,Z7070,Z512⟩,⟨Z1198,Z4793,Z1198,Z1198⟩,⟨Z2181,(R (R Z5424 u26 26) u90 90),Z2181,Z2181⟩,⟨Z3002,Z6199,Z3002,Z3002⟩⟩,⟨⟨Z695,(R (R Z3996 u26 26) u90 90),Z7279,Z695⟩,⟨Z1481,(R Z4942 u100 100),Z1481,Z1481⟩,⟨Z2355,(R Z5610 u100 100),Z2355,Z2355⟩,⟨Z3177,Z6436,Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u118 Z3223 118),Z6507,(R u65 Z25 65)⟩,⟨Z723,(R Z4088 u102 102),Z7458,Z723⟩,⟨Z1535,(R Z5014 u100 100),Z1535,Z1535⟩,⟨Z2384,(R Z5769 u100 100),Z2384,Z2384⟩⟩,⟨⟨(R u65 Z233 65),Z3413,(R Z6745 u68 68),(R u65 Z233 65)⟩,⟨Z940,(R (R (R Z4381 u26 26) u90 90) u100 100),Z940,Z940⟩,⟨Z1912,Z5186,Z1912,Z1912⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z5857 u120 120),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3633,Z6910,(R (R Z405 u68 68) u88 88)⟩,⟨Z1079,(R Z4700 u120 120),Z1079,Z1079⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5324 u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u63 Z2811 63),Z6072,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z579,Z3767,Z7119,Z579⟩,⟨Z1363,(R Z4860 u100 100),Z1363,Z1363⟩,⟨(R u108 Z2274 108),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3062 127),Z6272,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u127 Z3254 127),Z6599,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u79 Z747 79),(R Z4156 u102 102),(R Z7543 u88 88),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5047,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5791 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z273,Z3460,(R Z6776 u68 68),Z273⟩,⟨Z972,(R (R Z4418 u26 26) u90 90),Z972,Z972⟩,⟨Z1989,(R Z5212 u100 100),Z1989,Z1989⟩,⟨(R u113 Z2632 113),Z5938,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3666,(R Z6955 u88 88),(R u65 Z449 65)⟩,⟨Z1119,Z4751,Z1119,Z1119⟩,⟨Z2116,(R Z5378 u100 100),Z2116,Z2116⟩,⟨(R Z2885 u54 54),Z6112,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u15 Z630 15),Z3847,Z7171,(R u15 Z630 15)⟩,⟨Z1394,Z4883,Z1394,Z1394⟩,⟨Z2302,(R (R (R Z5550 u26 26) u90 90) u100 100),Z2302,Z2302⟩,⟨Z3108,Z6336,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3296 127),Z6643,(R u65 Z126 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4238,Z7617,(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1789 u33 33),(R Z5092 u100 100),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2504,(R (R Z5808 u102 102) u120 120),Z2504,Z2504⟩⟩,⟨⟨(R u15 Z309 15),Z3506,(R Z6811 u68 68),(R u15 Z309 15)⟩,⟨Z988,(R Z4568 u100 100),Z988,Z988⟩,⟨Z2024,Z5243,Z2024,Z2024⟩,⟨Z2670,(R Z5988 u68 68),Z2670,Z2670⟩⟩,⟨⟨Z489,Z3696,Z7019,Z489⟩,⟨(R (R Z1177 u88 88) u95 95),Z4776,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u34 Z2154 34),Z5401,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2961,Z6156,Z2961,Z2961⟩⟩,⟨⟨Z679,Z3879,(R Z7214 u88 88),Z679⟩,⟨Z1440,Z4917,Z1440,Z1440⟩,⟨Z2342,(R (R Z5572 u26 26) u90 90),Z2342,Z2342⟩,⟨(R u63 Z3138 63),(R Z6387 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨Z163,Z3353,(R Z6713 u68 68),Z163⟩,⟨Z864,(R (R Z4316 u26 26) u90 90),Z7783,Z864⟩,⟨Z1837,(R Z5153 u100 100),Z1837,Z1837⟩,⟨(R u113 Z2531 113),Z5827,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z364,Z3572,(R Z6868 u68 68),Z364⟩,⟨Z1046,Z4628,Z1046,Z1046⟩,⟨Z2041,Z5288,Z2041,Z2041⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6032,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z525 15),Z3738,(R Z7084 u88 88),(R u15 Z525 15)⟩,⟨(R Z1208 u32 32),(R (R Z4799 u26 26) u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2204,(R (R Z5430 u26 26) u90 90),Z2204,Z2204⟩,⟨(R Z3013 u90 90),Z6207,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z705,Z4018,(R Z7311 u88 88),Z705⟩,⟨Z1491,Z4953,Z1491,Z1491⟩,⟨Z2359,(R Z5665 u100 100),Z2359,Z2359⟩,⟨Z3200,Z6448,Z3200,Z3200⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3210,Z6467,(R u1 Z5 1)⟩,⟨Z712,Z4034,Z7346,Z712⟩,⟨(R Z1496 u95 95),(R (R Z4966 u26 26) u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2364,(R (R Z5753 u100 100) u102 102),Z2364,Z2364⟩⟩,⟨⟨Z194,Z3373,(R Z6718 u68 68),Z194⟩,⟨(R Z889 u26 26),Z4340,Z7799,(R Z889 u26 26)⟩,⟨Z1879,(R Z5160 u102 102),Z1879,Z1879⟩,⟨(R u113 Z2536 113),Z5833,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z372,Z3579,(R Z6882 u68 68),Z372⟩,⟨Z1057,(R Z4640 u120 120),Z1057,Z1057⟩,⟨Z2046,Z5299,Z2046,Z2046⟩,⟨(R u113 Z2745 113),Z6043,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z545 79),Z3746,(R Z7094 u88 88),(R u79 Z545 79)⟩,⟨(R Z1260 u26 26),(R (R (R Z4816 u26 26) u90 90) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2217 108),(R Z5468 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3018,Z6220,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3238 63),Z6524,(R u65 Z30 65)⟩,⟨(R u15 Z731 15),Z4108,(R Z7501 u88 88),(R u15 Z731 15)⟩,⟨(R Z1551 u90 90),(R Z5022 u102 102),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R Z2396 u102 102),(R Z5774 u100 100),(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨Z249,Z3433,(R Z6752 u68 68),Z249⟩,⟨Z951,(R (R Z4394 u26 26) u90 90),Z951,Z951⟩,⟨Z1923,(R Z5198 u100 100),Z1923,Z1923⟩,⟨(R u113 Z2576 113),Z5864,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3642,(R Z6932 u88 88),(R u1 Z415 1)⟩,⟨Z1088,(R Z4724 u120 120),Z1088,Z1088⟩,⟨Z2084,(R (R (R Z5331 u26 26) u90 90) u102 102),Z2084,Z2084⟩,⟨(R u127 Z2846 127),Z6080,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u108 Z595 108),Z3794,Z7127,(R u108 Z595 108)⟩,⟨Z1370,(R (R Z4865 u100 100) u120 120),Z1370,Z1370⟩,⟨(R u108 Z2284 108),(R (R Z5528 u26 26) u90 90),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3082,Z6291,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 (R Z3263 u95 95) 127),Z6608,(R u65 Z67 65)⟩,⟨(R u79 Z755 79),Z4174,(R Z7553 u88 88),(R u79 Z755 79)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R Z5063 u100 100),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨Z2470,(R Z5796 u102 102),Z2470,Z2470⟩⟩,⟨⟨Z285,Z3488,(R Z6790 u68 68),Z285⟩,⟨Z977,Z4448,Z977,Z977⟩,⟨Z2003,(R (R Z5223 u26 26) u90 90),Z2003,Z2003⟩,⟨Z2645,(R Z5960 u68 68),Z2645,Z2645⟩⟩,⟨⟨Z460,Z3677,Z6971,Z460⟩,⟨Z1129,Z4761,Z1129,Z1129⟩,⟨Z2131,(R Z5385 u102 102),Z2131,Z2131⟩,⟨(R u49 Z2930 49),Z6124,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z647 79),Z3860,Z7191,(R u79 Z647 79)⟩,⟨(R (R Z1415 u26 26) u32 32),Z4893,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2318,(R (R (R Z5555 u26 26) u90 90) u102 102),Z2318,Z2318⟩,⟨(R u108 Z3113 108),(R Z6356 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3319,Z6660,(R Z139 u68 68)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4268,Z7640,(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1813 u100 100),(R (R Z5108 u26 26) u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2515 49),(R (R Z5814 u102 102) u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3528,(R Z6826 u68 68),(R u79 Z331 79)⟩,⟨Z1000,(R Z4592 u102 102),Z1000,Z1000⟩,⟨Z2030,(R Z5271 u100 100),Z2030,Z2030⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z6003 u68 68),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨Z503,Z3704,Z7042,Z503⟩,⟨Z1185,Z4784,Z1185,Z1185⟩,⟨(R u108 Z2166 108),(R Z5412 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2988 u26 26),Z6172,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z688,Z3884,Z7240,Z688⟩,⟨Z1466,(R Z4927 u100 100),Z1466,Z1466⟩,⟨Z2348,(R (R Z5579 u26 26) u90 90),Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R Z6400 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3215,Z6480,(R (R u1 Z18 1) u33 33)⟩,⟨Z716,Z4058,(R Z7400 u88 88),Z716⟩,⟨Z1508,(R (R Z4972 u26 26) u90 90),Z1508,Z1508⟩,⟨Z2369,(R (R Z5757 u100 100) u102 102),Z2369,Z2369⟩⟩,⟨⟨(R u1 Z212 1),Z3380,(R Z6724 u68 68),(R u1 Z212 1)⟩,⟨(R Z912 u90 90),Z4354,Z7812,(R Z912 u90 90)⟩,⟨Z1891,(R Z5164 u102 102),Z1891,Z1891⟩,⟨Z2541,Z5843,Z2541,Z2541⟩⟩,⟨⟨Z379,Z3589,Z6890,Z379⟩,⟨Z1071,Z4660,Z1071,Z1071⟩,⟨Z2050,(R Z5311 u120 120),Z2050,Z2050⟩,⟨(R (R u118 Z2801 118) u120 120),Z6052,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨(R u79 Z556 79),Z3759,Z7109,(R u79 Z556 79)⟩,⟨(R Z1282 u90 90),(R (R Z4822 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2224 108),(R Z5476 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3045 127),Z6232,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3244 63),Z6575,Z35⟩,⟨(R u15 Z737 15),Z4128,(R Z7515 u88 88),(R u15 Z737 15)⟩,⟨(R u96 Z1644 96),(R Z5028 u102 102),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2400 u102 102),(R Z5779 u100 100),(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨Z262,Z3439,(R Z6760 u68 68),Z262⟩,⟨Z964,(R (R Z4408 u26 26) u90 90),Z964,Z964⟩,⟨Z1933,Z5202,Z1933,Z1933⟩,⟨(R u49 Z2597 49),Z5882,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3649,Z6939,(R u1 Z426 1)⟩,⟨(R Z1102 u54 54),(R (R Z4737 u26 26) u90 90),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z2104 u33 33),(R (R Z5336 u26 26) u90 90),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u127 Z2852 127),Z6092,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u108 Z610 108),Z3827,Z7148,(R u108 Z610 108)⟩,⟨Z1381,(R Z4869 u102 102),Z1381,Z1381⟩,⟨(R u108 Z2291 108),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R Z3096 u44 44),Z6315,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u63 Z3267 63),Z6620,(R u1 Z89 1)⟩,⟨(R u15 Z760 15),(R (R Z4198 u26 26) u90 90),(R Z7563 u88 88),(R u15 Z760 15)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R Z5074 u26 26) u90 90),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2478,(R Z5801 u102 102),Z2478,Z2478⟩⟩,⟨⟨(R Z296 u102 102),Z3495,(R (R Z6797 u68 68) u88 88),(R Z296 u102 102)⟩,⟨Z981,Z4484,Z981,Z981⟩,⟨Z2009,(R (R Z5228 u26 26) u90 90),Z2009,Z2009⟩,⟨Z2656,(R Z5968 u68 68),Z2656,Z2656⟩⟩,⟨⟨(R Z480 u26 26),Z3684,Z7002,(R Z480 u26 26)⟩,⟨Z1154,Z4767,Z1154,Z1154⟩,⟨Z2136,(R Z5389 u102 102),Z2136,Z2136⟩,⟨(R u113 Z2946 113),Z6139,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z658 79),Z3866,(R Z7202 u88 88),(R u79 Z658 79)⟩,⟨(R u96 Z1426 96),(R Z4898 u120 120),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2328,(R (R Z5559 u26 26) u90 90),Z2328,Z2328⟩,⟨(R u108 Z3117 108),(R Z6371 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨Z151,Z3325,Z6672,Z151⟩,⟨(R u49 (R u1 Z827 1) 49),Z4296,Z7698,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u34 Z1819 34),(R (R Z5113 u26 26) u90 90),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z5818,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3546,(R Z6848 u68 68),(R u79 Z341 79)⟩,⟨(R Z1018 u88 88),(R Z4602 u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2034,(R Z5277 u102 102),Z2034,Z2034⟩,⟨Z2700,(R Z6015 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R Z509 u90 90),Z3719,Z7057,(R Z509 u90 90)⟩,⟨Z1192,(R Z4790 u102 102),Z1192,Z1192⟩,⟨(R u108 Z2174 108),(R (R Z5419 u26 26) u90 90),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2992,Z6187,Z2992,Z2992⟩⟩,⟨⟨Z692,Z3980,Z7274,Z692⟩,⟨Z1478,Z4935,Z1478,Z1478⟩,⟨Z2352,(R (R (R Z5584 u26 26) u90 90) u120 120),Z2352,Z2352⟩,⟨(R u127 Z3165 127),Z6424,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u118 Z3220 118),Z6500,(R u65 Z22 65)⟩,⟨Z720,Z4076,Z7423,Z720⟩,⟨(R u96 Z1528 96),(R (R Z4977 u26 26) u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2378,(R Z5764 u100 100),Z2378,Z2378⟩⟩,⟨⟨(R u65 Z226 65),Z3397,(R Z6736 u68 68),(R u65 Z226 65)⟩,⟨Z917,(R (R Z4372 u26 26) u90 90),Z7839,Z917⟩,⟨(R Z1896 u33 33),Z5178,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z5850 u120 120),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩⟩,⟨⟨(R Z401 u68 68),Z3613,(R Z6903 u88 88),(R Z401 u68 68)⟩,⟨Z1076,(R Z4684 u120 120),Z1076,Z1076⟩,⟨Z2065,(R Z5318 u102 102),Z2065,Z2065⟩,⟨(R (R u118 (R Z2805 u102 102) 118) u120 120),Z6067,(R (R u118 (R Z2805 u102 102) 118) u120 120),(R (R u118 (R Z2805 u102 102) 118) u120 120)⟩⟩,⟨⟨Z567,Z3763,Z7114,Z567⟩,⟨Z1287,(R Z4828 u100 100),Z1287,Z1287⟩,⟨(R u108 Z2269 108),(R (R Z5514 u26 26) u90 90),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3056 127),Z6252,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u127 Z3250 127),Z6588,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u79 Z743 79),Z4140,(R Z7536 u88 88),(R u79 Z743 79)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5037,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5785 u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z269,Z3455,(R Z6767 u68 68),Z269⟩,⟨Z969,(R (R Z4413 u26 26) u90 90),Z969,Z969⟩,⟨(R Z1948 u54 54),Z5207,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2622 113),Z5918,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3661,(R Z6950 u88 88),(R u65 Z441 65)⟩,⟨Z1110,Z4746,Z1110,Z1110⟩,⟨(R Z2109 u33 33),(R Z5342 u100 100),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R Z2882 u54 54),Z6104,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R u15 Z620 15),Z3831,Z7159,(R u15 Z620 15)⟩,⟨(R Z1390 u95 95),(R (R Z4873 u102 102) u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2295,(R (R (R Z5547 u26 26) u90 90) u100 100),Z2295,Z2295⟩,⟨(R u108 Z3105 108),Z6327,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 Z3291 127),Z6632,(R u1 Z100 1)⟩,⟨(R u15 Z767 15),Z4224,Z7601,(R u15 Z767 15)⟩,⟨(R Z1786 u33 33),Z5084,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u108 Z2493 108),(R Z5805 u102 102),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨Z300,Z3501,(R (R Z6803 u68 68) u88 88),Z300⟩,⟨Z985,(R Z4560 u100 100),Z985,Z985⟩,⟨Z2016,(R (R Z5233 u26 26) u90 90),Z2016,Z2016⟩,⟨Z2665,(R Z5979 u68 68),Z2665,Z2665⟩⟩,⟨⟨(R Z484 u26 26),Z3690,Z7013,(R Z484 u26 26)⟩,⟨Z1171,Z4771,Z1171,Z1171⟩,⟨(R u34 Z2145 34),Z5393,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u113 Z2955 113),Z6147,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z671,Z3875,(R Z7208 u88 88),Z671⟩,⟨(R u96 Z1437 96),(R (R Z4907 u26 26) u90 90),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2339,(R (R Z5564 u26 26) u90 90),Z2339,Z2339⟩,⟨(R u63 Z3126 63),(R Z6376 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨Z160,Z3335,Z6700,Z160⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4304 u120 120),Z7772,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u34 Z1830 34),(R Z5150 u100 100),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2528 113),Z5824,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z353,Z3559,(R Z6856 u68 68),Z353⟩,⟨(R (R Z1022 u68 68) u88 88),(R (R Z4610 u102 102) u120 120),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2038,(R Z5283 u102 102),Z2038,Z2038⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6027 u68 68),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u15 Z518 15),Z3733,Z7071,(R u15 Z518 15)⟩,⟨Z1201,Z4795,Z1201,Z1201⟩,⟨(R Z2187 u98 98),(R (R Z5427 u26 26) u90 90),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3003,Z6200,Z3003,Z3003⟩⟩,⟨⟨Z702,Z4000,Z7291,Z702⟩,⟨Z1482,(R Z4943 u102 102),Z1482,Z1482⟩,⟨Z2356,(R Z5613 u100 100),Z2356,Z2356⟩,⟨Z3189,Z6439,Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3226,Z6511,(R u65 Z26 65)⟩,⟨(R u15 Z727 15),Z4092,Z7471,(R u15 Z727 15)⟩,⟨Z1536,(R Z5015 u100 100),Z1536,Z1536⟩,⟨Z2386,(R Z5770 u100 100),Z2386,Z2386⟩⟩,⟨⟨(R u65 Z237 65),Z3417,(R Z6747 u68 68),(R u65 Z237 65)⟩,⟨Z941,(R (R (R Z4384 u26 26) u90 90) u100 100),Z941,Z941⟩,⟨(R Z1918 u102 102),Z5193,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2569 113),Z5859,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z406,Z3635,Z6914,Z406⟩,⟨Z1081,(R Z4710 u120 120),Z1081,Z1081⟩,⟨(R (R Z2080 u102 102) u120 120),Z5325,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u63 Z2814 63),Z6073,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z582,Z3771,Z7120,Z582⟩,⟨Z1364,(R Z4861 u100 100),Z1364,Z1364⟩,⟨(R u108 Z2275 108),(R (R Z5519 u26 26) u90 90),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3063 127),Z6279,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3255 127),Z6600,(R u1 Z43 1)⟩,⟨(R u79 Z748 79),Z4160,(R Z7546 u88 88),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5050,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5792 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨Z275,Z3463,(R Z6780 u68 68),Z275⟩,⟨Z973,(R (R Z4420 u26 26) u90 90),Z973,Z973⟩,⟨Z1990,Z5218,Z1990,Z1990⟩,⟨(R u113 Z2633 113),Z5942,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3668,(R Z6956 u88 88),(R u65 Z450 65)⟩,⟨(R u118 Z1120 118),Z4752,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2121,(R (R Z5379 u100 100) u120 120),Z2121,Z2121⟩,⟨Z2912,(R Z6115 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z633 15),Z3848,(R Z7174 u88 88),(R u15 Z633 15)⟩,⟨Z1402,Z4884,Z1402,Z1402⟩,⟨Z2303,(R (R (R Z5551 u26 26) u90 90) u102 102),Z2303,Z2303⟩,⟨(R u108 Z3109 108),Z6339,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 (R u96 Z3297 96) 127),Z6644,(R u65 Z127 65)⟩,⟨(R u79 Z788 79),Z4250,Z7622,(R u79 Z788 79)⟩,⟨(R Z1791 u33 33),(R Z5093 u102 102),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2509 49),(R Z5809 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3510,(R Z6814 u68 68),(R u15 Z315 15)⟩,⟨Z989,(R Z4572 u100 100),Z989,Z989⟩,⟨Z2025,(R Z5249 u102 102),Z2025,Z2025⟩,⟨Z2671,(R Z5995 u68 68),Z2671,Z2671⟩⟩,⟨⟨Z492,Z3697,Z7021,Z492⟩,⟨(R (R Z1179 u88 88) u95 95),Z4777,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2155,Z5404,Z2155,Z2155⟩,⟨Z2965,Z6159,Z2965,Z2965⟩⟩,⟨⟨Z680,Z3880,Z7226,Z680⟩,⟨(R Z1444 u90 90),Z4920,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2343,(R (R Z5573 u26 26) u90 90),Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R Z6388 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨Z164,Z3355,(R Z6714 u68 68),Z164⟩,⟨(R Z885 u26 26),Z4320,Z7784,(R Z885 u26 26)⟩,⟨(R Z1843 u44 44),(R (R Z5154 u100 100) u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2532 113),Z5828,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z365,Z3574,(R Z6870 u68 68),Z365⟩,⟨Z1048,Z4632,Z1048,Z1048⟩,⟨Z2042,(R Z5289 u120 120),Z2042,Z2042⟩,⟨(R u113 Z2738 113),Z6035,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3739,(R Z7088 u88 88),(R u15 Z531 15)⟩,⟨Z1235,Z4800,Z1235,Z1235⟩,⟨(R Z2210 u44 44),(R Z5444 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3014 u90 90),Z6208,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z707,Z4022,(R Z7313 u88 88),Z707⟩,⟨Z1492,(R Z4956 u100 100),Z1492,Z1492⟩,⟨Z2360,(R (R Z5669 u100 100) u120 120),Z2360,Z2360⟩,⟨(R Z3201 u54 54),Z6459,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u118 Z3211 118),Z6471,(R u1 Z8 1)⟩,⟨Z713,Z4036,Z7367,Z713⟩,⟨(R Z1497 u95 95),(R (R Z4967 u26 26) u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2366,(R (R Z5754 u100 100) u102 102),Z2366,Z2366⟩⟩,⟨⟨(R u1 Z200 1),Z3375,(R Z6719 u68 68),(R u1 Z200 1)⟩,⟨Z902,Z4344,Z7800,Z902⟩,⟨Z1880,(R Z5161 u102 102),Z1880,Z1880⟩,⟨(R u113 Z2537 113),Z5834,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z375,Z3581,Z6886,Z375⟩,⟨Z1058,Z4656,Z1058,Z1058⟩,⟨Z2047,Z5303,Z2047,Z2047⟩,⟨(R u118 Z2788 118),(R Z6047 u88 88),(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u79 Z550 79),Z3749,Z7101,(R u79 Z550 79)⟩,⟨Z1273,(R (R (R Z4817 u26 26) u90 90) u102 102),Z1273,Z1273⟩,⟨(R u108 Z2218 108),(R Z5469 u100 100),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3024 63),Z6223,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3239 63),Z6531,(R u65 Z31 65)⟩,⟨(R u15 Z732 15),(R Z4112 u120 120),(R Z7503 u88 88),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5023 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2397,(R Z5775 u100 100),Z2397,Z2397⟩⟩,⟨⟨Z257,Z3434,(R Z6753 u68 68),Z257⟩,⟨Z952,(R (R Z4396 u26 26) u90 90),Z952,Z952⟩,⟨(R u34 Z1925 34),(R Z5199 u102 102),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2594,(R Z5866 u120 120),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z421 1),Z3644,Z6934,(R u1 Z421 1)⟩,⟨Z1090,Z4734,Z1090,Z1090⟩,⟨Z2087,(R (R Z5332 u26 26) u90 90),Z2087,Z2087⟩,⟨(R u127 Z2847 127),Z6087,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u108 Z601 108),Z3799,Z7142,(R u108 Z601 108)⟩,⟨Z1371,(R Z4866 u100 100),Z1371,Z1371⟩,⟨(R u108 Z2287 108),(R (R (R Z5529 u26 26) u90 90) u120 120),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3086,Z6292,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3264,Z6615,(R u65 Z69 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4176,(R Z7554 u88 88),(R (R u79 Z757 79) u95 95)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z5064 u102 102),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R Z2475 u44 44),(R Z5797 u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨Z287,Z3489,(R (R Z6793 u68 68) u88 88),Z287⟩,⟨Z978,Z4456,Z978,Z978⟩,⟨Z2004,(R (R (R Z5225 u26 26) u90 90) u100 100),Z2004,Z2004⟩,⟨Z2647,(R Z5963 u68 68),Z2647,Z2647⟩⟩,⟨⟨Z463,Z3680,Z6975,Z463⟩,⟨Z1130,Z4763,Z1130,Z1130⟩,⟨Z2133,(R Z5386 u102 102),Z2133,Z2133⟩,⟨(R u49 Z2932 49),Z6128,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z648 79),Z3861,Z7193,(R u79 Z648 79)⟩,⟨(R Z1418 u26 26),Z4894,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2319,(R (R (R (R Z5556 u26 26) u90 90) u102 102) u120 120),Z2319,Z2319⟩,⟨(R u108 Z3114 108),(R Z6359 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨Z146,Z3320,Z6663,Z146⟩,⟨(R u79 Z793 79),(R Z4274 u100 100),Z7670,(R u79 Z793 79)⟩,⟨(R Z1814 u100 100),(R (R Z5109 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2517 49),(R (R Z5815 u102 102) u120 120),(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3531,(R Z6830 u68 68),(R u79 Z334 79)⟩,⟨Z1005,(R Z4593 u102 102),Z1005,Z1005⟩,⟨Z2031,(R Z5273 u100 100),Z2031,Z2031⟩,⟨(R Z2697 u100 100),(R Z6004 u68 68),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z506 u90 90),Z3706,Z7050,(R Z506 u90 90)⟩,⟨Z1186,(R (R Z4785 u26 26) u90 90),Z1186,Z1186⟩,⟨Z2168,Z5414,Z2168,Z2168⟩,⟨(R Z2989 u26 26),(R Z6179 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z689,Z3885,Z7241,Z689⟩,⟨Z1470,(R Z4928 u102 102),Z1470,Z1470⟩,⟨Z2349,(R (R (R Z5581 u26 26) u90 90) u120 120),Z2349,Z2349⟩,⟨(R u127 Z3162 127),Z6416,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3216,Z6483,(R u65 Z19 65)⟩,⟨Z717,Z4060,(R Z7404 u88 88),Z717⟩,⟨Z1509,(R (R Z4974 u26 26) u90 90),Z1509,Z1509⟩,⟨Z2370,(R (R (R Z5758 u100 100) u102 102) u120 120),Z2370,Z2370⟩⟩,⟨⟨(R u1 Z213 1),Z3392,(R Z6728 u68 68),(R u1 Z213 1)⟩,⟨Z913,Z4356,Z7820,Z913⟩,⟨(R Z1892 u33 33),Z5166,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u49 Z2543 49),(R Z5844 u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z383,Z3591,Z6894,Z383⟩,⟨Z1072,(R Z4664 u120 120),Z1072,Z1072⟩,⟨Z2051,(R (R Z5313 u26 26) u90 90),Z2051,Z2051⟩,⟨(R (R u118 (R Z2802 u102 102) 118) u120 120),Z6055,(R (R u118 (R Z2802 u102 102) 118) u120 120),(R (R u118 (R Z2802 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u79 Z557 79),Z3760,Z7110,(R u79 Z557 79)⟩,⟨(R Z1283 u90 90),(R (R (R Z4823 u26 26) u90 90) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2225 108),(R (R Z5509 u26 26) u90 90),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3049 127),(R Z6240 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3247 63),Z6579,(R u1 Z36 1)⟩,⟨(R u15 Z739 15),Z4132,(R Z7518 u88 88),(R u15 Z739 15)⟩,⟨(R u96 Z1645 96),Z5029,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2401,(R (R Z5780 u100 100) u120 120),Z2401,Z2401⟩⟩,⟨⟨Z263,Z3451,(R Z6761 u68 68),Z263⟩,⟨Z965,(R (R (R Z4409 u26 26) u90 90) u120 120),Z965,Z965⟩,⟨(R u34 Z1935 34),Z5204,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u49 Z2598 49),Z5886,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3651,Z6943,(R u65 Z434 65)⟩,⟨Z1107,Z4738,Z1107,Z1107⟩,⟨(R Z2105 u33 33),(R (R (R Z5337 u26 26) u90 90) u120 120),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R Z2855 u120 120),Z6099,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z612 u68 68),Z3828,Z7151,(R Z612 u68 68)⟩,⟨Z1382,(R Z4870 u102 102),Z1382,Z1382⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R (R Z5544 u26 26) u90 90) u100 100),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3099,Z6319,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u63 Z3269 63),Z6627,(R u1 Z90 1)⟩,⟨(R u15 Z762 15),(R (R Z4200 u26 26) u90 90),(R Z7565 u88 88),(R u15 Z762 15)⟩,⟨Z1765,(R Z5078 u100 100),Z1765,Z1765⟩,⟨(R Z2479 u44 44),(R Z5802 u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R Z297 u102 102),Z3496,(R (R Z6798 u68 68) u88 88),(R Z297 u102 102)⟩,⟨Z982,Z4496,Z982,Z982⟩,⟨Z2010,(R (R Z5230 u26 26) u90 90),Z2010,Z2010⟩,⟨Z2657,(R Z5972 u68 68),Z2657,Z2657⟩⟩,⟨⟨Z481,Z3686,Z7006,Z481⟩,⟨Z1155,Z4768,Z1155,Z1155⟩,⟨(R u34 Z2141 34),Z5390,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u113 Z2947 113),Z6140,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z659 79),Z3868,(R Z7203 u88 88),(R u79 Z659 79)⟩,⟨(R u96 Z1427 96),Z4900,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2329,(R (R Z5561 u26 26) u90 90),Z2329,Z2329⟩,⟨Z3119,(R Z6372 u88 88),Z3119,Z3119⟩⟩⟩,⟨⟨⟨Z152,Z3326,Z6691,Z152⟩,⟨(R u49 (R u1 Z830 1) 49),Z4298,Z7702,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u34 Z1821 34),(R (R Z5114 u26 26) u90 90),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2525 113),Z5819,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3547,(R Z6849 u68 68),(R u79 Z343 79)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z4604 u102 102),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2035,(R Z5278 u102 102),Z2035,Z2035⟩,⟨(R u49 Z2712 49),(R Z6016 u68 68),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z510 u90 90),Z3721,Z7067,(R Z510 u90 90)⟩,⟨Z1194,Z4791,Z1194,Z1194⟩,⟨(R u108 Z2175 108),(R (R (R Z5421 u26 26) u90 90) u100 100),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2994,Z6188,Z2994,Z2994⟩⟩,⟨⟨Z693,Z3992,Z7275,Z693⟩,⟨Z1479,Z4937,Z1479,Z1479⟩,⟨Z2353,(R (R (R Z5585 u26 26) u90 90) u120 120),Z2353,Z2353⟩,⟨(R u127 Z3166 127),Z6428,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u118 Z3221 118),Z6503,(R u65 Z23 65)⟩,⟨Z721,(R Z4084 u100 100),Z7437,Z721⟩,⟨(R u96 Z1529 96),(R (R Z4978 u26 26) u90 90),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2380,(R (R Z5765 u100 100) u120 120),Z2380,Z2380⟩⟩,⟨⟨(R u65 Z227 65),Z3399,(R Z6737 u68 68),(R u65 Z227 65)⟩,⟨Z922,(R (R Z4374 u26 26) u90 90),Z922,Z922⟩,⟨(R Z1897 u33 33),Z5179,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2550 49),Z5853,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3620,Z6906,(R Z403 u88 88)⟩,⟨Z1077,Z4688,Z1077,Z1077⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z5321,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨Z2806,Z6068,Z2806,Z2806⟩⟩,⟨⟨Z573,Z3764,Z7115,Z573⟩,⟨Z1341,(R Z4835 u120 120),Z1341,Z1341⟩,⟨(R u108 Z2271 108),(R (R Z5515 u26 26) u90 90),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3057 127),Z6260,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3251 127),Z6591,(R u1 Z40 1)⟩,⟨(R u79 Z744 79),Z4144,(R Z7539 u88 88),(R u79 Z744 79)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z5038,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5789 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z270,Z3456,(R Z6770 u68 68),Z270⟩,⟨Z970,(R (R Z4414 u26 26) u90 90),Z970,Z970⟩,⟨Z1977,(R (R Z5208 u26 26) u90 90),Z1977,Z1977⟩,⟨(R u113 Z2623 113),Z5922,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3663,(R Z6951 u88 88),(R u65 Z446 65)⟩,⟨(R u118 Z1111 118),(R Z4748 u120 120),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2110,(R (R Z5373 u100 100) u102 102),Z2110,Z2110⟩,⟨(R Z2883 u54 54),Z6107,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u15 Z621 15),Z3832,Z7162,(R u15 Z621 15)⟩,⟨(R Z1392 u95 95),(R Z4874 u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2300,(R (R (R (R Z5548 u26 26) u90 90) u100 100) u120 120),Z2300,Z2300⟩,⟨Z3106,Z6328,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z3293 127),Z6639,(R u1 Z103 1)⟩,⟨(R u79 Z785 79),Z4225,Z7604,(R u79 Z785 79)⟩,⟨(R Z1787 u33 33),Z5087,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u108 Z2497 108),(R Z5806 u102 102),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u15 Z302 15),Z3503,(R (R Z6805 u68 68) u88 88),(R u15 Z302 15)⟩,⟨Z986,(R Z4562 u100 100),Z986,Z986⟩,⟨Z2019,(R (R Z5234 u26 26) u90 90),Z2019,Z2019⟩,⟨Z2666,(R Z5983 u68 68),Z2666,Z2666⟩⟩,⟨⟨(R Z485 u26 26),Z3691,Z7016,(R Z485 u26 26)⟩,⟨Z1174,(R Z4774 u100 100),Z1174,Z1174⟩,⟨Z2146,(R Z5394 u120 120),Z2146,Z2146⟩,⟨(R u113 Z2956 113),Z6148,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z677,Z3877,(R Z7211 u88 88),Z677⟩,⟨(R u96 Z1438 96),(R Z4912 u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2340,(R (R (R Z5569 u26 26) u90 90) u120 120),Z2340,Z2340⟩,⟨(R u63 Z3127 63),(R Z6379 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨Z161,Z3351,Z6707,Z161⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4313 u26 26) u90 90),Z7773,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u34 Z1831 34),(R Z5151 u100 100),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2529 113),(R Z5825 u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z354,Z3560,(R Z6860 u68 68),Z354⟩,⟨Z1023,(R (R Z4612 u102 102) u120 120),Z1023,Z1023⟩,⟨Z2039,(R Z5284 u102 102),Z2039,Z2039⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6028 u68 68),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u15 Z519 15),Z3735,Z7081,(R u15 Z519 15)⟩,⟨(R Z1203 u32 32),(R Z4796 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2189,(R (R (R Z5428 u26 26) u90 90) u120 120),Z2189,Z2189⟩,⟨Z3005,Z6203,Z3005,Z3005⟩⟩,⟨⟨Z703,(R Z4012 u100 100),Z7296,Z703⟩,⟨Z1483,Z4948,Z1483,Z1483⟩,⟨Z2357,(R (R Z5614 u100 100) u120 120),Z2357,Z2357⟩,⟨Z3196,Z6440,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z3234 63),Z6512,(R u65 Z27 65)⟩,⟨(R u15 Z728 15),Z4098,(R Z7494 u88 88),(R u15 Z728 15)⟩,⟨(R u96 Z1540 96),(R Z5017 u100 100),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨Z2390,(R (R Z5771 u100 100) u120 120),Z2390,Z2390⟩⟩,⟨⟨(R u65 Z238 65),Z3418,(R Z6748 u68 68),(R u65 Z238 65)⟩,⟨Z948,(R (R (R Z4386 u26 26) u90 90) u102 102),Z948,Z948⟩,⟨(R Z1919 u102 102),(R (R Z5194 u26 26) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2571 113),(R Z5860 u120 120),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3637,Z6917,(R u1 Z408 1)⟩,⟨Z1082,(R Z4712 u120 120),Z1082,Z1082⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5327 u26 26) u90 90),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u63 Z2815 63),Z6075,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z587 u44 44),Z3773,Z7121,(R Z587 u44 44)⟩,⟨Z1366,(R Z4862 u100 100),Z1366,Z1366⟩,⟨(R u108 Z2278 108),(R (R Z5520 u26 26) u90 90),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3068,Z6280,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u127 Z3257 127),Z6603,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u79 Z750 79),Z4168,(R Z7548 u88 88),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5053,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5793 u102 102) u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z276,Z3464,(R Z6782 u68 68),Z276⟩,⟨Z974,(R Z4432 u100 100),Z974,Z974⟩,⟨Z1998,(R Z5219 u120 120),Z1998,Z1998⟩,⟨(R u113 Z2634 113),(R Z5955 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3670,(R Z6958 u88 88),(R u65 Z452 65)⟩,⟨(R u118 Z1121 118),(R (R Z4754 u26 26) u90 90),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2122,(R Z5380 u100 100),Z2122,Z2122⟩,⟨(R u49 Z2920 49),(R Z6116 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z634 15),Z3849,Z7176,(R u15 Z634 15)⟩,⟨Z1403,Z4889,Z1403,Z1403⟩,⟨Z2304,(R (R (R Z5552 u26 26) u90 90) u102 102),Z2304,Z2304⟩,⟨Z3110,Z6347,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 (R u96 Z3300 96) 127),Z6651,(R u65 Z128 65)⟩,⟨(R u79 Z789 79),Z4252,Z7629,(R u79 Z789 79)⟩,⟨Z1808,(R (R Z5102 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u49 Z2510 49),(R Z5810 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3517,(R Z6817 u68 68),(R u15 Z318 15)⟩,⟨Z990,(R Z4574 u100 100),Z990,Z990⟩,⟨Z2027,(R (R Z5268 u100 100) u102 102),Z2027,Z2027⟩,⟨Z2688,(R Z5996 u68 68),Z2688,Z2688⟩⟩,⟨⟨Z496,Z3699,Z7031,Z496⟩,⟨(R (R Z1180 u88 88) u95 95),Z4780,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u34 Z2156 34),(R Z5405 u120 120),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2977,Z6160,Z2977,Z2977⟩⟩,⟨⟨Z683,Z3881,Z7231,Z683⟩,⟨Z1447,Z4921,Z1447,Z1447⟩,⟨Z2344,(R (R (R Z5574 u26 26) u90 90) u120 120),Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z6391 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨Z165,Z3357,(R Z6715 u68 68),Z165⟩,⟨(R Z886 u26 26),Z4324,Z7791,(R Z886 u26 26)⟩,⟨Z1871,(R Z5157 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2533 113),Z5830,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z366,Z3575,(R Z6871 u68 68),Z366⟩,⟨Z1051,Z4634,Z1051,Z1051⟩,⟨Z2043,Z5292,Z2043,Z2043⟩,⟨(R u113 Z2739 113),Z6036,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3741,(R Z7089 u88 88),(R u79 Z539 79)⟩,⟨Z1247,(R Z4810 u120 120),Z1247,Z1247⟩,⟨(R Z2211 u44 44),(R (R Z5464 u100 100) u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3015 u90 90),Z6211,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z708,Z4024,(R Z7317 u88 88),Z708⟩,⟨Z1493,Z4962,Z1493,Z1493⟩,⟨Z2361,(R Z5674 u102 102),Z2361,Z2361⟩,⟨(R Z3203 u54 54),Z6460,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36759 ok36759)
