import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35936 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056439) (lf 115457848393736) (lf 57349)) (node (lf 8486322024707295297670) (lf 819750800632234030) (lf 1044946171204288560) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 981880382318772270) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 108864469516324) (lf 1876069) (lf 1876069))) (node (node (lf 11342520453) (lf 3326245) (lf 81367081975828) (lf 11342520453)) (node (lf 131403384971431) (lf 136352529055816) (lf 115461338054716) (lf 131403384971431)) (node (lf 131405532717255) (lf 7896134310629814681664) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040960235) (lf 129755190755376) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013756563) (lf 3211601) (lf 1044936275599491108) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 864776895462899740) (lf 127557442535506) (lf 9076653868811560468630)) (node (lf 64327672045589) (lf 1117024657037197388) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852679251) (lf 909835989198389318) (lf 7852679251) (lf 7852679251))) (node (node (lf 85837127663780156267462668) (lf 3187075) (lf 8707745999584586399782) (lf 85837127663780156267462668)) (node (lf 532543) (lf 864783492532666408) (lf 532543) (lf 532543)) (node (lf 68725718556749) (lf 14966390792) (lf 68725718556749) (lf 68725718556749)) (node (lf 136905641238713) (lf 630578717038575624) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597575) (lf 8658034753) (lf 7453151215494289850380) (lf 1597575)) (node (lf 57728185999397) (lf 878307492667850806) (lf 101167015591986) (lf 57728185999397)) (node (lf 43435877294091) (lf 9298276001523035996206) (lf 43435877294091) (lf 43435877294091)) (node (lf 16443547845) (lf 129749620613156) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143932939) (lf 3227955) (lf 107762072190996) (lf 42333143932939)) (node (lf 63225878470707) (lf 138549404860492) (lf 7748542345840383574084) (lf 63225878470707)) (node (lf 62128917192781) (lf 116553870311496) (lf 62128917192781) (lf 62128917192781)) (node (lf 13429734148749317144652) (lf 990889780932476978) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1745045) (lf 3359067) (lf 1062960569982205988) (lf 1745045)) (node (lf 16711622839) (lf 981870486714155036) (lf 16711622839) (lf 16711622839)) (node (lf 1098995421161226388) (lf 8265123246295321624660) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867093) (lf 14966931530) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 778273) (lf 13086818339) (lf 936842186350526506) (lf 778273)) (node (lf 96718788228421268019740704) (lf 1116985074618269736) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1008927827197329564) (lf 860288693293219852) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16846315739) (lf 9002677715489687502856) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 882782497342357516) (lf 4630683653)) (node (lf 127555698237576) (lf 1135009371618508858) (lf 108863999754296) (lf 127555698237576)) (node (lf 51132727140427) (lf 8043744286519220420662) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577781959) (lf 882810541734133802) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171595) (lf 3408193) (lf 129752305074196) (lf 1171595)) (node (lf 12416606357) (lf 1135026963804553306) (lf 8707908145663846449220) (lf 12416606357)) (node (lf 63228026200147) (lf 1117009263874179144) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194319) (lf 1098983324787834936) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416376969) (lf 3539297) (lf 801731996492890150) (lf 12416376969)) (node (lf 94905178124558541550600218) (lf 6715398561528040243240) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 9150593986731289870426) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664461525) (lf 14966997074) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 4362346525) (lf 1008895937198424092) (lf 11945787440) (lf 4362346525)) (node (lf 97926681115943860034904130) (lf 9298086847040151207976) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 12986944728738600452128) (lf 105013292859412) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 114852675792886373586534460) (lf 8117315064743311228936) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11208302727) (lf 3178773) (lf 107761535320076) (lf 11208302727)) (node (lf 15906201741) (lf 1116998271643877440) (lf 7674728343549600366652) (lf 15906201741)) (node (lf 51132458639373) (lf 8855419042361449857082) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905372803301) (lf 105015708942384) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13959807112) (lf 3457353) (lf 93461709930532) (lf 13959807112)) (node (lf 31339772796967) (lf 9297915703657241051164) (lf 8707800062571324244042) (lf 31339772796967)) (node (lf 133605092909203) (lf 1008919572671742028) (lf 133605092909203) (lf 133605092909203)) (node (lf 111225898279995991998988336) (lf 1004413780731969604) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14698111123) (lf 3441009) (lf 7231952430489609371686) (lf 14698111123)) (node (lf 68723839311901) (lf 7822239234749645635624) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555817045) (lf 74773166325768) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577781943) (lf 15839256684) (lf 16577781943) (lf 16577781943))) (node (node (lf 1368103) (lf 927833893154439208) (lf 1062952873400696880) (lf 1368103)) (node (lf 47833655336967) (lf 9298239969427482083368) (lf 47833655336967) (lf 47833655336967)) (node (lf 1892581) (lf 14966489108) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345131196) (lf 7305793433487435923464) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 90119) (lf 2023663) (lf 127552476479496) (lf 90119)) (node (lf 22542605918217) (lf 95668450951214) (lf 1044949469739221040) (lf 22542605918217)) (node (lf 44535120453641) (lf 1080959575597350958) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 115461539381284) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033271307) (lf 3424553) (lf 747678905225494548) (lf 5033271307)) (node (lf 1071961176664227982) (lf 116559171977292) (lf 134153036005436) (lf 1071961176664227982)) (node (lf 8781650092566125297806) (lf 8855392024062220468288) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943819) (lf 860288695843356722) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 3342673) (lf 909834881834975268) (lf 1220629)) (node (lf 66524279136297) (lf 9150449837458353291292) (lf 127558113624156) (lf 66524279136297)) (node (lf 134705007206611) (lf 8855392031758801862734) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846332147) (lf 13288333382) (lf 16846332147) (lf 16846332147))) (node (node (lf 121508719730843) (lf 3416479) (lf 8117477210822571278374) (lf 121508719730843)) (node (lf 1581247) (lf 8043645199630836695080) (lf 1581247) (lf 1581247)) (node (lf 105181121531399715726983244) (lf 1044909887320743944) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1153058410315284664) (lf 8117197971152999383048) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1335443) (lf 17249050873) (lf 747674506507878412) (lf 1335443)) (node (lf 57727649128457) (lf 954870335600754742) (lf 108863597101106) (lf 57727649128457)) (node (lf 99739700883462732043010058) (lf 7822284278442500816950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047274535) (lf 1004406082137194534) (lf 7047274535) (lf 7047274535))) (node (node (lf 1207006483456303114) (lf 3408183) (lf 8707754996888236507156) (lf 1207006483456303114)) (node (lf 11289920815357227327522) (lf 963883583041880142) (lf 114362363281476) (lf 11289920815357227327522)) (node (lf 12396716465226540220488) (lf 131948912148552) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16175177957) (lf 882810542673657912) (lf 16175177957) (lf 16175177957))) (node (node (lf 5838659603) (lf 3490139) (lf 1062963868517138468) (lf 5838659603)) (node (lf 1515689) (lf 7896134290838605381660) (lf 1515689) (lf 1515689)) (node (lf 12618104422856248573974) (lf 9298167936022699835476) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13724936103172250566740) (lf 1062960575552520266) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 778263) (lf 783715955829489692) (lf 7231952432688632627242) (lf 778263)) (node (lf 140750441922744) (lf 963862685006004264) (lf 140750441922744) (lf 140750441922744)) (node (lf 1135030266232471708) (lf 909832137485139980) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16846119099) (lf 882780298319003656) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 990868890009862156) (lf 13221568645)) (node (lf 10994736874783047434250) (lf 105564055633984) (lf 8707773031077955321912) (lf 10994736874783047434250)) (node (lf 59928551710789) (lf 864793387868880954) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908841) (lf 909832139498405930) (lf 1908841) (lf 1908841))) (node (node (lf 11745222795) (lf 3522881) (lf 9003056024455457079316) (lf 11745222795)) (node (lf 16443138197) (lf 1117024659922944112) (lf 8707773038774536716358) (lf 16443138197)) (node (lf 102158438020456222141603906) (lf 1080981565829988424) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911055) (lf 945860937725395004) (lf 16040911055) (lf 16040911055))) (node (node (lf 12349259924) (lf 3309923) (lf 891803990382477350) (lf 12349259924)) (node (lf 138001394393243) (lf 783718699239850024) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003542139083) (lf 14965792804) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298276040563618513108) (lf 1044950569250971730) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 303139) (lf 1134996726765027356) (lf 891813885987192880) (lf 303139)) (node (lf 97926681115943859833552900) (lf 9150539916047970631720) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345474257) (lf 81370236190740) (lf 141302345474257) (lf 141302345474257)) (node (lf 139105067180221) (lf 846751500763267080) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 7674755338759085572108) (lf 11208417415)) (node (lf 15839084684) (lf 10939367496) (lf 8707746011679214305340) (lf 15839084684)) (node (lf 100344237589254090412032012) (lf 954868679756546112) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992019110461608) (lf 122608700391472) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5570207763) (lf 3244363) (lf 103358119936036) (lf 5570207763)) (node (lf 30239992635415) (lf 8264925057125391384604) (lf 129755928952906) (lf 30239992635415)) (node (lf 8929188018558074372242) (lf 981901273039798348) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107217) (lf 1004418178778546244) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8043618171440365453450) (lf 3539313) (lf 8560118003799113007142) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 9150404808059149271080) (lf 12685107357) (lf 12685107357)) (node (lf 51133398294605) (lf 860288693024784392) (lf 51133398294605) (lf 51133398294605)) (node (lf 66528440393833) (lf 16375513183) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 56628540203047) (lf 963862690173468712) (lf 13153894448) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 8855274920576303972398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876131) (lf 1062954525352886292) (lf 1876131) (lf 1876131)) (node (lf 9445872510601273245884) (lf 8117450172732132589576) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1106053) (lf 1958079) (lf 8707854069482969071624) (lf 1106053)) (node (lf 57727649128487) (lf 954858789453594670) (lf 1044950569250865200) (lf 57727649128487)) (node (lf 57729259970569) (lf 9150512897748741242926) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 778276) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3260715) (lf 936830091722620948) (lf 11476770955)) (node (lf 62126769446959) (lf 119857706909772) (lf 7453376426261984362564) (lf 62126769446959)) (node (lf 44535523156041) (lf 8265105220901695832128) (lf 44535523156041) (lf 44535523156041)) (node (lf 15772246187) (lf 1004411580500721714) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220755) (lf 3277139) (lf 1044942872669356068) (lf 1220755)) (node (lf 1405189058262908968) (lf 954848888547246108) (lf 134155988795496) (lf 1405189058262908968)) (node (lf 134704470319253) (lf 8265123242996786741326) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880243) (lf 1044943972181205062) (lf 16577880243) (lf 16577880243))) (node (node (lf 121508719730829) (lf 3359103) (lf 114360350015526) (lf 121508719730829)) (node (lf 1581121) (lf 9298023796645367906344) (lf 1581121) (lf 1581121)) (node (lf 139103053766869) (lf 1099000913752653832) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056315) (lf 6789068426640514777096) (lf 2056315) (lf 2056315)))) (node (node (node (lf 872488965) (lf 17249018097) (lf 936825693676011532) (lf 872488965)) (node (lf 128105521160359) (lf 1080963977066709046) (lf 103366441533496) (lf 128105521160359)) (node (lf 129207314800843) (lf 1008906378532159542) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986798631) (lf 12819152934) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155211) (lf 3326265) (lf 9002920916466635718676) (lf 1155211)) (node (lf 12282388627) (lf 963886881576763476) (lf 115461874925636) (lf 12282388627)) (node (lf 15101206735) (lf 981897974504865864) (lf 15101206735) (lf 15101206735)) (node (lf 1957999) (lf 1004418177973239864) (lf 1957999) (lf 1957999))) (node (node (lf 1499287) (lf 3277149) (lf 15838576676) (lf 1499287)) (node (lf 136902151184553) (lf 9298113862040845713436) (lf 136902151184553) (lf 136902151184553)) (node (lf 999917328870719638) (lf 9150566962934502342742) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664576213) (lf 13959299135) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1564827) (lf 878307490923020316) (lf 107763548586026) (lf 1564827)) (node (lf 614467) (lf 1116985074618302504) (lf 614467) (lf 614467)) (node (lf 778327) (lf 9396019212) (lf 778327) (lf 778327)) (node (lf 68727329366109) (lf 990866690986508296) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1105927) (lf 3178761) (lf 7453313345080875483148) (lf 1105927)) (node (lf 15772016811) (lf 954870336271843392) (lf 8707800052675719594040) (lf 15772016811)) (node (lf 59928551710733) (lf 1080966172667084858) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129453998121) (lf 14966669354) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892968591) (lf 3227973) (lf 846767993437601828) (lf 13892968591)) (node (lf 16443220117) (lf 6862945485923151052828) (lf 8117513257211776352326) (lf 16443220117)) (node (lf 120410953392339) (lf 1135026961187029064) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 14966816828) (lf 1974385) (lf 1974385))) (node (node (lf 3959660571) (lf 3228009) (lf 990883183661023270) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 8264925063722461151272) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 1564767) (lf 120410684874907) (lf 120410684874907)) (node (lf 7986667575) (lf 1098993770618060882) (lf 7986667575) (lf 7986667575))) (node (node (lf 1368227) (lf 837761900606865448) (lf 1044936275599491120) (lf 1368227)) (node (lf 125357547602052) (lf 9150548923247225389096) (lf 125357547602052) (lf 125357547602052)) (node (lf 140752589668560) (lf 891817739512496148) (lf 140752589668560) (lf 140752589668560)) (node (lf 141304224653533) (lf 990866690986606600) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1122313) (lf 3359007) (lf 114358605185036) (lf 1122313)) (node (lf 1433647) (lf 116561319460936) (lf 7674755365147364638780) (lf 1433647)) (node (lf 44535523139655) (lf 1116998268757803072) (lf 44535523139655) (lf 44535523139655)) (node (lf 1925227) (lf 115461539381296) (lf 1925227) (lf 1925227))) (node (node (lf 5570256915) (lf 3391821) (lf 120952453464100) (lf 5570256915)) (node (lf 93696104730988573316399126) (lf 7084369465202851627036) (lf 115462680232016) (lf 93696104730988573316399126)) (node (lf 51132995625029) (lf 981902372551442508) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419347153) (lf 990899676537126980) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 33537050976269) (lf 3342709) (lf 7453331373773036159014) (lf 33537050976269)) (node (lf 139100906021021) (lf 7600896320263237877800) (lf 139100906021021) (lf 139100906021021)) (node (lf 51133398229021) (lf 891817738707189768) (lf 51133398229021) (lf 51133398229021)) (node (lf 113643749955258445950943288) (lf 1062970471157170268) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88859811084653856798556166) (lf 1008898686447255592) (lf 1098986069003108400) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 864786791067549742) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892515) (lf 122606955348004) (lf 1892515) (lf 1892515)) (node (lf 1007711) (lf 108860778528776) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1597573) (lf 8658067553) (lf 6567707499954620760076) (lf 1597573)) (node (lf 31339370061861) (lf 1080971124630487086) (lf 15838576688) (lf 31339370061861)) (node (lf 12101532530700077006856) (lf 9150566940944269787182) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16443580645) (lf 122610311200804) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624369291) (lf 3457327) (lf 1098959680723877908) (lf 13624369291)) (node (lf 1369155862660497448) (lf 131952334995532) (lf 8117459212916736180292) (lf 1369155862660497448)) (node (lf 62127843434569) (lf 9298167925027583557696) (lf 62127843434569) (lf 62127843434569)) (node (lf 68726792478797) (lf 12819251250) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1286293) (lf 3359063) (lf 936859778536783908) (lf 1286293)) (node (lf 16711622839) (lf 1134992876326420508) (lf 16711622839) (lf 16711622839)) (node (lf 134704470204565) (lf 8855446074954330406990) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 1004417079669555274) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 990895282651873420) (lf 3506559) (lf 127554489745446) (lf 990895282651873420)) (node (lf 96716463925156082222497824) (lf 963862685005971496) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 123709890928797) (lf 122604942032908) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980599027) (lf 7748299118475156291592) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1409392645) (lf 17248952513) (lf 747674507178983436) (lf 1409392645)) (node (lf 127555698237606) (lf 107214866546746) (lf 107764488110136) (lf 127555698237606)) (node (lf 1053955576127045770) (lf 1008906378532192310) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15638257863) (lf 105014769352746) (lf 15638257863) (lf 15638257863))) (node (node (lf 1286285) (lf 3522875) (lf 9002947938064399990804) (lf 1286285)) (node (lf 16308920467) (lf 1008923977362178134) (lf 129755526299716) (lf 16308920467)) (node (lf 1728595) (lf 1135020364117164104) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 990896933730746424) (lf 7584210991) (lf 7584210991))) (node (node (lf 12282159239) (lf 3440993) (lf 765703199339659302) (lf 12282159239)) (node (lf 67624059232299) (lf 8855419025868775440412) (lf 67624059232299) (lf 67624059232299)) (node (lf 1794139) (lf 9298167937122211463254) (lf 1794139) (lf 1794139)) (node (lf 16980582645) (lf 1044949475577888848) (lf 16980582645) (lf 16980582645))) (node (node (lf 1826967) (lf 107212853313564) (lf 115460130095146) (lf 1826967)) (node (lf 1663171) (lf 8043708250025619996712) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 1044912086343999500) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419804) (lf 7231871349203642138632) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4764917767) (lf 3244301) (lf 8707691942095406694412) (lf 4764917767)) (node (lf 102816082649227) (lf 1008911880586788928) (lf 129754720993336) (lf 102816082649227)) (node (lf 59929625501773) (lf 9298113878533520130106) (lf 59929625501773) (lf 59929625501773)) (node (lf 108807456308923179341512744) (lf 1062954526829281322) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14026907785) (lf 3162439) (lf 11140382756) (lf 14026907785)) (node (lf 134152768077972) (lf 7822176177757792567324) (lf 134153707094086) (lf 134152768077972)) (node (lf 120410819158163) (lf 1117024657037197384) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129454063665) (lf 891820491177246788) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537361547) (lf 3244397) (lf 6936777503711955402790) (lf 10537361547)) (node (lf 1548349) (lf 6863008542915004121128) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 860264503768612872) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130743) (lf 14967079004) (lf 16712130743) (lf 16712130743))) (node (node (lf 1315106069458231330) (lf 92369916067880) (lf 936852081955274800) (lf 1315106069458231330)) (node (lf 47834058006599) (lf 8855446054063609479208) (lf 47834058006599) (lf 47834058006599)) (node (lf 876647) (lf 945860935041040404) (lf 876647) (lf 876647)) (node (lf 139104664527037) (lf 101164197019656) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9740205152082650513412) (lf 3195173) (lf 127552744914956) (lf 9740205152082650513412)) (node (lf 26941189316623) (lf 123156241842248) (lf 114361826410556) (lf 26941189316623)) (node (lf 131405666967755) (lf 981890277923455040) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449960491) (lf 1826864) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013707411) (lf 3457359) (lf 882806686598234148) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 7822257242551085383708) (lf 129756331606096) (lf 7010591510958326464662)) (node (lf 46734814781461) (lf 1117012562409111628) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011731837136) (lf 1062957271447494724) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 85835946946058649289785356) (lf 3424633) (lf 7674728331454972461094) (lf 85835946946058649289785356)) (node (lf 2072765) (lf 8855274917277769089064) (lf 2072765) (lf 2072765)) (node (lf 53332555767837) (lf 945830694914506760) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905775554745) (lf 1062977062656868447) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6715398561535624495238) (lf 1116985077504344104) (lf 1044943972181000240) (lf 6715398561535624495238)) (node (lf 963883583311200390) (lf 9298023799943902789678) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990851) (lf 105015306240036) (lf 1990851) (lf 1990851)) (node (lf 2105591) (lf 8560199052099731406856) (lf 2105591) (lf 2105591)))))) (node (node (node (node (node (lf 90117) (lf 2056431) (lf 8560235080896750436360) (lf 90117)) (node (lf 1384489) (lf 837765199141748782) (lf 1062960569982206000) (lf 1384489)) (node (lf 57729259987013) (lf 1008901980485648430) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 111063492804644) (lf 7315726437) (lf 7315726437))) (node (node (lf 1384585) (lf 3162407) (lf 9932406804) (lf 1384585)) (node (lf 855780147877691534) (lf 138551552344136) (lf 120958896275516) (lf 855780147877691534)) (node (lf 113813078204559) (lf 8265069192104676802624) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846266603) (lf 129749620613168) (lf 16846266603) (lf 16846266603))) (node (node (lf 14161240211) (lf 3244369) (lf 936852081955274788) (lf 14161240211)) (node (lf 1515577) (lf 7822284264148849655836) (lf 129756465823826) (lf 1515577)) (node (lf 64327135043605) (lf 7896161339924160348238) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 945864786217418822) (lf 7852679219) (lf 7852679219))) (node (node (lf 85837127663781805736230924) (lf 3219847) (lf 108862791794726) (lf 85837127663781805736230924)) (node (lf 516155) (lf 7600923341861002149928) (lf 516155) (lf 516155)) (node (lf 51132995575837) (lf 990896930509520904) (lf 51132995575837) (lf 51132995575837)) (node (lf 141303956185273) (lf 7305541231908302716936) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1204363) (lf 8657969249) (lf 81373255860236) (lf 1204363)) (node (lf 57727112224777) (lf 100066497462326) (lf 103366038880306) (lf 57727112224777)) (node (lf 58829979623499) (lf 837769591349788726) (lf 58829979623499) (lf 58829979623499)) (node (lf 1099008067021611204) (lf 129757338239012) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 42333143932933) (lf 3277107) (lf 8560172037099036901396) (lf 42333143932933)) (node (lf 63225610002451) (lf 138546787221571) (lf 111063828348996) (lf 63225610002451)) (node (lf 62128917192777) (lf 117653516157000) (lf 62128917192777) (lf 62128917192777)) (node (lf 13429788191944845590604) (lf 1044940128856637490) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10537312389) (lf 3391835) (lf 13959299108) (lf 10537312389)) (node (lf 12953526441) (lf 1008892084881031196) (lf 12953526441) (lf 12953526441)) (node (lf 1098999269653250196) (lf 9150566961834990714964) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13724936103172250681444) (lf 1004423676739420234) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 221199) (lf 131954482479139) (lf 990885382684278826) (lf 221199)) (node (lf 106115624304824) (lf 1134999473396187176) (lf 106115624304824) (lf 106115624304824)) (node (lf 9298167940976811344028) (lf 882810539720867852) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16846315707) (lf 747672307484622856) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 909804095509233676) (lf 4630814725)) (node (lf 1400875) (lf 1135009369000796218) (lf 8560181064089500958776) (lf 1400875)) (node (lf 59928820162635) (lf 8265105215404137693238) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577781927) (lf 882798991828877354) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171591) (lf 3440961) (lf 134150351650836) (lf 1171591)) (node (lf 16443187379) (lf 1080987066810892384) (lf 9003056050843736145988) (lf 16443187379)) (node (lf 50033483997203) (lf 1135023662652096584) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175194287) (lf 1099000916973879352) (lf 16175194287) (lf 16175194287))) (node (node (lf 12416360585) (lf 3162467) (lf 828753594659766310) (lf 12416360585)) (node (lf 103916399648939) (lf 6862972514117985091624) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733439179) (lf 9298167939321234718810) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980549861) (lf 990907379560972370) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509830173) (lf 1008913529384468508) (lf 1044932977064558640) (lf 6509830173)) (node (lf 97926090784102505085681668) (lf 7896161319033439420456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12987084341976450695200) (lf 81370236092436) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245805) (lf 8560036922513145774088) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13355786375) (lf 3277077) (lf 8117450174931155845132) (lf 13355786375)) (node (lf 15906349197) (lf 1116999922857476160) (lf 107764756545596) (lf 15906349197)) (node (lf 59928551661581) (lf 9298167921729048674362) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803241) (lf 122607894986800) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13959790728) (lf 3490121) (lf 846770192460890148) (lf 13959790728)) (node (lf 31339772796951) (lf 6862972507520915324956) (lf 115462277578826) (lf 31339772796951)) (node (lf 133605361344659) (lf 1080977167783411788) (lf 133605361344659) (lf 133605361344659)) (node (lf 111225898279995991730552880) (lf 936856487451033668) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12550627467) (lf 3457393) (lf 7305739406784581795878) (lf 12550627467)) (node (lf 1423205656265465914) (lf 7896026211044618059816) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 53332555817037) (lf 860280996443275272) (lf 53332555817037) (lf 53332555817037)) (node (lf 16577650871) (lf 15838576735) (lf 16577650871) (lf 16577650871))) (node (node (lf 30239724216359) (lf 927848736896958504) (lf 891820483057057840) (lf 30239724216359)) (node (lf 56629748359175) (lf 9298275998224501112872) (lf 56629748359175) (lf 56629748359175)) (node (lf 1925349) (lf 990896931314827284) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345000124) (lf 7674728314962298044424) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 155655) (lf 2023647) (lf 129751499767816) (lf 155655)) (node (lf 57727112241189) (lf 107214061240366) (lf 1062963868517138480) (lf 57727112241189)) (node (lf 57729259986953) (lf 1116988373153185838) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 115455096930340) (lf 7852630117) (lf 7852630117))) (node (node (lf 5033517067) (lf 3162411) (lf 8707610881700160389140) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 116561319460940) (lf 8560280145480326545468) (lf 8781505959233624260750)) (node (lf 8781650092566125265038) (lf 9150539929242110165056) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943787) (lf 1004406082942500914) (lf 16040943787) (lf 16040943787))) (node (node (lf 1243039678052057092) (lf 3162451) (lf 936856480001851428) (lf 1243039678052057092)) (node (lf 66524816023593) (lf 9298023790048298139676) (lf 129757136912476) (lf 66524816023593)) (node (lf 121510330785941) (lf 8265105228598277226574) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443662547) (lf 14966898758) (lf 16443662547) (lf 16443662547))) (node (node (lf 103914386137229) (lf 3473789) (lf 8560199068592405823526) (lf 103914386137229)) (node (lf 1564859) (lf 8265006128515753967656) (lf 1564859) (lf 1564859)) (node (lf 123709890978005) (lf 1062954524547579912) (lf 123709890978005) (lf 123709890978005)) (node (lf 1121531563521933496) (lf 8707493781512778776584) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1597587) (lf 17249050865) (lf 76969035464716) (lf 1597587)) (node (lf 57728185999369) (lf 963877534855512118) (lf 9002920932959310135346) (lf 57728185999369)) (node (lf 99740291179273090748661770) (lf 8265006136212335362102) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927751) (lf 882796792805621798) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887797112474035109892) (lf 3424567) (lf 9002902902068126203924) (lf 9887797112474035109892)) (node (lf 11289920813158002606098) (lf 981897981551394894) (lf 8117504248913009967172) (lf 11289920813158002606098)) (node (lf 12396716473473078771788) (lf 136347495530568) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16980517101) (lf 891817741928415288) (lf 16980517101) (lf 16980517101))) (node (node (lf 5838921751) (lf 3539291) (lf 14093533220) (lf 5838921751)) (node (lf 16711622825) (lf 8855364982673246896156) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 9150666041026793046100) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028083) (lf 1062960569982378058) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86441664369572614215221262) (lf 819744752848519196) (lf 7453313361573549899818) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 981877083783921704) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 1004413776973873164) (lf 1826911) (lf 1826911)) (node (lf 9298289549712696230074) (lf 909801896485879816) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 1044912086343614476) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 107215269232704) (lf 114361557975096) (lf 10994736881380117200906)) (node (lf 42336231399437) (lf 7822284280641524072506) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243913) (lf 1004418177033715754) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13892706443) (lf 3547567) (lf 9003074038853966594068) (lf 13892706443)) (node (lf 12685090965) (lf 1135039058432458864) (lf 114362497499206) (lf 12685090965)) (node (lf 102158438002440724053245970) (lf 1008926169741606984) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911023) (lf 1004418178241675324) (lf 16040911023) (lf 16040911023))) (node (node (lf 12349259912) (lf 3342691) (lf 909818389160394790) (lf 12349259912)) (node (lf 102816351084699) (lf 7600842277067709333544) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 105015977697340) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023543) (lf 1062964973599031378) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 783718705078321192) (lf 936849882931986480) (lf 319523)) (node (lf 125908377182341) (lf 9298113868637915480104) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709958095056) (lf 860285395295158292) (lf 123709958095056) (lf 123709958095056)) (node (lf 139105067049149) (lf 882780298319101960) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13355901063) (lf 3391773) (lf 111060070252556) (lf 13355901063)) (node (lf 129754989936780) (lf 13086851144) (lf 7674737350748855124028) (lf 129754989936780)) (node (lf 100344827939109294114947084) (lf 981890277923422272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020816129425576) (lf 108864469516336) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3422740499) (lf 3260747) (lf 107756703318052) (lf 3422740499)) (node (lf 65424633258023) (lf 8855220867485170778140) (lf 134153975529546) (lf 65424633258023)) (node (lf 8929206032956583854226) (lf 1008922871206674508) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507192074449) (lf 13154902084) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1286173) (lf 3178869) (lf 8707691956389057855526) (lf 1286173)) (node (lf 16980091067) (lf 9297978760649094119464) (lf 16980091067) (lf 16980091067)) (node (lf 68725718605909) (lf 882810539452432392) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926621122665) (lf 16376389748) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 56628540137479) (lf 963877533915988008) (lf 990899676335603760) (lf 56628540137479)) (node (lf 98531217785703672605851654) (lf 9150422825756193669166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 1062930883168428052) (lf 1925351) (lf 1925351)) (node (lf 1056891) (lf 8560172030501967134728) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1138821) (lf 9445859000902036996286) (lf 666609713080860684) (lf 1138821)) (node (lf 31338833174537) (lf 981880387217866798) (lf 1098993765584617520) (lf 31338833174537)) (node (lf 57729796874249) (lf 8265096203806836424750) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 1826852) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3309867) (lf 9932505108) (lf 13624254603)) (node (lf 62126769446953) (lf 119859854393420) (lf 7674737355146901635140) (lf 62126769446953)) (node (lf 53331750412365) (lf 8265123235300205346880) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941613) (lf 909832140035276850) (lf 1941613) (lf 1941613))) (node (node (lf 14295408787) (lf 3293523) (lf 1062957271447273508) (lf 14295408787)) (node (lf 1405189058732695592) (lf 981870486714122268) (lf 134156257230956) (lf 1405189058732695592)) (node (lf 134705007206597) (lf 8855419053356566134862) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846315731) (lf 1062958376529264710) (lf 16846315731) (lf 16846315731))) (node (node (lf 846763051944411276) (lf 3383707) (lf 8117504232420335550502) (lf 846763051944411276)) (node (lf 35738222010417) (lf 92364077596712) (lf 35738222010417) (lf 35738222010417)) (node (lf 121510733455517) (lf 860268902083624972) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615707) (lf 6936642379230459625480) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1409359877) (lf 17249018081) (lf 9395535884) (lf 1409359877)) (node (lf 128104447402121) (lf 1135007172595253302) (lf 7305793459875714990136) (lf 128104447402121)) (node (lf 120410416439435) (lf 1080963973643829302) (lf 120410416439435) (lf 120410416439435)) (node (lf 6912794663) (lf 14966636582) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537246859) (lf 3359035) (lf 114359142055956) (lf 10537246859)) (node (lf 16308953267) (lf 1008922875703066708) (lf 8117513256112264724548) (lf 16308953267)) (node (lf 16174948559) (lf 1008919572671742024) (lf 16174948559) (lf 16174948559)) (node (lf 7584211051) (lf 12819300408) (lf 7584211051) (lf 7584211051))) (node (node (lf 1761431) (lf 3318163) (lf 16375513124) (lf 1761431)) (node (lf 16711688377) (lf 8043744272225569259548) (lf 16711688377) (lf 16711688377)) (node (lf 1108007568553951382) (lf 9298140915524447191126) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549875) (lf 13960208464) (lf 16980549875) (lf 16980549875))) (node (node (lf 1826971) (lf 89620667236380) (lf 114360618450986) (lf 1826971)) (node (lf 680003) (lf 1134999473396219944) (lf 680003) (lf 680003)) (node (lf 778319) (lf 14966423564) (lf 778319) (lf 778319)) (node (lf 68727329366077) (lf 1044909887320260616) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617319431) (lf 3211529) (lf 7674674273965792755724) (lf 2617319431)) (node (lf 12550758539) (lf 963877535526600768) (lf 115461069619256) (lf 12550758539)) (node (lf 51132727140421) (lf 1135009369000837178) (lf 51132727140421) (lf 51132727140421)) (node (lf 66527500509225) (lf 990896932791222314) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9597722761) (lf 3260741) (lf 882796790993436708) (lf 9597722761)) (node (lf 103366442500244) (lf 7084306414808068325404) (lf 120959567364166) (lf 103366442500244)) (node (lf 133605092925651) (lf 1080987063388209224) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129722695761) (lf 990895278490615868) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6107144219) (lf 3309929) (lf 1044926379994775590) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 8855220874082240544808) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855771) (lf 120959097626716) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712130803) (lf 1099000918718709842) (lf 16712130803) (lf 16712130803))) (node (node (lf 1400995) (lf 878304193193394216) (lf 882808885621522480) (lf 1400995)) (node (lf 1026937276495052932) (lf 9298122875837170237480) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 843877) (lf 909832138022010900) (lf 843877) (lf 843877)) (node (lf 141304224653501) (lf 1044909887320358920) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1188972292462395396) (lf 3490079) (lf 8707800028486463782924) (lf 1188972292462395396)) (node (lf 26941189349415) (lf 117660831105096) (lf 111063291478076) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 1135012667535720512) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742795) (lf 115455096930352) (lf 7315742795) (lf 7315742795))) (node (node (lf 5570453523) (lf 3359055) (lf 127550328537124) (lf 5570453523)) (node (lf 101717107957927) (lf 9150404801462079504412) (lf 8560235120479169036368) (lf 101717107957927)) (node (lf 64327672045651) (lf 1008923970718318668) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445818464107210014928) (lf 1044942878508122180) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 51129237020685) (lf 3252619) (lf 7674692302657953431590) (lf 51129237020685)) (node (lf 1581245) (lf 7822257249148155150376) (lf 1581245) (lf 1581245)) (node (lf 68725718605853) (lf 909832137216704520) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710259515448) (lf 1062970465587028060) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88859811120682653817520134) (lf 1008913530189774888) (lf 936857579513495600) (lf 88859811120682653817520134)) (node (lf 118211393151111) (lf 7822284274044454305838) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990891) (lf 12818186276) (lf 1990891) (lf 1990891)) (node (lf 974943) (lf 8560181037701221892104) (lf 974943) (lf 974943))))) (node (node (node (node (lf 1138823) (lf 8658067521) (lf 6936642381429482881036) (lf 1138823)) (node (lf 26940786647049) (lf 1116988376039227438) (lf 16375513136) (lf 26940786647049)) (node (lf 1663051) (lf 8855446057362144362542) (lf 1663051) (lf 1663051)) (node (lf 15638241477) (lf 127556167467044) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3244337) (lf 101165002326036) (lf 13624500363)) (node (lf 1369155863667154984) (lf 131948912148547) (lf 8560181070686570725444) (lf 1369155863667154984)) (node (lf 62128917192783) (lf 9150666030031676768320) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722662989) (lf 11946156082) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 14295474325) (lf 3424599) (lf 13556596772) (lf 14295474325)) (node (lf 12953526455) (lf 927827290380402716) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269653364932) (lf 8265105231896812109908) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007157) (lf 1004418179181199434) (lf 2007157) (lf 2007157))) (node (node (lf 990895282651824268) (lf 3539327) (lf 8707854085975643488294) (lf 990895282651824268)) (node (lf 96718788228421268288241712) (lf 981877083783888936) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139103322218653) (lf 860280996711710732) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599019) (lf 81372987424776) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483134469) (lf 17248821441) (lf 7674593209172499939340) (lf 2483134469)) (node (lf 127554691580040) (lf 102265520750650) (lf 8560172056890246201400) (lf 127554691580040)) (node (lf 1053962173196812426) (lf 1116992771199696950) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15638257831) (lf 93464864096298) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246853) (lf 3277117) (lf 115458653700116) (lf 10537246853)) (node (lf 133602945163411) (lf 1117010368419266646) (lf 134153572876356) (lf 133602945163411)) (node (lf 50033618231379) (lf 981901273039798344) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449731119) (lf 990893079467360312) (lf 7449731119) (lf 7449731119))) (node (node (lf 14429642887) (lf 3473761) (lf 6936741474914936373286) (lf 14429642887)) (node (lf 32439015923739) (lf 9298140883638609985564) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278219) (lf 9150666042126304673878) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641205973) (lf 1062972121565462608) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1564815) (lf 954852741669879836) (lf 120957688315946) (lf 1564815)) (node (lf 1728707) (lf 8265069178910537269288) (lf 1728707) (lf 1728707)) (node (lf 1827023) (lf 1062926485121916940) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419772) (lf 7453232278088559411208) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4765048839) (lf 3260685) (lf 103363488743436) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 1008913531800387648) (lf 134152767569976) (lf 8633913991695749628042)) (node (lf 51132727140365) (lf 8043744288718243676218) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807751456828358694338600) (lf 1098983323848310826) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9530605704) (lf 3211591) (lf 990883183660941348) (lf 9530605704)) (node (lf 134153036513428) (lf 8264898035527627112476) (lf 8707854103567829532742) (lf 134153036513428)) (node (lf 133604958691475) (lf 1135043453861691464) (lf 133604958691475) (lf 133604958691475)) (node (lf 111225898279995991999184976) (lf 891820484734795844) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12550643867) (lf 3342701) (lf 7453286337776762372134) (lf 12550643867)) (node (lf 35738222026781) (lf 7084369471799921393704) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029609626) (lf 860268901815189512) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577880279) (lf 15570821224) (lf 16577880279) (lf 16577880279))) (node (node (lf 10773348921001831055364) (lf 107213658587176) (lf 12616958000) (lf 10773348921001831055364)) (node (lf 56630151028807) (lf 9150593959243499175976) (lf 56630151028807) (lf 56630151028807)) (node (lf 942183) (lf 945837291984273428) (lf 942183) (lf 942183)) (node (lf 139104664395965) (lf 8560117987306438590472) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1122439) (lf 3227941) (lf 129751768203276) (lf 1122439)) (node (lf 25841409253391) (lf 123158389325896) (lf 8117504244514963456060) (lf 25841409253391)) (node (lf 114912858300559) (lf 1008911876090331200) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255266891) (lf 120959097602096) (lf 8255266891) (lf 8255266891))) (node (node (lf 14161191059) (lf 3490127) (lf 891813885987192868) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 8264979100320919928860) (lf 134154378182736) (lf 9076653869361651925158)) (node (lf 64327135158293) (lf 1135026961187029068) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011731804368) (lf 1062972120760156228) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 85837127537679366701088780) (lf 3449251) (lf 107763280150566) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 9150422822457658785832) (lf 16980091037) (lf 16980091037)) (node (lf 68725987057741) (lf 1004418174752014344) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905775456441) (lf 1099005865245966440) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8486322024707362447522) (lf 1116999921246863400) (lf 936859778536783920) (lf 8486322024707362447522)) (node (lf 1035941177349128326) (lf 95662612480046) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990819) (lf 122607492284452) (lf 1990819) (lf 1990819)) (node (lf 2105583) (lf 114358336749576) (lf 2105583) (lf 2105583)))))) (node (node (node (node (node (lf 155653) (lf 2056415) (lf 9002956938666584981512) (lf 155653)) (node (lf 26940786663461) (lf 864786796906020910) (lf 13959299120) (lf 26940786663461)) (node (lf 40136939708425) (lf 1080959575597318190) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 111057050353700) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3211559) (lf 1062930883167944724) (lf 1138699)) (node (lf 1071961176664260774) (lf 113260637044812) (lf 127555966140476) (lf 1071961176664260774)) (node (lf 8781650092566125297862) (lf 8855365002464456196160) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726091) (lf 129757338239024) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161436819) (lf 3260753) (lf 12616957988) (lf 14161436819)) (node (lf 35737953558569) (lf 8265006121918684200988) (lf 134154512400466) (lf 35737953558569)) (node (lf 12544308438262509764628) (lf 8043735292514105196622) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7718199347) (lf 1004418178912763974) (lf 7718199347) (lf 7718199347))) (node (node (lf 121506572230805) (lf 3375485) (lf 7674755353052736733222) (lf 121506572230805)) (node (lf 516151) (lf 7822284270745919422504) (lf 516151) (lf 516151)) (node (lf 68725718556701) (lf 990866691188293640) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315284712) (lf 7453115184498247565320) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1335435) (lf 8657969217) (lf 8707529812508821061644) (lf 1335435)) (node (lf 31339370061833) (lf 107214598111286) (lf 7674728338052042227762) (lf 31339370061833)) (node (lf 58829979607051) (lf 864791188845625398) (lf 58829979607051) (lf 58829979607051)) (node (lf 1892455) (lf 134153237332004) (lf 1892455) (lf 1892455))) (node (node (lf 1206980094170578948) (lf 3326259) (lf 7748524305053594992660) (lf 1206980094170578948)) (node (lf 63225878437907) (lf 954876381639639118) (lf 8117477227315245695044) (lf 63225878437907)) (node (lf 101553901350691461298487368) (lf 119852807848008) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16175177963) (lf 1062954527366152242) (lf 16175177963) (lf 16175177963))) (node (node (lf 14295474325) (lf 3440987) (lf 990906273405468708) (lf 14295474325)) (node (lf 1581241) (lf 1116978477548535836) (lf 1581241) (lf 1581241)) (node (lf 1761367) (lf 9298140914424935563348) (lf 1761367) (lf 1761367)) (node (lf 13724918087124272316500) (lf 1044946177043005514) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 778267) (lf 756694358065217564) (lf 6936777505910978658346) (lf 778267)) (node (lf 1153027620231151800) (lf 927833887450169384) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1135030266232520860) (lf 1004410478438940684) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846250203) (lf 74770012209160) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 936825693676109836) (lf 9463472261)) (node (lf 10994520702000933650442) (lf 105564055601216) (lf 7674755362948341383224) (lf 10994520702000933650442)) (node (lf 44535388921869) (lf 8265123229802647207990) (lf 44535388921869) (lf 44535388921869)) (node (lf 15503777959) (lf 1004410480452206634) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433743) (lf 3473729) (lf 8560280123490093989908) (lf 1433743)) (node (lf 12685041813) (lf 1117015863829921888) (lf 111063962566726) (lf 12685041813)) (node (lf 63227623530515) (lf 981902372551442504) (lf 63227623530515) (lf 63227623530515)) (node (lf 16040943823) (lf 882810542942093372) (lf 16040943823) (lf 16040943823))) (node (node (lf 101165137297544) (lf 3195235) (lf 846767993437683750) (lf 101165137297544)) (node (lf 103916399648923) (lf 7084333443002902364200) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139091) (lf 9150666044325327929434) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980549845) (lf 1004423677276291154) (lf 16980549845) (lf 16980549845))) (node (node (lf 6510092321) (lf 1080953531236483100) (lf 846777889042399280) (lf 6510092321)) (node (lf 97926681079912863791333380) (lf 8265096200508301541416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106390194929471084095471648) (lf 860280997248581652) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139105067245789) (lf 93467615510536) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11208351879) (lf 3293461) (lf 8707745985290935238668) (lf 11208351879)) (node (lf 12617859212) (lf 1135012670153392192) (lf 8117450201319434911804) (lf 12617859212)) (node (lf 59929625468941) (lf 105558217130048) (lf 59929625468941) (lf 59929625468941)) (node (lf 1117024664621465828) (lf 107764957872176) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1204243) (lf 3162443) (lf 11408850980) (lf 1204243)) (node (lf 65424767508531) (lf 7084333436405832597532) (lf 120959835799626) (lf 65424767508531)) (node (lf 8929206034056162730178) (lf 1135020364117164108) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279994892218925104) (lf 1004417079266902084) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14698111115) (lf 3482023) (lf 7674674288259443916838) (lf 14698111115)) (node (lf 1423205656064114716) (lf 8264961092519480180776) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 68725987057755) (lf 105012487651336) (lf 68725987057755) (lf 68725987057755)) (node (lf 9150697582724241866934) (lf 15839518828) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 56628540153895) (lf 954855490918711336) (lf 909834881834975280) (lf 56628540153895)) (node (lf 47834057990151) (lf 7822239238048180518958) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990885) (lf 990873288258060308) (lf 1990885) (lf 1990885)) (node (lf 9445872513899808129212) (lf 7748515291257270468616) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 155659) (lf 2023615) (lf 134149546344456) (lf 155659)) (node (lf 31339370061863) (lf 95668450983982) (lf 1098992666072973360) (lf 31339370061863)) (node (lf 57729796874309) (lf 8265069182209072152622) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 122609640030244) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3195179) (lf 846758097833033748) (lf 9597722763)) (node (lf 35737416622121) (lf 117658683621452) (lf 8707854098070271393852) (lf 35737416622121)) (node (lf 8781650092016033906830) (lf 9298113881832055013440) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250187) (lf 882810542271004722) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182981046450943836164) (lf 3195219) (lf 13153894436) (lf 10182981046450943836164)) (node (lf 1405158271937331240) (lf 85767007830044) (lf 134155183489116) (lf 1405158271937331240)) (node (lf 134704470319301) (lf 9150548944137946316878) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662515) (lf 990900782491205702) (lf 16443662515) (lf 16443662515))) (node (node (lf 121506572181645) (lf 3506557) (lf 8707773021182350671910) (lf 121506572181645)) (node (lf 1564855) (lf 8855301938875533361192) (lf 1564855) (lf 1564855)) (node (lf 139103322218715) (lf 1062924286098661384) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410315186360) (lf 666607514057605128) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 7158066364012550996100) (lf 17249050849) (lf 882782497342259212) (lf 7158066364012550996100)) (node (lf 89464347826477860678582280) (lf 981884785264377910) (lf 120958225186866) (lf 89464347826477860678582280)) (node (lf 99740291233316286277107722) (lf 100060658991158) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449927719) (lf 1004410480183771174) (lf 7449927719) (lf 7449927719))) (node (node (lf 1207006483456303108) (lf 3522871) (lf 111060607123476) (lf 1207006483456303108)) (node (lf 11289920815357025861650) (lf 1008919579315667022) (lf 8560226106682844512324) (lf 11289920815357025861650)) (node (lf 12396716473473078771784) (lf 138546787221576) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16980484325) (lf 909832140437930040) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237139) (lf 3195229) (lf 14764703780) (lf 1237139)) (node (lf 2039993) (lf 8043735265026314502172) (lf 2039993) (lf 2039993)) (node (lf 118211661586583) (lf 8265123247394833252438) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641320661) (lf 1062972121162809418) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269911) (lf 837759151358033948) (lf 7674674290458467172394) (lf 1269911)) (node (lf 565315) (lf 1008898681950797864) (lf 565315) (lf 565315)) (node (lf 794719) (lf 945860934504169484) (lf 794719) (lf 794719)) (node (lf 2072701) (lf 936823494652755976) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221601413) (lf 3326211) (lf 1062926485121531916) (lf 13221601413)) (node (lf 12550791339) (lf 927847087293972544) (lf 8117504242315940200504) (lf 12550791339)) (node (lf 59929625469003) (lf 8265006138411358617658) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528037642313) (lf 12819185706) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11745222791) (lf 3178821) (lf 91262686642212) (lf 11745222791)) (node (lf 16443220153) (lf 6420223628153316507676) (lf 8560226107782356140102) (lf 16443220153)) (node (lf 102158438020455122562727954) (lf 1080983764853276744) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040714415) (lf 12819333180) (lf 16040714415) (lf 16040714415))) (node (node (lf 12349243528) (lf 3178857) (lf 936839987327270950) (lf 12349243528)) (node (lf 138001260044443) (lf 7822203205952626606120) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139035) (lf 107764958093380) (lf 138003542139035) (lf 138003542139035)) (node (lf 8121147479) (lf 1062964968028889170) (lf 8121147479) (lf 8121147479))) (node (node (lf 352291) (lf 878297596123529256) (lf 12348489776) (lf 352291)) (node (lf 125358554259650) (lf 8265105207707556298792) (lf 125358554259650) (lf 125358554259650)) (node (lf 140752589668572) (lf 860288693830090772) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224719085) (lf 936823494652854280) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13356032135) (lf 3490077) (lf 8117477196528920117260) (lf 13356032135)) (node (lf 129754989936780) (lf 113262784528456) (lf 108864268189756) (lf 129754989936780)) (node (lf 100344827939109294114897932) (lf 1008911876090298432) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117024664621465768) (lf 111063492804656) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5570224147) (lf 3293515) (lf 114354578391076) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 9297942725255005323292) (lf 8560280153176907939914) (lf 93696104730989123407855638)) (node (lf 8929206034056095482002) (lf 1117009263874179148) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303419347177) (lf 13154115652) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 33537319477261) (lf 3277173) (lf 7231970444888118886438) (lf 33537319477261)) (node (lf 12685107357) (lf 7084387486198430908456) (lf 12685107357) (lf 12685107357)) (node (lf 51133398294557) (lf 882780300131205128) (lf 51133398294557) (lf 51133398294557)) (node (lf 66528306077753) (lf 1044956072647655516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88858040197222780681601030) (lf 981877088682983464) (lf 1044942872669356080) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 9297996778346138517550) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 1098983322371915796) (lf 1990887) (lf 1990887)) (node (lf 1056879) (lf 9002893888271801679880) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1204357) (lf 2105473) (lf 6272559594774731063308) (lf 1204357)) (node (lf 57728185999399) (lf 1008901984982138926) (lf 14764703792) (lf 57728185999399)) (node (lf 12101424440460528091144) (lf 8855392014166615818286) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 6778560549) (lf 120959097602084) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3326251) (lf 990873288056373268) (lf 13624270987)) (node (lf 1369129474381430824) (lf 123156241842252) (lf 7748524331441874059332) (lf 1369129474381430824)) (node (lf 62127843434573) (lf 8855446067257749012544) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930667) (lf 1004413779524010034) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14295408787) (lf 3342675) (lf 1098986069003108388) (lf 14295408787)) (node (lf 12416639145) (lf 1008892084880998428) (lf 9003056064037875679324) (lf 12416639145)) (node (lf 121510330671253) (lf 9150566958536455831630) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315699) (lf 1062958370959122502) (lf 16846315699) (lf 16846315699))) (node (node (lf 990878240020267148) (lf 3408255) (lf 8560226090190170095654) (lf 990878240020267148)) (node (lf 35737953509409) (lf 927833887450136616) (lf 35737953509409) (lf 35737953509409)) (node (lf 139103053766813) (lf 105012755988492) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615675) (lf 7231790284410349322248) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483101701) (lf 17249018049) (lf 1044912086343516172) (lf 2483101701)) (node (lf 128105521160329) (lf 864793393975787578) (lf 7453367412465659838520) (lf 128105521160329)) (node (lf 1053962173398212802) (lf 1116992771199664182) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040927463) (lf 990883183862710310) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537246853) (lf 3440955) (lf 8560226080294565445652) (lf 10537246853)) (node (lf 12550824083) (lf 981902379597906006) (lf 120959433146436) (lf 12550824083)) (node (lf 16175079633) (lf 1080977167783411784) (lf 16175079633) (lf 16175079633)) (node (lf 7584211047) (lf 12348809272) (lf 7584211047) (lf 7584211047))) (node (node (lf 12282159251) (lf 3375457) (lf 1062970465587003428) (lf 12282159251)) (node (lf 1531963) (lf 8265105201110486532124) (lf 1531963) (lf 1531963)) (node (lf 1108007568553853078) (lf 8855446079352376918102) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443662549) (lf 14966980688) (lf 16443662549) (lf 16443662549))) (node (node (lf 1237135) (lf 107212853280796) (lf 8117504234619358806058) (lf 1237135)) (node (lf 1614019) (lf 7822347321140702724136) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 990868890211549196) (lf 1843423) (lf 1843423)) (node (lf 68727329235005) (lf 6789149491433807593480) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4764803079) (lf 3293449) (lf 101164465455116) (lf 4764803079)) (node (lf 15772115115) (lf 981890282822516800) (lf 120958627840056) (lf 15772115115)) (node (lf 59928820162629) (lf 1008908577555447866) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205487820872) (lf 990885382885965866) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 14026924173) (lf 3293509) (lf 909818389160312868) (lf 14026924173)) (node (lf 134153036562610) (lf 756690504137375772) (lf 127556637229126) (lf 134153036562610)) (node (lf 118211795902611) (lf 1117015860944044104) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129722695729) (lf 1044940129527726140) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6107389979) (lf 3342697) (lf 1062940778772693030) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 9150368779262130241576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675210) (lf 127556167467103) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130791) (lf 14765514844) (lf 16712130791) (lf 16712130791))) (node (node (lf 1466531) (lf 864783498371137576) (lf 891816085010481200) (lf 1466531)) (node (lf 1026937276495052932) (lf 8265123222106065813544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 876645) (lf 909808494965243924) (lf 876645) (lf 876645)) (node (lf 141304224522429) (lf 97865662087176) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1188989884648439812) (lf 3522847) (lf 115458116829196) (lf 1188989884648439812)) (node (lf 26941189349391) (lf 119857706909768) (lf 8117477222917199183932) (lf 26941189349391)) (node (lf 100949364644900102929432590) (lf 927847081589702720) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742763) (lf 1564720) (lf 7315742763) (lf 7315742763))) (node (node (lf 10134659219) (lf 3408207) (lf 129749620228132) (lf 10134659219)) (node (lf 101717107859607) (lf 7084387479601361141788) (lf 120960238452816) (lf 101717107859607)) (node (lf 51132995624981) (lf 1117010363385823308) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011731837160) (lf 1044942872669577284) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 51131384569877) (lf 3375481) (lf 8117414160427787976742) (lf 51131384569877)) (node (lf 16980123837) (lf 7896044225443127574568) (lf 16980123837) (lf 16980123837)) (node (lf 53332555767885) (lf 909801897895477256) (lf 53332555767885) (lf 53332555767885)) (node (lf 13872528070710259417144) (lf 1099000919389798492) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 100617059377319) (lf 1080956280485314600) (lf 13288128560) (lf 100617059377319)) (node (lf 127008023044231) (lf 8265006131814288850990) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925315) (lf 6375735332) (lf 1925315) (lf 1925315)) (node (lf 115457138689183988937637950) (lf 111059801817096) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1204359) (lf 8658034801) (lf 7231790286609372577804) (lf 1204359)) (node (lf 57727649128485) (lf 1135002774548742190) (lf 1044956066809086000) (lf 57727649128485)) (node (lf 50033081294923) (lf 9150593962542034059310) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443613413) (lf 127550328922148) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 3162419) (lf 103364025614356) (lf 7453250302387237781643)) (node (lf 1466419) (lf 136350381572172) (lf 8707755023276515573828) (lf 1466419)) (node (lf 53331750395977) (lf 9298239982621621616704) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930637) (lf 14966734898) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220741) (lf 3473751) (lf 990902974870536228) (lf 1220741)) (node (lf 12416639145) (lf 954848888547278876) (lf 12416639145) (lf 12416639145)) (node (lf 990909030104334484) (lf 8855401042256591503444) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528306159701) (lf 13557555274) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 270359) (lf 95668450910254) (lf 8707908129171172032550) (lf 270359)) (node (lf 96718788228421268288241696) (lf 1008898681950765096) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139103053717661) (lf 105012756086796) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599003) (lf 8117233999950018412552) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630618117) (lf 9482761497348356702400) (lf 8560036924712169029644) (lf 4630618117)) (node (lf 1044936279962468488) (lf 1008908582051905594) (lf 8707746009480191049784) (lf 1044936279962468488)) (node (lf 8634058124478159274122) (lf 7896134305132256542774) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911047) (lf 860285396771553322) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3350935) (lf 120956211920916) (lf 1171471)) (node (lf 8929061901273685835922) (lf 1008926174237950042) (lf 8560280149878373056580) (lf 8929061901273685835922)) (node (lf 63227757764691) (lf 1008922871206674504) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175194347) (lf 1044940129259290680) (lf 16175194347) (lf 16175194347))) (node (node (lf 14429905047) (lf 3490145) (lf 7453250308979743342630) (lf 14429905047)) (node (lf 67623924949035) (lf 9298167905236374257692) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626072694859) (lf 9298276023513268551766) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712114405) (lf 14094426194) (lf 16712114405) (lf 16712114405))) (node (node (lf 1826959) (lf 954870333855924252) (lf 846774590507466800) (lf 1826959)) (node (lf 1613893) (lf 8855364989270316662824) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1062972117002059788) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658288700) (lf 7674593206973476683784) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9597689991) (lf 3293453) (lf 7453367388276404027404) (lf 9597689991)) (node (lf 12684976269) (lf 1080969474624847936) (lf 7305793462074738245692) (lf 12684976269)) (node (lf 59928820162573) (lf 8265105217603160948794) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205353373736) (lf 1099000916034355242) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 114358739894408) (lf 3375433) (lf 1044926379994693668) (lf 114358739894408)) (node (lf 134153036562580) (lf 8855193845887406506012) (lf 114362765934666) (lf 134153036562580)) (node (lf 133605361377491) (lf 954876376337989708) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991999184944) (lf 1004411581708681284) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14698127515) (lf 3285391) (lf 8707664934791293583398) (lf 14698127515)) (node (lf 68723839311931) (lf 819747495990444072) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956382669815962) (lf 666607518017028104) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577880247) (lf 15570108511) (lf 16577880247) (lf 16577880247))) (node (node (lf 10773348921001831055364) (lf 92369916100648) (lf 990895278289027120) (lf 10773348921001831055364)) (node (lf 43435608825863) (lf 9298167911833444024360) (lf 43435608825863) (lf 43435608825863)) (node (lf 942187) (lf 12819005460) (lf 942187) (lf 942187)) (node (lf 139104127525053) (lf 103363220307976) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11342520455) (lf 3260709) (lf 134149814779916) (lf 11342520455)) (node (lf 61026049810471) (lf 131952334995528) (lf 8560226102284798001212) (lf 61026049810471)) (node (lf 131405666967751) (lf 1080969471202000960) (lf 131405666967751) (lf 131405666967751)) (node (lf 8255266859) (lf 120952655151152) (lf 8255266859) (lf 8255266859))) (node (node (lf 12013723795) (lf 3539279) (lf 936849882931986468) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 9150422815860589019164) (lf 8707854109065387671632) (lf 9076653869361651925142)) (node (lf 64327672045637) (lf 1080987063388209228) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153054011597586640) (lf 1098986074036666436) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 85837127663781805736280084) (lf 3506553) (lf 8117450189224807006246) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 9297996775047603634216) (lf 16980091037) (lf 16980091037)) (node (lf 53332555702301) (lf 12818907144) (lf 53332555702301) (lf 53332555702301)) (node (lf 141303956283625) (lf 1099008066416705644) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8486285992611741450374) (lf 1134999476013858856) (lf 13556596784) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 927837185985019950) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1597603) (lf 107764957872164) (lf 1597603) (lf 1597603)) (node (lf 2105567) (lf 8117504215927661133832) (lf 2105567) (lf 2105567)))))) (node (node (node (node (node (lf 286725) (lf 2056383) (lf 120955406614536) (lf 286725)) (node (lf 31338833174565) (lf 878307492130979886) (lf 990906273405468720) (lf 31338833174565)) (node (lf 57729796874311) (lf 1008901980485681198) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 122609103093796) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885787659) (lf 3227943) (lf 1098959680723779604) (lf 2885787659)) (node (lf 1071961176664260750) (lf 113262784528460) (lf 129754989428796) (lf 1071961176664260750)) (node (lf 8191291231262545068174) (lf 8265096213702441074752) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726059) (lf 134153237332016) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 3293521) (lf 990895278289027108) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 8855301932278463594524) (lf 8707908153360427843666) (lf 66524816023607)) (node (lf 121510330785989) (lf 8265096221399022469198) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577896691) (lf 13289119814) (lf 16577896691) (lf 16577896691))) (node (node (lf 103914386186381) (lf 3391869) (lf 7748542329347709157414) (lf 103914386186381)) (node (lf 516143) (lf 7896071247040891846696) (lf 516143) (lf 516143)) (node (lf 68725718491165) (lf 1044940126038065160) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445854497302812360888) (lf 76974940848136) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597579) (lf 8657838145) (lf 9002677717688710758412) (lf 1597579)) (node (lf 57728186064937) (lf 100066497495094) (lf 107764085456946) (lf 57728186064937)) (node (lf 99740291233317385855918146) (lf 864791189114060854) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7047274567) (lf 134155384815652) (lf 7047274567) (lf 7047274567))) (node (node (lf 1207006482449645572) (lf 3359031) (lf 108861583835156) (lf 1207006482449645572)) (node (lf 11289668611578869858322) (lf 954876383787122766) (lf 8707773037675025088580) (lf 11289668611578869858322)) (node (lf 12396644407632502292552) (lf 123151745384520) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16980484331) (lf 1062972119552196658) (lf 16980484331) (lf 16980484331))) (node (node (lf 1237015) (lf 3473755) (lf 1044949469739221028) (lf 1237015)) (node (lf 16711688377) (lf 1134992876326453276) (lf 16711688377) (lf 16711688377)) (node (lf 12618104422856248672278) (lf 9150593983432754987092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13724936101522781798484) (lf 1044946171204460618) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 188431) (lf 878294296783290396) (lf 6936804527508742930474) (lf 188431)) (node (lf 140750441922748) (lf 954855485617045544) (lf 140750441922748) (lf 140750441922748)) (node (lf 1135028616763703452) (lf 891817738975625228) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846250171) (lf 828737101985251336) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 9395634188) (lf 10000343173)) (node (lf 10994736881380318601250) (lf 107215269199936) (lf 111063023042616) (lf 10994736881380318601250)) (node (lf 51132458688581) (lf 9150593966940080570422) (lf 51132458688581) (lf 51132458688581)) (node (lf 9076870068535266164902) (lf 891817740988891178) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695887) (lf 3506497) (lf 8707908119275567382548) (lf 1695887)) (node (lf 16443220147) (lf 1135030262339436640) (lf 8117477228414757322822) (lf 16443220147)) (node (lf 50033618214931) (lf 1008923970718318664) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040943791) (lf 891817742196850748) (lf 16040943791) (lf 16040943791))) (node (node (lf 10067542152) (lf 3260771) (lf 882796790993518630) (lf 10067542152)) (node (lf 103916399583387) (lf 783718698971414568) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439131) (lf 105013293342740) (lf 121510733439131) (lf 121510733439131)) (node (lf 16443547861) (lf 1044950575089516626) (lf 16443547861) (lf 16443547861))) (node (node (lf 1335331) (lf 1080971123422527516) (lf 882806686598234160) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 8855392010868080934952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12987084341976450596896) (lf 105013292957716) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 139105067180253) (lf 828737101985349640) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13355835527) (lf 3326229) (lf 108861046964236) (lf 13355835527)) (node (lf 15839232170) (lf 1135014321366990912) (lf 8560172059089269456956) (lf 15839232170)) (node (lf 100344827939109294114947140) (lf 927847081589669952) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579048063144) (lf 107758515421232) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3422724115) (lf 3195211) (lf 101158828245028) (lf 3422724115)) (node (lf 65424767508519) (lf 7822203199355556839452) (lf 127556905664586) (lf 65424767508519)) (node (lf 8043744303020015894674) (lf 963886874261880908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107241) (lf 945863686705791044) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14698373275) (lf 3506545) (lf 101166210285606) (lf 14698373275)) (node (lf 1548475) (lf 8855256902879259574312) (lf 1548475) (lf 1548475)) (node (lf 53332555816989) (lf 860285394489851912) (lf 53332555816989) (lf 53332555816989)) (node (lf 2039929) (lf 16376127604) (lf 2039929) (lf 2039929))) (node (node (lf 30239724199943) (lf 954870334661230632) (lf 936856480001851440) (lf 30239724199943)) (node (lf 98531217821735768226848834) (lf 7822257252446690033710) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876163) (lf 1044940126843371540) (lf 1876163) (lf 1876163)) (node (lf 9335178535360133824700) (lf 107761266884616) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1958111) (lf 8560280116893024223240) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 927837191689322542) (lf 14093533232) (lf 26940786663433)) (node (lf 44535120437257) (lf 8855364992568851546158) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 1564708) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403029131) (lf 3244331) (lf 882786895388868628) (lf 10403029131)) (node (lf 62125695688745) (lf 117660831105100) (lf 8707908141265799938108) (lf 62125695688745)) (node (lf 1712209) (lf 8043744292016778559552) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 891817741525762098) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537312403) (lf 3227987) (lf 990899676335603748) (lf 10537312403)) (node (lf 11511308769138242404392) (lf 927827290380369948) (lf 129757942218856) (lf 11511308769138242404392)) (node (lf 117112149942421) (lf 9298122896727891165262) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880275) (lf 1044943978019749958) (lf 16577880275) (lf 16577880275))) (node (node (lf 121508719730837) (lf 3539325) (lf 9002920926362240368678) (lf 121508719730837)) (node (lf 1564847) (lf 9150449844055423057960) (lf 1564847) (lf 1564847)) (node (lf 123709890977949) (lf 1098983321566609416) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410180968632) (lf 6567707497755597504520) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 1089541) (lf 17249050817) (lf 909804095509135372) (lf 1089541)) (node (lf 101716168335497) (lf 1008906383028650038) (lf 7305757431078695960632) (lf 101716168335497)) (node (lf 99740291233317385788735498) (lf 954863182198407222) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798663) (lf 1004418176765280294) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537246859) (lf 3277113) (lf 8707773011286746021908) (lf 10537246859)) (node (lf 12550856883) (lf 1135020366734786638) (lf 8707800059272789360708) (lf 12550856883)) (node (lf 132506252353743) (lf 954876376337989704) (lf 132506252353743) (lf 132506252353743)) (node (lf 1135039063399416036) (lf 945860937456959544) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1237127) (lf 3244381) (lf 15570108452) (lf 1237127)) (node (lf 12953526441) (lf 8265096193911231774748) (lf 12953526441) (lf 12953526441)) (node (lf 1108007568553951430) (lf 8855419057754612645974) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114419) (lf 1099000918181838922) (lf 16712114419) (lf 16712114419))) (node (node (lf 1269903) (lf 864780749122306076) (lf 101166478721066) (lf 1269903)) (node (lf 581699) (lf 1080956277062467624) (lf 581699) (lf 581699)) (node (lf 778331) (lf 12818939916) (lf 778331) (lf 778331)) (node (lf 70926889558125) (lf 9127100424) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 7231952416195958210572) (lf 13221666949)) (node (lf 11745452171) (lf 927848738507571264) (lf 8560226100085774745656) (lf 11745452171)) (node (lf 51132458688525) (lf 102259682246714) (lf 51132458688525) (lf 51132458688525)) (node (lf 66528037642281) (lf 11409285162) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892706439) (lf 3195205) (lf 828753594659684388) (lf 13892706439)) (node (lf 16443187349) (lf 6715371533333206204444) (lf 115462009143366) (lf 16443187349)) (node (lf 102158438020456222074355730) (lf 1117012562409111624) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8855513644349823500462) (lf 12617244732) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269787) (lf 3211625) (lf 11140464678) (lf 1269787)) (node (lf 7010609527555859234970) (lf 7895990182247599030312) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855819) (lf 108864469721158) (lf 138003407855819) (lf 138003407855819)) (node (lf 8121147447) (lf 1062972121699680338) (lf 8121147447) (lf 8121147447))) (node (node (lf 417827) (lf 819747502097350696) (lf 990893079265738800) (lf 417827)) (node (lf 116561454579844) (lf 8855401018067335692328) (lf 116561454579844) (lf 116561454579844)) (node (lf 1153045214564942032) (lf 882810540257738772) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224719069) (lf 9127198728) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7305658333200028598407) (lf 3522845) (lf 8707773006888699510796) (lf 7305658333200028598407)) (node (lf 15839232140) (lf 116559171977288) (lf 8560181066288524214332) (lf 15839232140)) (node (lf 1695823) (lf 1080969471201968192) (lf 1695823) (lf 1695823)) (node (lf 1117024664621449384) (lf 122609103093808) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 3422773267) (lf 3342667) (lf 393252) (lf 3422773267)) (node (lf 93696104730989123407757334) (lf 6863008536317934354460) (lf 8707854105766852788298) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 1135023662652096588) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 14966882372) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 51129505521677) (lf 3309941) (lf 7305757421183091310630) (lf 51129505521677)) (node (lf 16980091067) (lf 837761894499958824) (lf 16980091067) (lf 16980091067)) (node (lf 68725718605901) (lf 1004410478170505224) (lf 68725718605901) (lf 68725718605901)) (node (lf 13872528070710259515496) (lf 1044956066809110620) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 88859811120685952419553314) (lf 981891932425502760) (lf 1062957271447273520) (lf 88859811120685952419553314)) (node (lf 98531217821735768159698950) (lf 864786790799114286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892547) (lf 105014769303588) (lf 1892547) (lf 1892547)) (node (lf 1056863) (lf 7674737322161552801800) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1335429) (lf 8658067569) (lf 666609713886167052) (lf 1335429)) (node (lf 57727112241161) (lf 1080959579020197934) (lf 15570108464) (lf 57727112241161)) (node (lf 12101532530700077023240) (lf 8265123225404600696878) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15906709733) (lf 120952655151140) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476885643) (lf 3359023) (lf 1044916484390125588) (lf 11476885643)) (node (lf 11216124835161333678120) (lf 123158389325900) (lf 108864805060676) (lf 11216124835161333678120)) (node (lf 53331750412361) (lf 9150593972437638709312) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722712141) (lf 1004417078058942514) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10537312389) (lf 3424597) (lf 13288128548) (lf 10537312389)) (node (lf 1515703) (lf 1080949679992668188) (lf 1515703) (lf 1515703)) (node (lf 134705007206549) (lf 9298140911126400680014) (lf 134705007206549) (lf 134705007206549)) (node (lf 16309182643) (lf 1098987173548294214) (lf 16309182643) (lf 16309182643))) (node (node (lf 990895282651873428) (lf 3441023) (lf 120957419880486) (lf 990895282651873428)) (node (lf 70922862534705) (lf 954855485617012776) (lf 70922862534705) (lf 70922862534705)) (node (lf 139103322218709) (lf 76972189581324) (lf 139103322218709) (lf 139103322218709)) (node (lf 8255135803) (lf 7453151213295266594824) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630585349) (lf 17248952545) (lf 1062926485121433612) (lf 4630585349)) (node (lf 101166412513416) (lf 878307492936286266) (lf 7674728341350577111096) (lf 101166412513416)) (node (lf 981897982089117834) (lf 927841584031563830) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577798375) (lf 1044926379995160614) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155205) (lf 3506491) (lf 8707800032884510294036) (lf 1155205)) (node (lf 16308986035) (lf 1008923975214694486) (lf 127556503011396) (lf 16308986035)) (node (lf 131956429430990) (lf 1117005965339246664) (lf 131956429430990) (lf 131956429430990)) (node (lf 7584211023) (lf 14966784056) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429642899) (lf 3408225) (lf 1062977062656868388) (lf 14429642899)) (node (lf 33539064487979) (lf 8265123215508996046876) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798001593970114710) (lf 9150593984532266614870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028053) (lf 990906280049344592) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1564823) (lf 89620667269148) (lf 8560226092389193351210) (lf 1564823)) (node (lf 1630403) (lf 7896134297435675148328) (lf 1630403) (lf 1630403)) (node (lf 1827035) (lf 1044940126306500620) (lf 1827035) (lf 1827035)) (node (lf 68726792364093) (lf 6936723444023752441864) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4764852231) (lf 3178765) (lf 8117396131735627300876) (lf 4764852231)) (node (lf 15771984011) (lf 981891934036115520) (lf 127555697705016) (lf 15771984011)) (node (lf 44535388872717) (lf 8265096210403906191418) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487820840) (lf 1044940128319766570) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14026924169) (lf 3342661) (lf 936839987327189028) (lf 14026924169)) (node (lf 1098981675520901268) (lf 756690504405811228) (lf 129755660517446) (lf 1098981675520901268)) (node (lf 133605361361107) (lf 1135030259721961544) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129722499121) (lf 1098983325056270396) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10537361555) (lf 3178861) (lf 1098969576328527910) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 9297942731852075089960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8191345281055680184474) (lf 129755190755423) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130775) (lf 14764728412) (lf 16712130775) (lf 16712130775))) (node (node (lf 1315073083908046852) (lf 878307491728326696) (lf 909830483788398640) (lf 1315073083908046852)) (node (lf 1630279) (lf 8855419032465845207080) (lf 1630279) (lf 1630279)) (node (lf 942181) (lf 936853735786283028) (lf 942181) (lf 942181)) (node (lf 139104664527069) (lf 8560090965708674318344) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9740205152082650513412) (lf 3178789) (lf 120955675049996) (lf 9740205152082650513412)) (node (lf 61026184060971) (lf 119859854393416) (lf 8707773033276978577468) (lf 61026184060971)) (node (lf 114912858300615) (lf 954868679756578880) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449960523) (lf 778288) (lf 7449960523) (lf 7449960523))) (node (node (lf 10403094675) (lf 3440975) (lf 11945787428) (lf 10403094675)) (node (lf 135802102669479) (lf 837755297430192156) (lf 127557308317776) (lf 135802102669479)) (node (lf 64327135158341) (lf 1008926169741606988) (lf 64327135158341) (lf 64327135158341)) (node (lf 1085498367919587536) (lf 1062957277017636932) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 51131384569869) (lf 3408249) (lf 8707709970787567370278) (lf 51131384569869)) (node (lf 1548445) (lf 8264979106917989695528) (lf 1548445) (lf 1548445)) (node (lf 68725987057749) (lf 945860934235734024) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775554793) (lf 1062977068226936936) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 127005875298439) (lf 1080971124227833896) (lf 990900775847247920) (lf 127005875298439)) (node (lf 1035945575865442498) (lf 9150449847353957941294) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925283) (lf 14965669924) (lf 1925283) (lf 1925283)) (node (lf 2105595) (lf 8117477194329896861704) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1335431) (lf 8658034785) (lf 7305577262904345001996) (lf 1335431)) (node (lf 31338833158153) (lf 864791194952532022) (lf 1099005860212703280) (lf 31338833158153)) (node (lf 58829174317131) (lf 9150666020136072118318) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906676933) (lf 129755190755364) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3195187) (lf 7305793440084505690132) (lf 1155085)) (node (lf 32439284424723) (lf 136352529055820) (lf 7674755369545411149892) (lf 32439284424723)) (node (lf 62127843418185) (lf 113254932774984) (lf 62127843418185) (lf 62127843418185)) (node (lf 13429788193594314408036) (lf 990896933328093234) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14295408773) (lf 3490135) (lf 1044946171204288548) (lf 14295408773)) (node (lf 136901614297257) (lf 963856087936237596) (lf 136901614297257) (lf 136901614297257)) (node (lf 1098999269653364884) (lf 9298122900026426048596) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727597867109) (lf 13556768842) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 270351) (lf 107215269134371) (lf 846770192460939306) (lf 270351)) (node (lf 96718788228421268288176160) (lf 1080956277062434856) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1135030266232520916) (lf 860285394758287372) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980598971) (lf 8707529810309797806088) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483200005) (lf 3162371) (lf 846753699786522636) (lf 2483200005)) (node (lf 1044936279962468488) (lf 1080966176089964602) (lf 7674737348549831868472) (lf 1044936279962468488)) (node (lf 44535388921925) (lf 9150539923744552026166) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911015) (lf 1004400584847409194) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301985295) (lf 3375425) (lf 127553281785876) (lf 5301985295)) (node (lf 12685090995) (lf 1008926176385433690) (lf 8707854102468317904964) (lf 12685090995)) (node (lf 47834460741651) (lf 1080980466318344264) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194343) (lf 1062954527768805432) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659209) (lf 3514795) (lf 8707628905994274553894) (lf 10134659209)) (node (lf 94905178124558541550665754) (lf 9150666010240467468316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 8855446081551400173658) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114389) (lf 14093639762) (lf 16712114389) (lf 16712114389))) (node (node (lf 999903581216882830) (lf 981874339434151964) (lf 936846584397054000) (lf 999903581216882830)) (node (lf 46734412161093) (lf 9150512894450206359592) (lf 46734412161093) (lf 46734412161093)) (node (lf 12987084341976450695248) (lf 1098983321835044876) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 114852675792889672121417788) (lf 91268592222216) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10134560903) (lf 3326221) (lf 7674728317161321299980) (lf 10134560903)) (node (lf 15906349227) (lf 1080971125838446656) (lf 7453367414664683094076) (lf 15906349227)) (node (lf 59929625468997) (lf 8265123232001670463546) (lf 59929625468997) (lf 59929625468997)) (node (lf 136905372803303) (lf 105015306240048) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13959807116) (lf 3424585) (lf 1062940778772611108) (lf 13959807116)) (node (lf 1499191) (lf 9150341751067296202780) (lf 8117504252211544850506) (lf 1499191)) (node (lf 120410953375891) (lf 981897974504865868) (lf 120410953375891) (lf 120410953375891)) (node (lf 111225344864161882050265136) (lf 909834883244310596) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12550627475) (lf 3375473) (lf 6936804525309719674918) (lf 12550627475)) (node (lf 68723570860061) (lf 819747496258879528) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810525) (lf 105012487553032) (lf 1810525) (lf 1810525)) (node (lf 16577781975) (lf 15571083368) (lf 16577781975) (lf 16577781975))) (node (node (lf 1315106069256880132) (lf 107213658619944) (lf 1044938474622779440) (lf 1315106069256880132)) (node (lf 56630687899719) (lf 9150666016837537234984) (lf 56630687899719) (lf 56630687899719)) (node (lf 106994141370981130044981282) (lf 9932890132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131228) (lf 8117414143935113560072) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1122437) (lf 3309861) (lf 8707854071681992327180) (lf 1122437)) (node (lf 91277957943850287122137102) (lf 131954482479176) (lf 8707800054874742849596) (lf 91277957943850287122137102)) (node (lf 114912858267791) (lf 1116998268757835840) (lf 114912858267791) (lf 114912858267791)) (node (lf 7181262891) (lf 127556167467056) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161207443) (lf 3178833) (lf 12348489764) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 864776895194464284) (lf 120960372670546) (lf 9076653869361651826838)) (node (lf 51132995510293) (lf 1135030259721961548) (lf 51132995510293) (lf 51132995510293)) (node (lf 1990771) (lf 1099000917779185732) (lf 1990771) (lf 1990771))) (node (node (lf 85837127663781805736280076) (lf 3539321) (lf 8560172046994641551398) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 864783492264230952) (lf 1564735) (lf 1564735)) (node (lf 68725987057693) (lf 9127583752) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956283577) (lf 5460866824533992112136) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8486322021408760414342) (lf 1135014319756378152) (lf 990902974870536240) (lf 8486322021408760414342)) (node (lf 8486466157489704943750) (lf 954858784151896110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8929278100447367282850) (lf 122608700391460) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105535) (lf 8560226073697495678984) (lf 2105535) (lf 2105535)))))))
set_option maxRecDepth 524288 in
private def p35936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7cc125800705be0cd415e9220a75b4ecc03091670396180487f820b008648e430f9259275a07629d9d3b3276a43fa9ddc3c50d464ee646893b792e625629dac06122ce072c300820b03b94ece87f805100c6490443b8841110601848b381cb0c4e082c0f893b3235e09cc8e653b380c6490431388771082014443f884b11aa23641d78601275a496430f82612472415420183eb078a11bc22586fd248d4eb62f185e900c64904313806122ce21dc420888300a2072c10581f104e2096c4a183af00be01749cf86010bce3acc75b93ad0bbe19cc923843b02ce06fa9d8c7b30e4d4eb602f805d24b63acc75b870324420d2c0df539f8c021874310925921fe48e41d68043275a4ec49d9887910fe4e7c421884b0bb2253c46a83c50d2e4ea432c53b3a1fe188491c93ab808618049d553b1a75a43fc31092390086072430e92590c02179c2f0840d0806104492592411fb2018c1fd8477248e19cc9cf93afa75207729d6d0ff0c4248e402183ad0c3a496430093a7275a4dac1e253ada1fe188491c80430c022354425887f27574c849d4c21d23994e9e22484632747491c0499054a73f21fc42588d510ee210446c90ff0c4248e402183ad0c32495c30085e70bc64e7c84d93a3078a11242318455248e415492580d91fb210e49d2c46f08ee4904313805507d54e8e31092390c32495c2f485e70bc23acc75b840d0806104492592411fb2018c1fd804708fe4e8607a802ca73f21fc42588d510ee210447290ff0c4248e402183ad0c32495c30085e70bc24e7c9238449078a10342018411249649047ec806307f611bc215808901b241529cfc6212472179c2f193a1273e10ea9d0d0ff0c4248e402183ad0c32495c30085e70bc20f241e384550806104492592411fb211dc03183faa73f13e427f9397a4aa150c929538ba1fe00ec92d81c90c02077c23183ad0c02179c2f2887710fe210442588e511aa0f249c284ef09fa13dc84d925524a603ec27585390a86491c044867308594dae9b59247272e23444228859012641549c58085014d4dae9c5860126d62354425887f273d4e2e02190fea6d70eb430085e1010a009c00d936b24b6187430c925924ae43fc339840324820fec237842b11ca210443b895726421944350536b875a18041e484ef0bca009c0118eb31d6e4e1427b909b24a613ac0b293a1248210149b5938aa743009c2f2802309d614e41d686010bc2021400d83fb08de10a4472884110ee4e7e87f939d8392077a9b5c539075a021420192570c2e496433980a726d610b29cbc3ad0c02179401380230126415401e83c909de4e5c920840324ae186492d84fd09ee49549cdd2532733150c275539789de17942f080270046006c1fd84770866492c275840d24a6495c27b861924b54e56472898111994e46920847707f54e2687f933f8076077a0edc61f24b243fc042802700264e4484d81db20aa11441e7861f24b219cc1d8862124b6180428a850f24aa494c3d8853b26c24cfc21641dba1fe4e4484d861f24b219cc1d881c90c36495c3008085004e004c7598eb7011e4e247ec83cf006a088c28a850f03b649549298877089a14ec42088e508594e4630f92590c42496c30d92570c02004c0e483b5007e0f3c277937d10f621f4422884712b2218c9c8844d24aa141c929939381d2042a9c8c6730d424e3e36a91cca71b0eb49c2909b1d663adc1e2803d006e4e2e82a8fd9271302349c3c13f037d4e1630880410a060f229c1c5f90bca0f529c0c6ed0dce204a9bfc4fb01d204329bec61303bd4dee3b1813d0a654de60e181ab0b8621c44c98934a6ef14e42a1925307661c0407484cca6eb04349b9c87d26e32574431536f80760724277817324aa141c92980e903be4db643e884710c6042a9b5c8e51302215a9b4c7770efa204a9b3c04d07a14d9636086f8a6c71b0c144535f8f3a15622e8c5b50ba11bf61dc935e8def1bdc3fd86fca6c319cc22686a2a6bf1a4404d8438a6bb1e9c1a8535b8bfe1b3c384881281eb03dc07a81bea6b31b342445357876a11dc1e885e308714d561c782868fd316ec366848c8fcf1f9c3fb87e8a6a704c418b8144a6a316ec244534f9302239246dc84111b1001e003800511b54cde1da9336a69b2604445534b913e239a9a4c007000619d41245347826606fa458c84f116124464238910a68b189c1f553439086253a9a0c61b2671236e19b87030559228e42388a2913f210c46d4885910a260c44f4893885623b4449533f91ca26044ab533d911a07c299dc98311094ce61da83d0a66f188428c83d485070e3c14148ed909623b2446c88513062232450c9811105223e4508973111d4cd609b813b005904e609c813500594cce097812d00590e9e1c483a6a6631e740ae8558a65f1be430b86faa65b01b40ff532b9166264c4c2439f87020e7a03ec07d010200b2994d23909e2494a993c15902ba10ea924d3272492118c91a532788a2112c91e532583a200842f78200a647100c2088ff0a64307240ed531f952612ec547528f8ffe1fdc0ad8352a3c3478436b86d323bd47868f086d9251d3386251849919c14c7624f84a1092a32ca98dc06500d206fa7c0c04d07a900ce0198f81006200d48094f8180663e3401d8f7e806700cc01c803f1f014c6698c907b08c24c2a98cc46308be41da98bc1c50739) (ReplayFast.packedGroup 6 0x4ec42a1870124a51e3e2248455248e492c9d381db24ae186c91c86190c2e49649c590550f1e03647ec478f83b6495c30d9239075a43fc021861924b6179c2f19389080a103c920924b08ee10e20edc60103b63f6446c90ff0392088c4319167109e48e40ee841110f2210c429878e909f076c7ec90ff044623644279247273e496c300861f24b219cc990888310f648c442287b312b22a8a441c1db1fb2218c8b380530c5243fc11181c9273e2364427924724b618042f485e5264221dc4208883128607cc9d482df0e064f0c91083670579218e0ed8fd921fe088c46c884f248e180454d861f24b219cc990887b108a25644318aa3a71e1a7a431c1db1fb243fc11188d90c022a6c30f9259264221f4423886310f6211442c8877108223944279247273e496c2f3939920aa013455183cea7331ec492a87ad0ce60ec40448451154610b4055853926d705ac2d34aa389de1ec492a85070a2a494c9c9909a9537076c7ec90ff0446072446c860103ba2a8c0ed8fd9247210449cf88d9109e491c1d8925b0c0221fc42588d5078e13dc54d92530a5a052a551c1db1fb248e4208939f11b2213c92383b124b618042f385e5153601b4551887f109623541e384ef0a0613dc84d9253277a13a2551c1db1fb243fc11181c911b218040ee4a9b83b63f6491c841121fe088c0e488d90c02490402a807710a6210c43c81dc929f072443b81dc8f1f085c02980768f171e3c3fc878a91b300d487f484fa6d64e7c92d85e70bc6213c1d683af076648e492092530c3e496421d84390a86153c23b925524961ec422c86d315462a6c41587de909f4dac0ed8fd90c02179c2f193992472187c87f9259044610e49d29055009a4c8443b88811082213c48a88d9129e4e8c925494f8da6076c7ec84130bce178c9b5843b0a724e7c92d86010bd221e443d8843108a253c4ac86590cba17642ed86270c5249048b3806d005a0394350845924aa150c92984cd0e421a7a9d2c46f04464c8443b88791082210c46c89012746492c254c41308ba12a29d1d3a508ee102c920539ba76e21ea9ccd36b0bce178c21d939924aa4e7c92d939726d6076c7ec84112712233442088d9077a179c2f185e108724e9492584531942146c268939b00a201549da539b83b64e7c92d936b1fb210449c488cd1082236423788cf1086214c9a281db1fb2179c2f0924107fa01b48b3821700f14e669cf925b272e4dac0ed8fd908224e24467884310a62334420890b273214e42a192530e0213340058074a7334dac2f385e3087512a636984a8a72f140c27e84f72136495492980fb27354e2630085e70bc60f1c27e84f7272e10ea9b5c1db1fb24e7c92d86010046024c82a803126d648e41d6841127324e241e393a3273649529ccc1db1fb2024c82a80310c022354425887f21fe4e461119320a6d7076c7ec809320aa00c404d91af039a0214011801b273e496c30085e70bc2187c87f9259044619d4990887710f62104422894310b22564445924b26d649549cc925307661c042ef862727214e662f385e50a0e4e629b5c7b108ca1a8a445c03108ba029a0edc88b03b6496430f923926d64e8c9d69254a747118422393a2a75b18040ed9259275a43fc8e6938d10fe212c46a936b0c3e48e41d6888b0046006c9cf925b0bce17849d7924701264e6c82a83c708ae100c9c8924aa75f076c92c936b0c3e48e4225843f276641529cdc5e70bca13bc27b939aa6d7076c9b59258a71b0874990536b8c024e7c92d888b0c3e48e49b5938911aa212c43f90ff03924eb49d741db83b643fa9c4c3ad078a00f482a808f27194dbe2f385e107f5076e349888b273e192431181db1116491c04990550076026c8d786750c921a4c9cf86230392004c30085e7271221ec43e8845108e47344ac88630daa1a842329255079e13bc283851524a6426c074936f02194ea61d886730bbd222e87f93a911154f0e380870324a6041491053778f621404393488b911643fc9bb92392786426c01f81c90c02077443e884710c617a42f38049005a039402483cf09de042a9e1d0ff273e496c44585e90bce4ddc91c8049005a03e4910870301ca180430f9259278a076407d9253278613bc1e741d9839207629e2d3a921fd4cfe0e4933ea7870ecc43b887d1082211c485896d099a1c9c9d885390f5a1ec491892550a2a063c2d353ab8ce61a829bbd3c3273e496c2f385e3275621dc420890b278a011402390552136112c2308503248e49549bb843aa78b4eac43e884710c643fc021888b273e496c2f485e7005a03949de909b0a06042a9dec0e510fe212c46a88771082242c1d6939f24b6180407c80fb2442494c38184f709960f1c29293bca7574eac87f53c3a1fe010c1d681c9273e496c30093c5008e426c9e19384a78b43fc02181c911164e7c92d86010bd2179c01693c127872354425887f275d4f061d693850792426c27b80fb24a54efe33a86a0a77b179c2f08403276b0ff492053b381b2492a99ec8d3108e218c086488ba7664eb492c888b246243fc01d9055267a4d2612e91aea67b4ecc87f806122ce082c9d692590396018c920862700a24734139933d26914eb630f90ff008648e2445c05100c2459c03192410c4e00749d993ad235e43fc33a800303964e7c92d86010bd2179410581d910ee2104441888b113a)) (q (ReplayFast.packedGroup 6 0x251c2ef4945928a177a4a1c9430bbd21d64a585de90e725242ef41ab90e606aa438c8750355213643881aa801f213400748499092003a41fc83f001d077e0e4860b03bd50fe027851507a90cfe1c1833e86830e0c1a0453f8b5e14fa293c5b10a4d14a62d8852888eb16cc23a4ce1893e3382214c3b1085110b61d8842c884f0ec421344cd876613322e1c5ad0b8516fe2d685be8b8316b42e0542d876a50b2a12c1c5284950561c5941487a70ed41e9535f8b6e4d7a9f5c38927d54fde0e893f69f030ed47c053cf8b724f3aa01c1d328054fb61c593eca7fb0eec9fe48e5904e23929e4c67f27914d661dc9358a71f1c5c9c74aa387722a8a9c2c3ad270950f6307933ea6df018c9b752e187724b829c1c04d27050f461da83d0a6cf0ed49b35363871e4d8a9aec38b26b94cc62ca9330850b0e3c142428b871e0a2a246c5bb091950ee1dc8f808aab16dc2aa43cf876a0f3a1eac3b507a90f361da83cc887b0ee421e4437877210da21ac3b90869121e2dd8486890b16ec242448b8b76122a17dc38d05f50bfe1c682fe86030e3418044e5877613921abc38b06ad0d461c58350869f0e2c1a741ff83a207fa0fdc1d103f508060e8820089db0eec27644e78776139a0fcc1d103f10ff61db83fc8a6f16e429b45358b7214d2299c5b90a650be61c682f885fb0e3417e42bd83aa0af212dc1d304b50ffe1db83fe87f70edc1fd43f7876e0fda1fcc3b707f110e61dc843888770ee421d44eb877613aa297c5b90a5d14c62dc8530874b0e241d245cd8b6a17322aec5b70ab915662db85588aaf16dc2ab455b8b6e156a993c3b9264d172e2da85ca8b9f16d42e7542b876e50aaa00c321284d4fd61dd93f48bfb17f4a00537b8b724dea9a0c04d26814cde0279336850f07e40ff863f050d50e602083c6911325ec444491f927e247a455c97b115550de03281bea86b1b0c37a54338e4a50c61e388d512dd50be07393c0a85b187c1ea542b80da19141ff40c9819a032401643c7875a0f1aa14c5ef004207f2a13c38d0eb204c417e54258b5a209c2e151dd8b2e173284ad09523ba05c4824542386b6508285dd0bb09f613dc85050bba176140c95844e9877613a2a10c5792809507e1c780c526c550760e0835b02a205f2a0dc165283303040df54178c2e19aa437c8cb10dd50160e29404a82b1e7c1a845c78b5a171a1e9c04907a5504e31d866a8d7f1afc35e85fea8230e3409882f8a81f070c2bc85ad103e170c3b7940d927225e64bd8978a81702e40cd53c1875a010408593c1078d13a638b84e8a8130eec1da8520a80f05640598192a42720ac35587e0a3e316e483993f70ebe14d284cd1f1213213e490944e9820a13a2441c82b11064fcc2ff54058b5a209c2e18959073d500e1dc86910bfd50062f7802103fd4ffe2da882d0b990d4e1c58352912b22f444a53fd81f613aa9fdd3f327ed4fe689584f12219096615e802d04b2058c1aa53f780c207fa9fac5b70b7213929f9c6430c7e204a9f8c24d06a10aae0e782aaa7df0eec07d84e8a7db1e7c1a948839056220a9f5c82f07494fa61dd84e890ab24cc42a53e783a218ec0fd435587160d529f2c38b0f3e0d529f1c15b03314f8605c80de85130e3c14443a387120e8a9efc6070cb54f760e6808704894f6e14293d98d961b1c2ff43c3875a0f0a9eac1cd010e092a9e9d3d3256e102c94b53d38822101496a43a990760ea283fd3d327aa418c224907ea7ab4f4c9ea844720c94f5e2088607078d4f5622693d3a0de41b422f905ca7a3116c22b844525494f3e099853291270ec433f889327914f36227844b257d4f2e01e93c6a7930734045824aa78f18341e448d5926623529e2c1ad02954f0e074803f09f64db49be4865926621929e0c8d710cf22f443353bd8bd617b43d550738c8a41ca9dad30b0892114495a8f8120ed12262da84b1018e12229d7c83b074d4eb606280dea75320bc1d353a790360e729d2c3ad08aa18341e253a3a69a21da9d0c83b0ba11e0e3bd878310254e7e0458248913b260444e5399818e03729cbc1210a454e3e08284ec85db0e14176538b9082233a472c38111c94e2601b83c4a6b3024c21b48979326225a0bdc5ad0b8a05ec996c93710d72624435479b8266052a3ccc79b0f3217fa0fec1d103f94b860498438a0e707449965069a41611248fd505fa0d24abc82f929ea0d341a4225844920e541a6970846320d14d261c483a8a4ab054c2a0505f88a2112482f52218b7603449ac4aa3812610ea54dc5ad038a23942e28959918e24f649f893c91cb07141d048d980964e82441c6bd1025218e2db838b0f52204a1e8c04f07a1214e39b87e283bb18240ee484f812e17c42f785eb04b6212e0af802c908f4c84422c077108721e4420c98310a51e3e36186f883b718040ed92570c3643fc91c81c90086077c0ed92570c3648e430b925910fe212c46a878f03b6495c30c925b10fe212c46a8843246221dc42088e50c3648e430b9259271641541d690ff008618042f385e507924f0427784f7272e494c92384eb0ce614e4216808b2691210e43f884b11aa21f4423896d10f621144ac81db24ae186c91c83ad21fe010c30c925b0c2e496430087b310860f2435193970ce6491a421c1db24ae186492d861b2472185c92c86010bce178c22493a708be491c92a93970876) (ReplayFast.packedGroup 6 0x236604881d311b12cae251849716552c5e24d8b16a633514c2e1507f86e60e8a4ccd07f13324c64951553b8c9a2f8aa9cc13d0a6d54de3a68772aa6b055c0c940ff820603fc0df553389b21692a98cb7917c252e456e52e9a5d241ec22592b8967715ec2be8563167554be24684b6aa5b04940c9552b82020962a94d49102620b140a455278af615f42ba8b30aa4b0dcc1d34c618f2a1e4c630552386ea4ea2a90c15b06d2064aa8fc38b02b606faa8ec11b028d546e194879aaa331b34068848aa8af0714a2b54d7817209ba9f1c59b27c519be4a394d68cdb19b42f0866ea9c3056ca70411f8226047c016551789a214caa85c6cd2a1554563c987bea9ff53fc0be4135826a0be2a89c8f91275544609e8534a79b170c9e687bca7af20649eb550f90021562a86c3bb0772155aa85c0d1051152a6a5488f6aa1321c447e550782c206faa82c55b2a0706bc9a85501a8fe05faa7fc86d116d52060a88795290205faa7ec24f26a953ee0d7855aa9f313449bd543381a250caa7bc0a710be235a3c7c2610f1d53d6026942c80bb011c02e802ca9e74f342e154f1835e0382a77c049079d51460e29450a9db030406f5069a0d2479a7dec82d0ba13eb67ff8fad04163ef2a75c923126d0e7e1cf817f29d321b446354e7a94e0f1aa36c82d28d9539641b85d0a9c701fc0168157021f043c0c95459905a5162a70c24d27c9537e121834182a20d02a6ec15702b200b2a6dc1330a690d061af8340a9b3248c47a54d792be1b82824d0492082111c82154d591e611caa69c75b1025534620e94cf8d7611ca388c7111025533641c83a6a9974d0c43c54c9918e24f42e354bb82b652eaa63d4c708c2113c8f254c7a3d6112c8ff54c5907e21dc9ce54c382a20d6c0bf54c186c2206c1cf54bf91be105aa5ec57f10321712a5dc24d2912200c1aa54b982a20d063ca8340a96f20dc2e754b58c420f529a3c5b9268d52c640d94b0a96720e437d54b1873e52be3df94ad92da2302a55c8e11275045e08b810f005952a648d8528a89351243705487904a521aa53c88111ad52962c685cca9471e5c20e8540a94302fc23a549f8f521572a4ec6f704c6038aa4dc6a90bfd526605b80b10059525e2ae855b09a216a2a4ac12b0a51524e04180daa92304c417e548f81860382a46c6b90522521aa45c0c5291309349aa5487a8be52164b486e0a9071a7440b858702a61e4c20e87bf28c21502a40c7bf28ff21bc4c7547d82aa1e5c1a0547b84b609a2a3cc0c527c151de0da8146a8eb04c417f547380c207f29ebd3d70b8951c631d81fca8df187c1e6546d8b36173a9fdc6c1018e1bec99793fb091551ae0ae855aa8d31adc23954678c8a0ff2a32c1af01b9518e3c98540a8c3238c4c647ed8fb2148a372d43d27361a8a36fc6e50fda1b7aa2fc1c128bb20941cf545b818a4d52a2cc59b0b99515e413839ea8ab05cc84b5453a65a05faa20c0c528815146413839f289f25642e2544d82620522371c9630dc5512e22a904092d323244b45449a88a171aa23c3d9082d511649e8966a887031412694418d864d52a19c6cd26a909fe35d827ea83718ec9fb53fb8c7219aa84cd0bb21314fc648888d28a7f1e4c29f510b8896442a9edc1b502954f5e3df93cd92da24da1d4c3890751017e46a887280bb017402f81bea797212443953c78356252a9e1c6c109154eee3089432a74f1b04379539f8f2625ca9c6c6c10df522e645c894091070744441425983aa09629c4c611129d4de62d69378a6fb0eb49dd428783a20a1a9bbc38f27b54d160e893fa82f7070c0bd51f183a247c298bc60b26ed495630993b095370e0454d51dd8b6a47724cdc5b72835266622893cc932f118c9e54995806e4f5a449c08b1125264e1c793f093130e049d3498783924f0a4c1c3ad278d26061d6938892f719fc9cf49738b5e49524b2c3af268924fe01f937c9267184c9ce41dd83920772429c82910a524a6304938c854f073c15341d78392075a1d0c3810741091e0e68246849707341254249839a0922217c3b1085d17162d685c487cf0ebc1f343ed875e0fb2177c38505dd07ce0e581f283df072c0f741f1839607c20f6c1cb03d909fe1c3827e88570ec421542f1870a0bc2122c1cd04890ab60e782ac8553073c15448cb87024c5a1cec38107390e6e1c0839a87330e041cc43c5875a0f121e0c3ad07810f261d683c889970ecc26543e9875e0fa21f5c3af07d50fbe1d783ee89930ecc26444cf8766133a2a0c5af0a8111ce2d9847290e3232c43848c99196232245cc8cb117122b646588ac835724fc0d5486d927e21b247dc93f11f5238e49f8928917b24fc471400f917a003a440c8bd1101217e45e885e914b22f4452484992662122483c933120d2176499885c922724cc489496392ca258a47cc96511f123864b288e09133259444c491792f6245a48dc97b1235237e4bd88de92db26244c349239312248a478c98911e1251e4c98946909b264c42649219326248248cc993123123ce4c988f29167264c45948a79326229a4aec95d12d924c64ae89309177257445d48af92ba22ba497c973125d240e4b9890291d325cc474489b92e6226a42cc97310b124064c18900928726044a1483f930220fa485c98112151fd64cd87f4932326543fa494b93321fd24a4c9970fe9251e4c887f48bbf))) (q (q (ReplayFast.packedGroup 6 0x1c7434b8942854757041c5838d071e0a8c7018e391bf20f9c00e8061057a17b438681fb1dfa3c5c6c78e25040600dc73543e79bf20e341c781f90402080c31283e71bfa3bdc0ec8d5990f24d0c32c894d8daa39921f3c38b071a0e3c10085ed057a03e40fc82032b4a57046ac83e71c023c0c4a68dd09ab3387c7a58de9129b010c0ee84f929cd0f9e1c5838d071e08042f682bd01f2008c31285eb03f2080cad283e71c12370427c8041078e233c9a186590daa37ca1f3c3ad0392010c0ee887710fe21e4af388db11aa4d0c4a683c7078a19646b98697087235644a1846f097a0f9a6fcd5c1071a0e3c7468e8f1bf23a940218e6d03f2080c0ee82030c4e21e49a186590daa397a736c04300c2359c1118e6babce4c8271cc38b071a0e3c71c8efd1d1a1c3415e82c70046007410085eb04b6099a71cd5c1080610447008e8f1e2e3c4c4a682c71ae6578c1334e0387160e347798e1b1ef63a8c02195a50e1a0af41648f4701ca379c27c95a885470a8c7ad42a58122096a151c2a3054a3bac7b0804312a257044a68d732bc6380c33a8d632b0238e436a8e470806080caec939c9c0725346b9889f0dfe1c147014d7380862544ae08d731e02560420182031cd9380e02195c1071a0e3c6ac820303f207ecac08d95003617ac6b88d7711b610ec20188cd0a860f1422f8d829ab3010cae0838d071e380c6b88d7708064c8443f88d5078a0f1c22f846309de360caf58d589c07010c4a895c1071a0e3c03082010bd64c8443f887911aa4d0c70186d51cd639c420183c508be118c73d95ad1b39380e32c894588063c1a44fc94d00860eb44a881cf128a21d444f88811b2a080c0ee4d95ab820e341c781f903f65604028801b0bd635c46b98439080611bc4b24951ab820e341c786250c4e08040308d70929b19cc22480432b824e7443f887b11aa4edc1e286a1080657ba152c2a32b820e341c78dfd1abe38047128e1f080656040308627040637cc10086d50bda19644a68951276e0a947018c2388924eaa152c3ad039e578c6f7867512860a9435042a3839e57041c5838d071e57b4101822303f207ec6fe8e011c4a387c028801b0bd617b431283ad006e104412d8def0cea0a8c701843908de259446d889f119a25144c082a58e0a365470442a38cea0eb40e7838b071a112404583c5119a250c41f82a50546308aaf6d5ed2b9957be36a8e6aabdb57a47074d95871a0e3c22f84631c2a365428495eb8a86024c275843b003a17ac10055e7806e579aae9c0352ba557a601a81dd2bcf102c02a8844abcb00d443b81dcabc70e2c1c795e18d22026c12d4e6da64221e473693430daa1962ae9d5d311ad577e6d484caabbb189c1d795e09b3738c4ae08d9b0c02186c310861f071e0e342f081fb04060804030838b0bc6006c12d85e5003a0af4aee80511eb63c1c1c5838f04b63934707840b006a3d9c0e68627075e577c0ee88772bc3236c4a189650cfe19d423784391e51577e3818e98abbb363c6c58d711b0e357c6b18d670cea0ebc31381c90e06250caedc87703b15766a658658abab19d44a1465b8cb6255444095ca9b37366caea55d78cfe10aaaead58b1af9366e6cd8e30aba722040ee55c7802a0f526cdc0712b820e2c1c6838f07a24d9c99c80110026005401781f90402080c2f585ed0c76096c15e8d9b1eb63c1c7078ddd1c9a3a641d780550392182404380e72b8d574611181dcab9f17b415e55cdab823c1aae5c03503b94dce07393729b370e2c1c7825b1b6e369c6ac8d951b36102c02a843903ba11bcae4c87711b62592ae3d5c7264136a6489887e9b3736dc6c98da71b3e36a46ac8d951b360ebc0e780e700aa022c0ee95c7909221faae2c2bd05b1570e40381b10a1a144c2ac55c1871a0e3cadfc64500da0802adeceb31ece1db47ad55bb871a0e3c21a84370bd6006c10055b98d0a2a8aadbc60f273a4e6c9b055b590fe56ce42e80a6ab63186ca1f55afa9ce4e72ad6c543154556ae03183fcab534db49ce55a78c42144c7c055a587160e34ad1c1050e2e0af2ad0c6850d5d06064348180ab3f185c99c488f80060014125888f055956762a185a6ab3712cc07055998c06565e36a86a090b3216443d537382164dcc0ee5595807e564e085937326415646201862727bd563e9ce87252b1b257443e558b80924ce2ac4c61b07a5561e38593fcab0b0cb4ac1c121029156061c6838f2aff01840fc54e5895e53929e1c4b3278555f61c18795128d1c56a539320850b074c0e882848e231c54388557b8f2a1efaabcc2b9020e1c2c16c54fd805a0324a7e5577807e075aabac62126cd55ce41b84b50b9d55c609985cd0ff214d2ab7c7fb0ba155b625a94e4a99f02fca67556b8266051aab4c7f910121bd2ab3c035043e184c423556590864c82ab1c1670f52156239bc8290e6e1e229e6c8192799558606080c30059557e41985ccaabb05640ab955b80fe01ec016555982a21e5419f555786de4f92aaac76106014b7e2b1841d09264b7aaa9c75102560bba198c3312a8155462bf817eaa9f22ac45a554d864a41faaa5c88110e9552638d82daaa8f087c87955458afe5202aa1c615078d0c9e1939541906a4d22a40c35f29013f1e7e395412202086c8e855418452088c8734fc79f8e3f6c10e8fa6aa7f0dcca66553d856a0d4aa29d3350a69) (ReplayFast.packedGroup 6 0x82c0ec8da310fa21ec43c895d11364d0c6a78d6b1ae63bdc4a68ef700be18a4105864903c220443ff83890cae265477e82c705863b1475486f51cca08e41c98b8c9ae735c47208d731cca017c1058d8384e60a626b9ce650db203647714d4f90ee22846d1805f0c52082c02981f11a9e3bdc6b88e4104e639926b8c38b071e1a1c1524d4f80be082c314807110f24d0c43e895d1a9e253432b4d4f836e265477e82c9058605124cad5a51dce1db43808ea9057e0b047628dcf09f649524bec53b085925460ec939b0d41251636c8658915b0cdc447489fa69610aa424c70b27d11da63db95b68e3b3b041648e8882534c84a5383c480bf38c4094805e8d67010c01b8d5e8d3306347aa442181d20e2c1c695a5057a1c347a84129871a0e3c9f38231046604a2177c037078e4e2c03b41a784de0994343825a825306dc0a540eb8dde199202fcd9b00be03ac30486071bf903ae77986151c35017e7ad8e311b36383c02f95c10ffe0e34406838f01d61d9c0d387870c3a1ce417781291db21084424840b0bd635ac030820082530bbcae0838d071e010c990889f10f24d0c34c80710252189412081fa8d3357041c6838f12a235c432b80610da2080432dc5eb0d5d0bbe1018221044656046b441a79c62366c0d387672b820e341c782a3065607ec31282ef0252088c6be4129808604a2177c38f1c620e3419581fb0bc20a8c6cd95c11db23bf46b587390446102c21041a78ece57043ff838d101a0e3c38d878705460cac0fd8625034e3b646b582230816196a0d3d5c1008625f4094d321113e21e46b8934308224f7a075ce311b36383c0e4805f0252069c1d6804312fa4c8443b887f10f2227442a88d5268625142088981132a140c6b98d8327be19643b4876b0e3a250c3598d59060638c4ae0837f1a9e1a646e88e4705820b2c33e8e8f1d8e1fd419b88ad055a0aa407582ee9b070e341c78625065207ea6b9c4112b820e341c78d730c4a189c1008eab00a2559a6b9c4110e36356eade93de928b017c707804312fa4c8443c93430e3657041c6838f12a235f403082a3040217842f585ed128a356c3688d6786f21aba6adc6570cb21db42018eaa92fb010c1d681c907160e341c78203044607e40fd95811ae6254400d85eb1ace096c3818d63273a21dc46d89430cfe36524a2c2dd1c720b52424d5c11db2189c0ec86af10f21b449a18656825338c46cd81291dd657044a241299c62366c707805f025213bc4248955808656ba48fc8d711024e72424cd9b1c623bf430e87450842080c11195811ad5108671895c11b363b64313838d071e076443f887910aa4d0c32c86d10d5e17ac100805100c235ac01a8076825338c46cd8e0f00be108409489550a4f22040ec4421871a0e3c1018221044607ecac08d731ad2363c2f085ed1ad6359c16787491ab61f5c0738d8309fe4f02094c129034d0fb630e87490be61aba0d3cd9b1dd504a67188d9b1c1e017cae08043264221fc43e88d511760f1c1e281291e2e1a6472381a71ba20b241688df91d1e3b1c78683370b0616041b241a78c3a13e427f8f031e1a1c2c6c541299c62366c707804300be4c8443f88d5078a0f1c43b88db075a07241c6838f0c4e227c32c86d11c12042427c84ff1bde0c0c151812900a201541008d8f1b0617842f587d70d5d04a640e83eb07da1adc24a874d2a6e25f448f88fb0a4e069c0948473084221226f7c6d11c62366c02f838d071e37bc2f085eb0d5e0de416e82d30fae56947a14e099c62366c02f8e0f00864c8443f88d5078a0f1c42a887711b635646ee8e0905460b3c6c74e098da20e341c78e0900c208042f085eb0d5e0de41c6838f00c208042f68e3905aa37e4ae08e1f1ea938e61c5838d1c4b03e415e4e1f89e206dc406853527de3cf2704cd8f1bf2360c22382411b29380e3da8726987f0c1461f4e018d0a4b826fcc61d071a0e3c16787d70e9217b46f7c1fb040201841204da78c3a362e3eb87489b0f140ca17489f8086227c9904d5980aa01e24cbcd8f0eda35a234cc2612bc6369c2258f0087cf1c2c07d851127d10a8e117958080bf0a8cae0805f1db23bcc6fe8ef70c4e0f9c6b5840b044600d46ac932087cf570476c86272b0208bc1018e651d521b543b681d92996195a02fc2a300be57347ad83e71c3e010c34c8d8b2b0208bc1018ebf26421db444fc8792686564234cc0430806189c38181cf075a015411195e52ba6236c4a183c7078a0fac27e84f708de107c7b88f4b1e52150cadd43e79eb6383c381838b071a0e3c1f38203044607e40fd9581113e006c2f5867504b6358a02fc3ad0546570402f8f0f1c363ddc75180432b4a35cc7a3820309ee4c8443f88d5078e265c20284011b6e361c06c8f3880bf0eb4ae0805f1c023a3c78981c9008656946b98f0304061c0427b932110ee21fc43e88d512ba26544c1872712a21a644a1405f880637e4ad28d730406017c70f8f4b008613dc6e0d4e72641017e6b982032b4a100c31383ad07160e341c783e71c121c0427b8e03040217ac2f682bd004603e412d8dc11bde01040e6867500be0f1a701c403075a0e2c1c6838f00a2006c00e8061057a357c2f9899504b623346f781cd2bb935ce1c5838d071e07e40fd801d2b9d0f9e02181c90806189c1d69321271221fc43c88d526860f1c1e295910cb2)) (q (ReplayFast.packedGroup 6 0x4e720f3c88f0bae076443b934d113a079a447c2a9111e228c43e81d6916b00fc19b80e7049622449a688a310ee0ab4443c5d7273922160f882991136221a3d7d3f1079118c61029320854f4cec43c41ed8a864ff20f3c2a9054e1774006824a8303383c03c81811dd607b416d8ecd008618549ce887f10ca21dc4408e991bba0eb427780e7021a05d47aa8745113a0e3c1c485091e7a1c1415682ab066e0d7c1ad8e4d03ce2fe22edc147046a05220f6ceeb1c1e01e42ed82d91b5e09743188dcb03da3712318c25d1d32010c02f8eb305c2081c073805f03de017c6bb8e4c8bb7383c775818109de01e42ed8d9f0c62364a2edce0f1dd6060403c82630bb518965b987728bb7097430a8043075a13bc02f81cb036e203416685db1b9637146f48ded0cea1c0c9ce887710fe250c46a86250c660f246e884550892375c6e9809308ee10dca8b83f68bb7185402184ef1b423a620c0c1811dd5091644e887683df091443b93210bae174c155888503dd0916450889d0bb506061228e0f00f236bc0c087af09fe37723d7c1811bba3d5428187af0c2a010c45a932110ee4d347b3819100be072c3ed8e7504e625ec4ca959d1e3922d602f8205040e3a1c1668e6083db1854021805f059a098c9ce8dcd1bd2371c43b82e1040e19d4139934d114207b4124439f83820e7a3d7c25d1c99060612e804300be060471e8dc517ca097471e80e70c2a010c1ac805f04c64e7472c887710fe21f444e890b10ca23544ae810d0792112422f8e491ca61ebc6b88e5a8f5f1c0c15582ad0e4e1c9417082eb29721ebc3ba8979116906060c08e9897cb082c9b9418197ca0604318c0e70c2a010cad4462d81ce4db20c0c61500860eb41ac805f03960e2c1bf838f1a8e37b43818263273a37a46e3887f10fa220433a827311aa257443a8be706ee0f2439386310c5a0cec19e8ae708be1ebc4a3818097cb362c5f28615008635a248fc91f0791362e6c5861500863a4c6e98da181ce56a26c5cd8b17cb098c752805f071a0e3c740827317ca0b341708ebe9b1718540218d8b1b96366c43b887f121623541e4845f1bc606443ed85a70a72150c6ec8d6b81e635aa6cdc6151b1f010c9ce4d8b8c2a010c166939d10ee21fc48588d50792117c6b88d8a8e3b18e438e4d8b80be0e341c78e9f1d720b845f282731cf535c60c887db0b4e14e42a18f3d01d23a646b5c7050999091676682451b5d353e22486730d45079e02f81cb07160e3c0f481e710ea20fc338808504b509167078079048a3baa123c2e10621091616982db1d32010c30a939d10f64edc43b889d269a353c1228dc52bc635c44cb8dd31bd219c42f185f31b8e112435195970f5a379c3c08748848b0cdc6b58247048a177400682ac9ad735ac02f4d4f808618549ce8877113a4d3402f80e71a9e0cdc15685dd048e35de1398e749a9f010c30a939d10f64edc72695e31ae2265c33885e30be63d846bb87ad0e921e0473a8f1d1a9e3d6a6bbc6a308923c726b5c2731b8d35a69ce844910fe23541e44d5b87422dce464897e914b0ab44528874929b1a4c133471d88ee0fda2edc1ef0bb60aaa32bc8d5270901e603c8e0e852f22840f8407980f21854775423d87924ee435041ed801207b203cc23d1bba017c32b82071dd6010c03c95a5264221fc43e886510aa257414b8daf0e3a25344cac4f91e792536210805f0086081cac9442181ca108238ed5a50a061c749c98d768e3b140cad2894d0dfe1c943b3871d27263d1a4a6c50307160e344ca471d81b2140c1c588110ffe0e34041810b0cda039499782bd0bda19aa32bceeb047a1c746ee8eb32b4a0b0c0218f671e7a195c99040eb8c2e03aa38ec05f040a371c02f82050e3a3a1c1618e608e3b017c10280432b4a4e74738865789f603a49b6429780a601ca14ac4fb0e024ec211ec07900be38e42f982c1058a08f46d18ea9040e076443d889b132e3904762805f1cca09cc1c98294847b0b0402f8043047a25c44409321040a081c730423d9b5e0b141608e390bca17cc2f680f90592569414e81d5047a195c4a68767132e0a5c7268ecd0ece010c2fc85e50bda017c0e5893310ee4d3473a82730e3a25ec75e8ead0cd6024c03e471d80be0e3c1c4839304e604845f942978086017c7bd871d1dae396c103932110f6226c33286d11d0e0e4c1398296932f0e2c1c782a4929b569416486571c721bfc3928f668caf3d9c27b8f3c847b010c16282c11c72179437f85ed059256944cb9321047a21f44578657129a2dcc27b8ec906260e4c7384b738086265c990887d115e3b5c18983931d0d25363ff880d0e4a3dec3c4894c8caf0b0471c86ff053a1c7432b8724932f017c10382091ad108f63b382c5058238e42f286ff0bda0b24ad2894d00be07841c58f471ef63b5411e84f70e4e265c090835d16e5253602f81e11299265e1c481211709253611b866a8caf0b04ad2829d0e3a13dc7574079ab4a017c1058657008625341648e390dfe0b040ee887f10fa21e442a895d2686362c6ad899700a6104403c4d5b80be18a43248d6b1ab5265e6bb8d8f132e365627b87249b1736b46df8d8b1b4135ae2068d6a9b1713dc6b9c76d0e4935ae06c8f32929b37744a686569a9f1124acb4995857a0394085494d8086017c10581dd2b4a3cf443f886501d213e4085465780be) (q (ReplayFast.packedGroup 6 0x50ac785472989fa3daa28dcf6b007a181c2da85b709fa391c469895d1daa146c6918d270aca1ca276ac4fd0c0e16e42db80fb09da1bfc3924e1f809e50b26c7cd8f1bc24cdc7ac8e1f100a3b5476b8ed89d8f16d42db856d1d8d3b666f48f409daf13c43504ed5889e37a404f88050b6a06cc2db8ee90a761a8467b85770af233ec590837d03313b26a2286e09c3f37a404f8f1b1e463b8423084f11c3e3cb42da81b30b6e33a467585650ace33bc7648b1c9c3f37a478d8f231dc213c423088050ffa16d42db869319d233ac2b2856719de387c58e4ec98fb20662763c57919ed363e6c78de09d8b182499f4ec18a7635aa75fc7b71a9d363e288851909de3d7c6c78dff1c3238347038607007a391c75ec53b119a242c6b582c91bf5363e7af84ef0a323bbc01d86091b1e391c7ac4d8f8c12363a75cd33d07853abe2db85bb26b13ab63b7897912913aae2da85b70fae1692754d5a70b6a06cc2db93371bcd3a963ed859e9d47016c31983ea8eeb50343ba4e93900a1ff42da85b70b3e16840c887e09d1f139c9fa85e52b8d3a362868de89d1355946ac4e818b7216ec6e74ded8b6a16dc6f64e7b8fae16d42db85170b3d39b630f943e9cd7112c1e44e658a1e37626c7d4a71b1d351e6a388d69cc316d42db859e8d2316dc2dd809b0d2210f272dc7db0b4539664bc87749ca716e42db8dd69c931c541e44e4788c20f22720c7e5059a1f7a71ec125032d38c60de861f2b164d9c06d4e1f86fa1f92704c3a10dc71b8c4624dfda95a1ef26fcc41108163bbc78583f907ee37be00885e1267137b63eb859e9bb316e42db8dd89bd31c2c9fa4de7832616826ecc0fb09cd375e1dd938e9ba716dc2dd8dd18d0a10d26e7c06307f1373640c87c09b971ea40b38354847b19cc306823c9b8b531c8244dbf86664d226d6c1d104712cae0369466962f0dac9f64b0f96562c5c5874da390621e326d0c05b03e125f6044844f12f9367e31c83fa9b171d9c33546a18972157c3504d7182e24dfa4cac79d0aa91a862aa853b089e33a2292c53b19d111fe0b8937527390f2e34284388767072449f42998d2210ea017c04d0092013c01780130022188430f83cb0c360ecc23f84fb05324032254c45d0da61a8214cc011002600bc23f84fb20fa0044009802f08fe13ec8998011002600bc23f829909f64c4a14cc011002600bc23f84fb2622088c300932110ee21fc43d88db10ba241c44d84fb0bc6149421c846f1b4612a42f18995241a1b5414c82711ad309a4137836704b514966c992ea88ff42fc7cd85e30c021784811847f1ad2149484390b1044610e4990846f10ee21fc46d89071b4642ac23b84a9217114962f186010bc2420c29290ac911705742ae4525887610e4111932110ee236c2378da30a72242c380888b099e14941fe90a69117088c990887711b611bc6d1800d214e088c990887f10ba222c23b90b29ad3432c84290af0e02088c2ef843b087221dc43f853908de236c48588551b4642a41fe84770a4a42dc2678413001601da23fc47f2181192e41093c68bbf088cae5447f9ad2420a1d9c5e50bc618042f0802f002a004c00883b3097235c423f85df0c964094809902703921c04ae8887710fa4d3446d890b12ba495480d8d9f204219cc4a18627203e0ff42928d8b2032368480a93c926f60cd415e4da18bca00541a1937b0579367e21d84390a7211bc2648da30a4a0ff480f464b8c9643026c5c2230e0203ccaef95ca8c97178c30085e12106362c111932110ee236c32590b91ad242c421c847708de368c8554d6984464c844b2c87f10ba364a325c223264221ec9db887703920ecc3808965215a19cc22889430d42192c65049658e02088c99088771216236c21d84390a7211bc26684c9001614941fe8965214d177e2f186011f3e3e347d08f7f0e0250f443b887f10fa242c42e895d0e4e1c9492a87ad0f621db47c98f9d1f220afc7c78d6b0a7210ec2d38f9702d6022422880aa88ff178c30085e1005e004c008847f1b3e3ebc38080e9076607246d08f8b1ad2132c26685250a720ff421d8f831f0a189c339853b0bbe3e244ae93710e4e4dfc3d6936a9b43402c38080e9287a21dc43f887d121621944ae84cd26fe1c9c98b853902d61eb42d390069b3f1c0407485e30c02367c6d08223264221dc43f887d1216219442e895d099a4dfc393853902d605cc3d6843b0b4e4c2c6c992e49b43178c2f08da09b47189c205805507d536869c988611216368214ac29502e225bc432937e9b431c0407484cb099a149429c83fd087644c488d911708a2102c6504d9f8e0203a48198223264221dc43f887d121621944ae84cd26fe1c9c29c816b0f5a15cc2d3907688ff41f4989900d0c0200bc6c5913304464c8443f885d1b2611fc97d4d9381121144053447f805e088c300932110fe215443b85e50bc211fc20592eb132b265496c447f921603a4111802f002a004425c807700a6015496c83fb07fa11dc23e847f0a4a4dec8c784cb04021c14a4482bd2455362e22e84131941259620589649ae342fc98880e90c0200bc380930f225e07246b4893f099a21fc43e853910ca25749bf8727262e05ac3d685a7261135a60e48915110224fa6a3c86702152fe63a187e097cb1d8ca9c49958bc6178423b83fb003610e2447c37127c5091607982ad048a) (ReplayFast.packedGroup 6 0x40ba949c1af01b5386601b841100a63a9470c8076a457018c1fd4f47806a3d1a4a8c60f12a109163828244a36f0a14a7e4ee98c1a4df26b9c6051ae53afe3068ebe9ccb021c732460b80823ba223fc03b08fd0a5630582948953180c254423d889208f2865c03f26e543160e19550a1730c5ca9450b1904a5232857d5812689247e30a891e9cd700f473543e58c0e0f926b8c0391ae1391e01e8e469a9f18346a750ab817e5342854c36d2975421e0aa94a2a033185480c4ec78b063b1a842c04d2b3d41261af9558a04f0dbca70502583825302810c1c3297925ee41691dc839b07344bd48cb904e232a288c5112b0d407e06393c2a03716dc998501980860f1280ac1d103a6404e8db827323293ffe0d780de9fdf3fbc7f98a4106b627227f9c35d06c226b27f7ca3514ca0d7c4d74fe3880e445a7f0c61509fe247a7cfcfc70432089c7d94f9d8a8610ea7cbc7632a213e4e31a86371025091e10382469f23186cac54f8f8b263e3a176c74f05d93e3e2688f8d82ba15627c5c80910061c6435f4f898bde179c3324f858ca619344fa4f839f06103c20492969f073fc42008fe69eff18f41fd4f7b902220242dc813b0a6a3dde03381be9ea7089411595469ea313f428190c49e973ddc7a58f5308163d427a5cf771e963f8c2038fea9eef3dec7a98f771ea13dee7a58fe09eef3d4c20992929eeb0c6419581fa9ea33d449564f53881e3d4a7b8c62903e13d4e208840525993d46209840925353d2e7a58fff08063fba7a5c40d08023fca7a3c2092aca01ca7a2c05f041208146b24f43a7e64c6c0ff4f238b76031c0df492f925e243a78bcf1708be112493a4f17a4ca113492f4f138b5a16c469b4f0f8d8a17fa786c80326a12a6e4138a9a9e0702642a5843a923f010c48f4f0190521e1277fc99b2ab63bf62db95069def12d406f4ee38e7e1e2a762c1c302f93a4e0e1817e9d1f0704a614e8d903e54da72ec44308e2338a6ccc5b90b6e3d642838e8e9b233cbc3488e5c963f1c0c15543e5880650e20b7cd23075e06cc2db85bb0c9236447468d991b663d040b7803902120cbc0ca8f5902e62c7c7498f210d2210dc6e98e51010a3d940e6846501562c8458d83e510ad3a4e29d844f16412c7e2da85b90b6e2c7c599856316693666aba8d919a460ebc39485b70b7619247548eef0c0e36440b78de11b323b8c7498db31c263d947a08e9d0392010c3828ec5128623341e284491db34d647904ec58ce219cc7628f209d2736441648de09bd31c2c2764d919dde00cc6918ea90c0e01041e388cf2686364439486591c26087473c4d918da216d42dd8e790db212dc79a4d7b807e4dd4990493f839224fc9d1897a806700cc6bd8eef0a063daa6bdcd7b09de3b626bdc03309f23bba019cd231af613bc2f293f50c423bdc30f8e9329de00ca6bdc4ef07a613bc69185b90b6e37a47c080332b8e139a019c0331af613ec1978d90806704240198e130816356630482231ab2210443c93909def3bdc7ba84fb1e893bde28084f51ea537a62778ef71bd23d642808f6a9def3d6427a8f409de7194c3924ee989f239aa773cbd9092e2ef275ed58d2641253e0c685a0914b07244528943000a253a731c22f27ed386645088509b83010c6e04d999bc205bc7af85b71dc6398c7068d992b724cdc73d8e071bfe3864303844709e23af41e0452589e2111c2924e639cc6378499b8eee9cc7398c7af86091bc23b8c0b785b7008636cc99095b910fe23541e283c71cf63b9c2788f589dcf3d142238f1a9dc714446ec4e639bc23d7c10e8221059e398a76bc61f26cd2516304821d12893b162db85bb012610f2754c4031ddd3a160e686032ba939960bb80aa9cc314246f447298c52189c691451b84e622120c7c7010e4905be0b78dd302de1a4404f826882df3d7c2da85b702de3784709860900763b147428ee310fe217428d87291e5a063c2d088050ffa022473087e102d602ac7548e64831f16d42db818e8e533d7c0e4860900763b8c3948f208a3721fc46a876b0a2a145c28d4e8582de37847098ec500763d7c30481c91cde3a14a1e872988a219cc044876b1dae13bc28a85170e513b1601d8f5f0c123b9c46b88811d893b9e736876b1cf6146a771c03b12513a8e2388ea29dbb2274154418f831e1682394c3b110ee21fc46a8e6b1dd23bfc394870112853b5e2da85b710fe21ec42e93b701561a8c76ac16b0f5a168a752c62900a6085c0f84e6588963bea6c7c6071b1d396e0c785b50b6e145c72d4d8f878a2eae2068f348ed7142c6ec46a1838a209c1d089592849146e7778f211ed63d0427b8e6a865f16d42db85131d4a3aa20b7cde11b1e3d6428d8f2102de39943fe880b0f0a113c2db8f410a7633e20b7cf591b1e146c790844f1cca3d7c2db8e2d0d423dac3b58f410a763b5c0b78bab065e171a5d5c5b70b76337c24b8ca4865f250446485b702de0c0c08d8143164236040bb839d18f20cbc76a8baa82df05bc08d8b209daf16d42db8cf68d433dac4028f4109e61a82716cf6b0eda3ada693d50908e50f9626383e5107d1ca62dc85bb0c52189c716942b1db9146e777880b1b1e1ff43c28f591ebe181c01e87291c8e235c4408f6b0a361db475b8d271c26082c0ee4d279ebe348c0a18d811a4e3b561148e789a4f0154201860705dd348e2dc85bb1c66))))) (q (q (q (ReplayFast.packedGroup 6 0x211ab0bc0692c2d4c3e26a8532a18f431c36c86d7261d54f640182672a7a52fa59cc57d0ac62ce28ddd1bb04e6465ab1dd28524c610447ee54bf8d16096a7fdcf23096d3e0e7c194bf1ff5546e7fd92a908224bda120c8030ff60de4a8d826717f21f840e995db0e6609040108f0eac731864aed56378172036ab19c63d07ed58c628484eaaa370de4a8d868b04cd58b61bc87332425514eae89452ac53291c527849114950aee0ea85ff05765262b0fc043047931d63868c74ac33074c134551b8d9e58a4b16423faa3608faaf8d61f18d908feb1880c72c3258cc05880b7047e204440795f101ea56bcaed8f890bd24ccc016814b046201bab0fd61f19a558c6b1b812f2c6158de11f9629048158d696e92a925e2149497a5633a92606d4b18c329029558be654829117f508fe1949575029606d409780e12c2e1bac11f562d8c7e08ea0c1c1c30305586631e961907ed58ae30b95daac532044401880f0ff63e4caed85e30d9d589e24b849314d52ab654b8aad092229eab12c5870ae633daaf5c5ef2bd509064088803101e1fec12056179022200c40787fb2c2d588e34484388f8307043e05621818e12dab0fc29118050906120823b063a585a047c08f011a06fa033c06707f558763298b8cac370c5cab34ba78afa2e9ab0cc0c708fa03829d8d22b2761585e9f98200abfb4cccafe802cac2b18d431f823eaa274f6c0704c83aa26170a63ad5cf0a41319e6418c6718ea125c6324c83990631ec2488c6cac27296c5258493149d4cae995957aac23049c18053798ace054c9bc560f86ea4ebab06c30305f54cee2be817a86d30da415b933aac170c0c11b55518e661c623bad5510e9a1dd2b04d123040a4642b03c63d2755580e24b83d92c06171ab02c6350cd1580ea8994a0ac03007c1fd412b817e125c0955575810604c418e814aaacf55d41149566abff038ca7a8f4aabfb04440a255fb83a208daae3c3172b8d57e610d8fbeabef17b42f986ceabbf16cc84387972bbd511e3a29446abeb06d407055f3836a037aaf8c329029957be19595ed8e721e22af5c5f50d9d579e0ad8369055e0d4a3efc7450fbd57960e881d505f5577e4918990a9ff41241af815129fd5776463886d2839576e31a8664908b00d442285de9e1f1b2478755d98e361482aead5d10bfd11b636a846c8f83160c40e87210d3a0d843e094ad0739574e299852f02760feaae8c3bb076e14baae7c1d507761c5c2ff55cd862e5242ae5c32d0f11571e1599490ab83183c9905575aaea559aaddc1d303a24c5aab3c803101e1fecab390af111b223410e8205233156de26993ce9f3f3e7c1128fc6ab3f2064acf55af86520902acfc57b0b7d3a4e74985c0aa2b14d4a8a852eab3b544c8555597a32209cc8d94ce5ab2e127424b8ce4ab2f32b42498cb8ab274bdc95484032595564684394d92155561e2ae81ad0a6d52a605f812b825652a2a3fd47f02f92d2e5a58b4909222d1a633c493093a319aa79d4f32af552a61ec87512951559e7d7821d2011493e10e82051f8548fe927923f080648daab2d5652acd55d610d912eaacf449c1029194aacb087410890d6aab308a4107821b21b916062c083bf08d951ae2ca946aaaa3207c2e35547827a0c02a9cd4f31b993a4e9968e92aa6f12dc06f54c38946530aa54d4a908e954a62b4841d25494e3e0af938f06a54dd62bf836126e9511e2ce87e2917b126440e864d0db622f4a235515826e13aaa88d11104363faaa84c1ad0601513e2ad855502c24fa2465c827289e232aa83c3d929fb1d3429454e19046171a9e9c49b27154abe9e992aea9871934a6154d1892e4e2aa65c4991905531e25885d0a987208c96685c6a98304040df5249a4924164827844920a152fe9658405255152f60b3815f09d54e269c49320a97704f417f54b980864c82a55c8a12bb50a5e14b8876917b22f44b354a38e86188a094c04302514e269c488769b4318cc6d0548d838252261b0898890b3248c46040a9807602a442c9320a8cf054ca809514a88b402c95c840525ad50e624785d097f3200c3fd8bf8830715fc810932d030550b61fd80cd050550ae9fa806d0d9a3dfaa06cb8d060e2d9a89ac227041a4372890c06903fd3f8e8918fe3225d40de889903708964482056c0ad2242444c2239134a7eb01b40fe53e39f4608447d94c85990a125c64a4ee79dce2e7a17ac06905e94f7e7d7820f21b14cfe029933e8fbf200c3fd87dea647544c2e352afa0124c8c7f350b78daa4aba85ad0b72169432636684b6a18f4bdc36a92f8a147428c7a890c8a16f1b6436b90c6a16b42dc36a90b49cb30e7472c88c2a7871fec404878ca74704c40a5488da25e084486c41f1911a07c217ac2f503fd44a689486d7274544a689b86d922514ec60a08534a75711f403683faa7471b5489342fd858e0bf29cdd4bf11ed4e4e7d7910d080a445a46ec529123223729c8d4ab0b8d4e3e07e81bea71707149b95389a69a07329bec1b501b54dd6a12895911954dce41394c911951f7e2cb87dea6db03fc276511d9e46031436740ad815a443c2269108815b112422f911c815302b400180a8a67f00dc99f534b82ce15729a2c0631b3d4cfe03b938b13014cee0ad8352a66311f425b496192f2258298bc0c505054b3649d89630db54a6e94d910908a240b294dc4630892) (ReplayFast.packedGroup 6 0x3141e58f7f1932594436795ff005a4fcc9d587e30e723eac42296a7299659bc7d68b0f06b633527d5d5f122923eac93f53ab8fae16842ae80fb020a0b6a9d1d5f529e2038479180668bfb1fecb2f85fc9e8f014c7a35149968e2dfc1488b9e9f5b2e4c5cf8495172921167e690ed24123eb48a488448bfb200c3fd87e30b36163434082412ade035425886ad04c202c49d596c32b764c5c2fe8317274517f636588111006203c3fd81ff1e8617f400e93d9056e05a2b61c0b1016e2044401880f0ff657acb2886cf26664fcc0a3806f01ea52629d5c63d27565aee98b86cead573f6487f820922cd2fe636083b71efe007c5fc48839022200c40788092852220ab54c9d913b62fe640187fb0fc22fe439986beace70d6cb5d566f98a24c7462754cba996329aa06d40d17bd508ea11849d09462a62a11ca95093e2b0a8cac9e513e227544d2942313a13eb68ca8faca7a72dfc5cf8b9527a62e72af7ca7d14fe4f62932cba116fe2e7c5ca8b9d10420714b544cd599aa3eac5868ca9195631940e0864f24c933566368cd519a62c5432796aa9f573eacaf791952c73124c65a56158b2e173aaf7cfab094246527ddc7391e013ee64f884a313e93dee1fb8f7f2c2a4eec2a38f7a9a03194c3288d009f573eb4af78fb904163eac21f8fa89f733eec21f8fb8a32b465410b822321ad46568938209232957be7f5843f1ff157b60f1917ea9830754a6053bb9efe585400e84eaa697010428193baa293015402991488e2f1c5cb374241abda200c3fd82410d7a1b04361956d06f2599405880b904ce1f843f292e103a6096c3a296730b420a061dd934a8483200c3fd95ed06f21f8439c824104ce0a04add9693076a0edc36386cd2cca4b841019639047603642e88aad2b26565a8fcd21923ea485c90291fd0da639728f9d1f523d2100c90b4c4d888611548f24241848257b41bc9665189a036464c51e3a3e6478c8f6840123f147ce8f391f308064822120c7fb101257bcaf68240a67f48648fe933f089247a2b5fc8030ff61f845fc96be9c83200c3fd8e40ad8359ac9ad56bf8e663c3ab53d6a72d7e31ec2518c64ad7f128424f8c6caccf070cb3356abad561b8e41286e328bd5af62b38ce8ad7705441cf5233a47e103420392329907320c85556b99022203cb15c0ff09cd5856404863d2ba658caa65d31d19a5321664284a329954cfe877914f23d23f3c30a933eaaa3200c4049550abdb58543618083065256bc3fd88092bda58aab5bc82507415ad682391e923fa43bc22581298c2a04a2b59c49b193d1b8641286e0ad63481492592792b260e4c52356158d565852a23c37b10061feca2356afa42a47a48fe8525241d478e203840d23c558563fd86811012020c19496150d9e031c07095af2bda03aaa64d4c911c95ab68e692170eda486ab55cce1263a329ab54c49b28913b2676485c0ad4f31f4637849d19295a963f182cf033525660e288270b8e2564a2b52758ff6202439c8786a4cb209436e896928b903760da80dca4bf4994229844124bd499693a843f24c95a8e12780b104d15a86b50835d06c22beab50cc6306b62cf2b4fc1050a415a76126815b06da0d52a30c56f28c151fe3ca815128fd0ade1bc824d056e5052b4dc09f04c951fea3f87bead3303642e85697849a0d9c13356958d965a4c3999676aceb0de440187fb0fc21f94b498745077659d238cc3791006202401696770e660ae416d80fb0e315a4e1bc969190061fec3f0966b0e664f62b1cc8030ff658acb1c87e09173408445c8340ad1f545c2d2564382c2590a442c63311095716ae282dc89af135c2d4524588964912aead5b72ba95a363fd85d10b9a1634b46409d835a06d404e9332ad1b1a2423c8434ad171c842bb93cca8c3206c1ae908728c255eab44c6ab2cc95a1e0e98264ad0b016c0f95683824a066aa6fc8b329bd5a0634e957aa6574cac1a04d258b0e15c42c18d24acff200c3fd85972c9959f634086aeacf70d9c1aa5679838a171ab3bc6812c2f1ab42ff54c1a98200b2a1bc811101e585ca1b8200aceb15742d05673900658b4355966b0d7d59c6999814a8eeb207c3ba566f820a13aaae2c3672b8959b63a783071cb159ae1bc8bf8a6b72044401880f0ff620241bc82670fc2074c3998f0f0d171a2c9ad43f387e601bab13c4ed0a41565e95492f92b2e112496e5597a5524be4891860d025146ce1598718927f448cacb91b325ba42cc49f92fa821f0ddc0874aad955a589c536849d150d561e40188092b0d59a606994c12931599e0a88e92989b09bc05880d3189959961bc826eacc700ecae05661a482495c2019238acbf1f5c2e6488580b62212a79c57f29e5597630e86aea983204440780fd2981596e1bb826ea97f094c04e54199022203ca5f96572831596606384b101bd595e04b94bea7234e4420b5655808600fc8505653959229841488a1a847f020c11f56518be217dc3674c4d84ce31340e9807ca71f20841ce4c99876e5922626c8111006203c133938f297d2c165828c4d06be3262b27c8030ff61644b26c7450fc5592e82d92732c5f112c9314af786ba2bda93fd62f18c91b5693f86d524f9590eb21855cac930ee4af59647818e121ab22c81f1042325272cc8211cb1590e2ad84d90b515906061806eac7f200c12e8353297d58f602a8847806a)) (q (ReplayFast.packedGroup 6 0x346424b8ce2849b0a041bc8811101e1fec0a18141049a17442e680d701b21f5c2c69265837e433e13282db012e0d2c15bc10102d109361208281062e01ec0a1807f0d9e1a4c181824110060a043fd880f215e548c4048fbb049a559c637424d86f2200c358926513b627649d58c052d2a0adc867824caa7b4aa4a95c46120e1539e0318f7ea323448c8c8820b25ed506683892dd08964aa28a4c43f23a531be87792170416453a602d149283230141468c6ea8330a3c1498bee99fb338468c8cfc98130a34604526f880210349374d1999c212742488d18a777187cac5520980c23ed2887c5710afa34825f3c0990aa205a2573cbe717e60d6c5735031abe65064132502fa06210fc817503982c659ea7a1d17d221e082c95e4c47a096082c81c46a18d42477a60ac28d052630525e8d0ed2412082c8a646a1a1d2082c8a2468bad4e1a84a65428185021a2cb328b678dd2038a345c2810ff60de45b3967f294e311cafb96512bd63d0c34593ba977f0c1c5b04b69977e2da45e894a916a91a2e31f96770d153d0e1408b67294e311caf596512bee0de4b3f82410ff60c5c7a193bb8b9a16349dd94e6a9eb070437054e7a6fa036c0a396410182539a623c4b1273130ae61583050616311a5b3c28110222d9aa73c111023a00b2a53c0c501b53d0e4088803101e1fec9498f428d17200c3fd83790fc21cccb358241200a3ed460d80690d15437692b821122cd40161bc9004983718fc0fd468b9022203c3fd88092bca0bfc787863f0d1609b2126c24d2cf52fd65fa828d0526306a764c8231d912c3e89690dd04464c224e9c9d3161d3fee5bf8ba1060e2d725b3c0e325264df47fd4a1994322e2a5a0cb5b16820a445b346e18dc25ada966c823259a17127a5cf4b171951765bf8a9b17394f8e5d88b81060e2d7a9e9d37d02954d6e1bd88030ff65a9299fd37d028d325e370945c9857325c1848c2aa4ff2e2c5b2830717b5493e0e281c315a534ae32986511a554806b598ca88dc325a437051b38116575a86ecfc11f62082c80750cfaa560b6a1bac37527d53f6e02d93ca9d27074c1334e1984e638624ebd3330289274eaac924f27c5269e4e989f3134e3a4c4eb4fc3969a2e141488bc69f67366c30a804329cd3a4e0e1835b1d253e9e147829314093e8e07484f927813e866cd94a72031210e16e82f305b501d601a807510864e72115c803101218fc0ff8fb523664f6210bc21704563ecc7d182151f4d08ae1158221040e3f0a115cfa11fb5085e10b822b0426087c86e5005ab765a4210bd005219e085c8805005844608248b44fed8c1a181c89b4fe58c12183c30a92c09f6b18fc0fe4fa184163ed27ccc6ad2cd5386610b8e189f2b3f947ca8f9909ee3e827f2cfe50a0613e48024fe59fda13ec7f24fd38b22589a7d2d1e92436140c8494bf99fa608847d245fd8e021c9a140c2410bfa0a047d58bf8a3f313dc11e4fab8c6a200c1bc966b2426335639c866a97f317f41408635048259ac33448839f9e453c3efc20921dd1b1e8fa91e9080a3f3a140c5fd0482200c3fd82810d7a1b0c37b84b50d8e0de4b3580b924261f945fc93670e8a168495796a904ce3e7c15282c302ce2c5a363c2810bfa1b0c120880306f259acb168bf926ce220c9578b0f2d510a062fe82812cd6548c12088030ff64d9c66a87df06f21f8439992af1f561b1c36595bb2bde17fc7e6c9db0526291a7d5c5fd19aa1f7c40187fb0482548c140966b139a4d9c95791491022203c9ad93f311193dee167814699ab17f4a78956f0172335436386cd2b764b84b3a4cd58bfa59ac64c84e12ca249fc64c966b0c7a4d6a270c6c926b50a062fe8cd50bfa3eac40187fb06f202e43f087e50e8a138425b85a10d9a1b1423c826703a60a9414096be89c3200c3fd85fd06f21f8439c87330fca02c4b358fab1ef60904258858d2c461384add96952bde29dc5368a6b13b62a0420e864f240113862fe8fab10061fec05884b12c4659ac7bd8811101e57ac9ad93f3161e4cfa15cc5ff07fa00b415c84e12aa13eae2fe8fab1f9a02c4b1191f8a4ff326405885fd2cd60de4afa94f11022200c40787fb26b654f49f9964129313f362fe8fad8d9a1b2464c96c09f5717f41db863d1f563dfc00f966b2d264d6a7d5c63d076e17f436696c09ef717f47d587df23ea3f3c20592168fbf200c3fd83b70c7a11f425b8f7f0fbe007c1bc96930fca57dc7bd4fab9f9a17f466ad66b26cd17f635585fc992b2e542498b9c8bfb090436783790bf92c3e7e79217042e453a367c6350c2e19a22fec5fd0d9e12dc23e86ad26ce2c3ca91824119a92fd664a828f17e93d2e5bc835b15b928665ec829116a127364e68a1914be0a3c5034a1985260a3450c49cd93ee273414889d699ab1b3495791492c363e7a587d2af23ea3f3c877921700aa21163048223108d1b3e2fe86810482548c04f88111006203c3fd94f119aa1d14a23964f0fc656e42af86ad04c2555c9b3927f1f5a3d2c9e986cf27e63eac42296a7299659bc4139673161d4f4e06280e0a7572dfc56a8b6f06b64f4a93fc0c701c13f3693f8fcd241210448f3527fa4fe10342098fcaa4ff3f4c20791ec99ab53c42fe94f504c202dc05880b92aae33527d6c63d28565aea66ad5f529e21a04349952304822044401880f0ff61ac40708f230186) (q (ReplayFast.packedGroup 6 0x33f638584e499c717c4b0040678bda019a64ed1d123b6439a64cd1eb08223f4263fcbc90c9a2f1a091c1af0172064c08781232ac131c602783ce98771a3421a4bd1854a099a5b4c09f04d52c160f19144959b2084540c1c52991286640187f70df127ee330865f0f3105be0b78f5e93ef20cc2e849cd904a52141cd49678c2a13e4074959492c318e433441a3883a1adc40b869d0ade1e4c36d896711c623ec2a081a308e522f65668add05222b4a3b7c35d15a105ce0b9817721191d0ea2a904a8e330edc82f46cf95a62e441af8b6c8d175a8458246359046206464e44e197aa2f742b98ada86eb2fd450c42b98a063eca140ccd718da0d8458a422b8ca21b7a113c22b06f2089c137422b8ff6200c1bc82270fc21d143f282410c6a0a0403f8f991022034c7d680b9016203642e885a1045632642709651049b4ccc77f422b848209341138c3b06ea0de431a92751f321fec40187e10e8a0a041e98fad01b208ac2e8880f215e0ae461a951919c50ae6919924b239a223468c422b84820de431a822705023eb47cc83b729ce40142704227849a09041bc863524ea0a0403f80711f3201ec1ba87fb0d62202434986ab26720ae424780d901ae11f4a6d87190b9a12c48ee968d0fae1634b5c86cf04564824a3a8c3523e6089c61a8b690d161db445e422b9f324ce436783792d0e18d493a86b104564f643a191f30ede089e11388bda50a4c0483c92e726224adc1c9844b09ee31da3b7c9e313d627dc45e89fa8e874f643a196ad15011b3e1bc86350d9e0de4b4386351f3208acb308743239908ae7cc85f92aa208aca60824f05051d0e9ec8fcd2bdd1c661bc828105720364b43807b08fa3e6403f93390d561a4c12682410c6a49d41ba86b1101212dc86486cd28ea1b3c61a91f3139a1c64365c1192aba064a345d40d16d22d0440e864d0e9e1b6c4b0876e85731a9c355828100fe0de412682b92be64474b4385ef18fd0ae63fd85d11f320a0403f93390d4e1aac349824d04820de431a927500f60dd4358880901a6098405c80b10d160ae4365920928ea30d48f18719911a50aa15cc63524ea1ac440483b70c7a31c415c94c1050651d416a9415186a1d14a118bd1232250aa345cf99050201fc99c86ab04820de431a824d06ea1a2c91986cb2c9248243a18c0505aa1f5c7c246cb81621fec2e88f99050201fc99c824d04820de431a807b06ea5464add86cb0e322ab4b58468b84c20a0406987fb0ba201fc355824106f218d403d8811076e18f463883fd05064d1c34587fb0ba21aac140807f00f609341ba8241180a33f2919d23f246648ec2009242a857503450c924f29862d565aa8291171d0a5601c8294a073094c81c4fed8c2a3fb29fac82d2c294f8e40e9644a7571aeca50535b8eba571a1b4c7a306d14cc63ce946aa4cb1d6cadb52518ec652ea818c64527e9349e2d98d2699ab01eca714743850201ec0ea966900fe0de481880df056a5582367d1cd2cc2301231ac8030ff618d436787430fc131feaf980df02920444ab04c3b90061fec4049491026242e40a482c90fc1309e9f18c3b184e31fa61dc305061630ea613c309184d1d0e3a18cd4a23b20447ff911d01bd3fee8a9820721e530d67fd8c3506120c2c6124c718c7e50aa61acc35060a31c2864c6e90c7e4324a39523dabe6560a23ec47d1efd1b3e37386cea3b7082c8a15199a332088410a90d8a33344bc1039198a39f0a4c1488b48a2ab45ec103910ca0bf18f42ff4595a0be165422a845d0886417282cd05922aa115422e904ea2ab414c2319236a0b3494491e845720b13eae95a907708964b927c2d1cb239e3e1422991c69f0b474487391431f0a471a720c46108a6414a126c2810482093472083791f563eec37b4fad81b21bda720c6ab0499269e229844123c9093614082411006203c3fd824d1c82548c1bc966b0fc23eec3a28141062e42bc7d687fb1f761744b028fbb0abe2044407826704de074c04f80d3017206fc2d0814f02ce3bfc5569191134d433e8f49205080247d2837c20b22a941962a381689f77036413748899112230a7c2c20b025116562ca844508ae4a9a2cad065087e41ba23cc4f91f65093614082410ff61b3ca9183790d5a562c12686cd018e531c23c80b90b2a050c03d940727c24cc4b4391f3139a538a2cac47901724d6c2ca87d7288e1fec12694c7018e1b3435682812b160de4a918809048230140a1807b2a6a501c9f093312d0e536ca7184e7213229c25e8cbd1232934665cf8b9d09422e4a67ec2410d9e3ffc058871913b229a453c8a7d09422f4223cc2410502093436687fb298e1b2406386ad2b160de4a9186cf102211e40a181411e4633f406c93312d0e47cc4e68f0f1dfe1ccc8674cfd850201ec03f868b9932548c4048fbb04823ffc05887192846481497b8f852ca511e612686cd0d5a0a04ac583792a46090460281430d16036423c91e923b6424c82391fd02e2112c586468b849a204414081411e4601ec03f86cd0482548c60292090d921b3c64c82411ffe485c8a790ef0162082c4ec8718849b1ab4140958b2a460904367830329ce0934a2c80b9096e4d6ca3c855f096e338c602868b2409093614094e70d5a562c1bc82410d9e204440787fb049a338c2e885cd01ae03643eb858d028605049324ce3896e564c670ccfd19c2) (ReplayFast.packedGroup 6 0x24160f68413121238421e0c6d3081a1154a5d8e1083db0f040f6802f26ce36c20f6c3c103da00bcac541ed878200bc1e881ed07823d8c7b4893112d613bc6bf8f571c22141c2ef89051e7d25ae1e0946f1ec524c62af845b126251ba4aac5011bbd24c6498851e92a71a142ff49318b5e16c44c049059b525942481c45b1b750f060f68eed1ec63da41e0845708a636c430289051e3e24c43428f572b5a382c4818e72926318142d985ad09ee3d24b288043121a37d448086d909590f067b489051e3e1a144988043007a18142d985ad1bea365c36c84a51202233c1e08d5d09ee56b470549319ed218142d985ad078a233c48089550949241630285b30b5a10fc482826112620f1446688cf269e240447f84a50db238ea498c43f0b6616bc2d68003008610a46fa88e70db2240425249058c0a10fc6d8803d094e4e541e248ff8b6616bc045867f085d07b6017840d08263bb40eed58b1afd00be7b481ed0c3e23fc7b1861b1eba1b4c209802f03ba3cfc27785071eae11646f5893112090776a778d7e805f18040178701079e13bc708965112a624544858515110225ac0ee8dde92a7254c7ab41dd807e07724a9c4590b11242636985b30b5a1294adb890891ff07b44a986011b0a39dc3698e11043a23fc2d985ad0959361630f8f629af316cc2d695f69303328c2688ca492a707b430d8f5c920f163c2e549038b6616b436c821d095a23fe48181d883db07b477643e98b6616bc2d686d9094a23fc483934f12a6109c2ec894483db3da41f481ed130135d62298f729ac316cc2d684550da612924c0c98108a63d5a6aed019078213f470b49819de63844a5d89558db239da0f6ce111ed23bcc4c08d5d087e18040218f490bca178c4aa85031b6207b46ea4d5d8c02010c4c1cdb90789260677984572be1129e2d985af2c2d0fa67b48ef30bca0fa47ae86171302233446b8d85269e22042538d8d1ac21154b0d8043130635d46bc85431b860ecc6ae44a7919e240430085b30b5a00dc7a48dc908aa129a6eacdd52b5a376a6dcc8d71102366a4c0c6011e2a00dc4c08f49274a36e278acd8d1ac2010c9d24d8591a624c478a8d8d1b0a115427e8dea9e2b3c5427e8f569e2b180478a845528d53c5630080371e9237269f88db92be10fa67b48ef307d1370e28593fc87d30fa422a8dc3119a40647084dc39216370c27b96509b870fa422a934f2c3617943008dc303da0f046e488d283db13bc27e8f571e7e07b478f4dc9926237ac7ab8f3f1e3e142c0f64dc387d211542d985ad1b92370c9c288cf1202129436b8df49bd716bc2d696489b930fa422a94bb0dae406446b8881076637221f4c60127e2010c7a48db92032233446b934f1102236c7ae86171e9a0fa478a83b31bd53c566ab85e90bce16cc2d785ab008e03ec016808508523cac04c8095270d0fa62d985b100a2018c1f48f149b73114c6dc4f4989ee3d229f8d6331c3936e622b843f1b713d261e393f12ca136e62f196530c2e36e47b78f272b5a3d22b29cf731b763cacad68f4caca316bc2d88701099158ce30b8e20a8d716cc2d684a728d60f02779d633125f3bb43d8c40d1eb9077677981dc8b1316bc2d8870109e6162449784c88b1316bc2d687b109e61622b27c093005958ceb198eecac8b024401656338c2e17a42f385e50c0216ac20784012c5a59146bf8f091aa238449a280630086260c79f963307924e1427784fd1bbe4ff47ab804701f6151c01680cb270d58ce0318d510bd2179c2d588cd11ae4d3c440961b1e3e120c1d98ddf008e03ec0168099270d260e2d785b109ee1c04b198982ac931ec42c456458c2e3d8ab19d3f1099158b622a8f62ac4f02340499350ac3716cc2d78673084d585e0448428920b16cc2d689050955585607d802cac0318e4ad5866b2bff1d5c9e755f79952327c6538837274d57c62d985ad203251ac2534903920621eaa5dc5b30b5a52ea155c705055557be19b827327b957ae2a384eb09ce1d6ca6d55e589e2247aaebc07b029518c630a8630ab8f00c403b55b79102177a76ec8230b89079e10382e103ae079c43b85dd1db9232e0e288caa9371a94a4d429981360a62ac7c1331dfe03829b1c4b3018a4d8c322c06d0c8955e6330865f0bfd4c6e98d8200aacf4184833840320f1191632283fa98df223463755598ebe14d2aabc5eb0bc619aaaa8d5550cd554d607f8520aa33184cac7470f8e261c3c40954e38eb6204c3898536a993187c99c54bba03251ac25254a1994233741ec8ce6a90b18ec0ff546b92062342a2ac7090e0e204a75bc23128253ace69c835d18b909fe05f827e993b3adc75981be8f1f510441b84b50f1e3272a23c6170cc950ae41281c509465322968c7550ea617fa93ac6a72c2d496e929925b09ee48e2921c32d065219b291fc32128e948ce41b86faa42310cc2465209804a10ea8eec0c727c11cae3958f00a3b7017c707820b1eb5447603583fca1e71d5c29a4ffb851a0d841cf44e389c6157264ec0c51ded10467e79217082247a210acc9d1ff6088410a90cc939b1adc4e650e798fe2e5a864c3f72c6642963208812a0bf3e4c332504b96560a243669632850b0a1401680c900c20a22802d211212e487c4c390f29f9b081410c91689bd3148c6f4851c833704640cd4f99a14a4b4427f92949f0b17e42fd95790059)))) (q (q (ReplayFast.packedGroup 6 0x16bc2d6848f0ba22af2296c62107990fa61dc802f1ec6187434284d287830ee430e8952851713bc01785ab0b5a123c1f4935109160ee421883f10a5a0f340ee83c11ec61ec42ff940303a20a2c66e8e431c56339c50a82731ccd339e2e789f71b4d33762d6848f077e174453c47b1a8aa1c2c67343c187d214b40ee84550f610776247848b07e24d4421883b9005e16ac2d68cdd078217fc0ee8ce78e0e06dc2994cdd87721c2c2a185ff0b9e2a523d8c4ef1b7514b6017862108133bb4017861d1ec6186424784550f6235e43698f5c87d300bc2d6848f0d8214b420486210c3a18641f485430902173c7058cd3194e32dc6ba8ef8996f1154657c6d31de91026017848f0a5a1c2c40495d10d8a1b2420485fe87d300bc3108619009e0fa477688e78f62239cb0d8f271c0a1b4ca5d48e7a69e233447389011ac2406470e43e9809e00bc30c861d0c423cac77c8f791c4210341f48e82809f00bc30e8621009e3cac21f8ef88a5b20244848533090234ba204c48f0ba21b042d684ac878316b424785d1152907763d0881326a21d6c21885fe805f1024247802f0ba1013e22184551dbd00be24783c108123474017882d106e20cc0ee8f690b66013c2968cb71eba382c9a28db48a5b32bc684849f19b9013e24783c1081234746c6402f891e00bc1e0804f0ff257444aa8409106e20cc29649558bda17c41f88e108a5b1994296404f881200bc2d985b1009e25543fd8833106e20b46868d3d1a76375467a4955a8721022027c409091e17447b48ce70e42255420483c1005e16cc2d8882d1a1e12240278d1299cf123c20483c10b6616c46738d1d1a05339e20483c1091e339c68ec58b0b95339e2048955091e00bc2d88ce70ba220dc4168d1d1a3e375634e84892b423d8a4aac409091e55ba027c4ef07aa013c4aa8f570a86377c27d8f3e9aff05840164d139dda13dc27e8f3f0a863d5a66fc8292b95102601785b30b5a337c6598d131c16562c78484091afd137626e8dda9a2737546894ddb8eb6574a6eac1dd1bd5344e2d685b319be32cc01783fb2456375266fc3c1005e16b42478cdf0776376c26e8d1314f23c3c70883f11c6b17fc2188db89c233c3c242848b086206d4aac85fe9a27337c1e08ddb09a200bc68983cd1c173bb42008f089a27337c1e08ddb09ba13441dd802f0b5a0fc47058431079a17fc6898a949c17376c66f83c109a200bc1e6852d091e376c66f852b005e3bb42078d7f1b721fec36096052bb608d43c44df58c7256ac6da4ddb8b6216b466381dd1bb5337e0ee85b10b5a337c6638ddb92d6376c6f5c6391eb9376e01783fd2b56375600893391b6b3bb42078d7e9a5f06b40da8f0d0ab9344e55983bf1dd9337e0998cde9a0b58b47764cdf8a5a123c48483f1005e14cc1e0880119a21d5c406866b19be020ca784cdf8b5606fa668c1af09061572484c5310a5e06d4404848a87833da401783c11212334409085212b16337a678c5af0b5a16cc68886c12bb63d7266fcf69005e0f0448485af0b5a334409085210b6634442479367273133462d785ad1a423cfc27b84fb1dda26046ef4909921233162d885af287220dc6978cf1093e3312484c3c112124f3a53ad4af0739242624787f90ba1139ea74839c89a748242ff43c18782242468283bb03ba00bc2d985af0b62123c27387fb106620dc4168cdf198a32c453a8ccd19a23294269848909161a741f886650bfe1a147bc4cdf805e16cc2d7848f0a5a199431c848b19be127c689452d83ba3d72273d43912110f062478f69121234142d585d10ff61ffc419882d0b9603fc1e085a709ce13ac244848b0be614b499381be9a0b123c2e8883719710f062d985af0782341265cc5b30b5e32e46da80c7196136d62d985af093e031c66f4cb98b6616bc0638d12921316cc2d785ad1a22031c48485af0b5a16c46968db50a5616cc68883f119962af41dd802f1ed2123c9a88cf7093e34fc65c85ff0d0a58b477693671b93562c0714dbb879a3bb265cc5af0b5a33dc66585b11a5a16ac26987131b7634841e68d41077e20c465c4dbb8b5e16b42d88d2d09a634842d587211a863544415870e921316bc2d685b31a22077401786c10d9a34fc60b8f5d2bb6242464982911ced36d62d685af199616cc688848f1b7636d42454dbb8b5a16bc2d980c71a2136e606393509b6b1b044864da98f3a15726cbc485090e200ca7d45578aaa155c40195029b1b00bc1e64d8982ce527a65ccd4d10250f062d985af078132de65b872119711e96ac384848f431e843d285fe9b0b1a747b94d5d8c2613cc3da85fc9aab395471a82731cf9345e78884011de93456063848a921316b42d785b31a22123c06383310cd258144844981809e0f524b5c5b30b6216b46798d0b198e127c80f8d34926316ac31c86411aaa204a496cccb121b33dc24f8d3e921318e42454905813210ea29bc809090214da2c4c40f1b1112b6a118a78895718dc3ad85fe878334543908d1683db116422e83d5009a36d20eecf6903da0f042558eed03ba3d5c22c85891e7d0776255802f095a104c0ee44ad83da1b4c0178f690b6616b479f943f1bbe13ecb28890d120212b2255c1ed078200bc77684ab08b211747ab8db10a0e3e02255cf6903da0f0477686d3005e16cc2d689051afe0f4c27785071eae37ac49689010955) (ReplayFast.packedGroup 6 0x694245855703ba50e40f6802f0b5616b429b8ab309a2144c48484ad14f24e346da80832c01155e1dd83b9076e1e9229bcf0f12aa38443d085ff08624d440dd8cf51025122e0ee81a5287207b401785af0b5616b42478abf1a422af4284851312120fc4665892f09063c3c2ff848b100220343ab905f26ca0f046dc448b8a6606d40db93510d1a204a0eec1a5287200bc2d785ab0b5a123c0ee8abd0a6e122c1f8848119961ec41e08cdc890700bc310848289170694017848f09161c2c484448b891e16bca1c85ad03ba2afc55e81a503da34842ab8f0f091606d429b802f1212556428683c111fe33da2abc02f0b5e16b43108619094e332a29bd43903ba16bc0f685ad1a4200bc39a943903ba155c2d685af157a2afc78785368aaf16bc2d6804f19ed14de2478db883bb0694a1c81ed005e16b424781dd0aae365c1dd870b09a20fc45598cbd1b7200bc362871911ce120e30c892e83bb031c21881a5287200bc2d6848f0dfe077440088030e121e7424181d303a22a542568ac7288228549f089c10b0e3552241c3b9005e16b42ff83c10c421864657848283bb16ac01781a50a6e123c37f8431077250e40f685ad0e661cc42ff862103ba23fc6754731a87207b42d680170bd21cc2399c5ab005e069429b848f0dfe50e40f685ad0c3a0f0400b873195664ce40ee45378e1615640d681b10a6e51520eec1a5287200bc2d585ad09a215640d681b10a6e5154409875703ba187430c88ff090724bc65341dd834a123c37f8431077250e42d685ff03ba29e447f892f1b6a020ca0b41a5a87207b401785af0b5616c42d6848f1a5a2ae455b8d1b034a1ccc69c87310f3a1d047879505086217fc241848b0c8224c46638813081a570c6a644838b5a16c4a1c8ab9156e07b468d802f0e6634e43a087310b5e34b424781a50f3a3c3ca82848312d50a2e2d685b1051633ca399c1a503da50e42d685b11a3616bc6968733166a05740928377032d1cce01781a503da50e42d685b10b5e34b4399862d0b6216b44748ed28c5b0b1c16882cd0b6216b468d873f1a6e0dcc648862d11d3161c679462d9bca3aec70b8ea1061655dc01f862c834b07b4a1c85ad0b62346c2d78d2d005e16442c98d39166a0694399c35906c20d7c6488c5d02ce1ea41a982c307490696017943903da16b42d88d1b0b5e34b42c885930e661cd459a8cf31a72144c2af8ab70e361fc40d281a10fde123c3de898d10da05fc22b845d088a407c9c68ef91dbe18e41e04733a87216c42d68cf306d334d4145c49f198d095665b8f6283db123c2e882550ece0a2c277802f0b5e16c42d6848f1a5a07b41b48733166a23a43a486210c3a23fc67948e98e121c2c7c647338b6216b469c84ef0b5616146a987330d82515467387488e6716c42d68d391a6a33cc1f68d8486d30a2c0f682550ece13bc01787331b4e16a42d685b10b560da41f686c106ee51546a583891d663242399c28b0b6216b40f68d39005e123c3998619274e34d41f38cf28e670a2c2d885ad19e600bc27781ed04aa1d9c3a4855f0b520f342d785ad0b620a2c696802f0e161c24445870703da34e412a876709de243c47486c11a6a0f9e34e8f6283db0a2c277802f091e07b41f387331b7216c42d6802f0fae13bc0f68ab715725afa399c28b091e00bc27781ed07ce1f5c39986210c32528a399c5af0b5a16c41458d2d0862123c01784ef03da0f9c67987d7156e2ae439996bf0bfe14b42d785ad0b6234b42478caf0c8234521f3c5af0b5a16c4696879d09de345c67983e7166a160c7698d1f2ac6240a68fced30b5e16b42d88d2d0f3a13bc274855106a6240e62e835b2a4632421f3c15d20360f9c0cb41ed8b5e16b42d88d2d0f3a00bc24787db0fb2345c67988ff0c4250ec0f689031ee5345ea27870b0aad310e0b387a906a50cce19983a484ab50e42d8828b0b5a095459a8f13005e1ce41968d390b0a310c68b8361074a324268bc28b28723c4c2d685b104aa2cd401787391a72161462184ef0b523b4a621c5b10b5a00bc39c8d390e361fc40d281a10fde0d6416387bd280226344c78c4310da23240bf8d1706e6324268bc09f03421fbc2d885ad073a0c145e680c729250956a1c85ad051616c47898ab7157200bc39c873d0e5e0c9c7878c9104aa0ddc76742558b6216b455b8ab90b5e34b41ac8eb31b96095496888629a27382c6fa892e9a1318e4ad54ce78c3a1864379458999ce162477a428b818e0a2a5b9c3a116e61dc267cc02f1eae114c22d8eed1b621884a1d4cf5900214ac6684ce7881a104c6b649538bd217ec3a448ff91fe254a657c5ab11fe243c409854912a73bc422a8f72921f353422a8d5691ff114c22c8ef891d300bc2d594550e92204c30c85491ede3bc47b98e170da6103422a94ba91cf18841ea80170bfd1bfe36483f10915129e68b840d080e3b6a1f4c49f19f10a2e01785b30b5e16c42d6848f05160fa440486c10d9a239c37f870d0e1624242998481035a17446658d3f093e3c7c79f8e9b01e6133c48788e911fe10a42538e4f010a58fc6d848e79012574436284ef005e545424088e70c420f5400b871891cf1b0401785af12a63c3c30e8619009e3d8c49788e7195e33321f4c28b005e16ac247935109161ec41f883e9091e174434985af0b5a123c6658cdd99ee127c9b28d3e92a7)) (q (ReplayFast.packedGroup 6 0x4c423a0d23924a613e484d440988124a5a333c5f10bd2199a39dc0b928da55b4b2d87330e5a01fc06f87318e625582399c5f70bd21aba398cfff021d1cb62fa85e70d5d1c66999955d037d1c261fc83fd091217ac21d47079f2e40c492846ffa9ba064a316c6bf0de9174e02f838b071a2b440f18aee8b5711dc9a24589807205c40554559acc600ec4b24557a1824ae427c93028aa71aeca544537a4ea1f82286c73919bd137618281e3228505ce0b9901702ea40fa256cb1d19de15fc67544a783963f6a0f8c27303e1122e3098ebd0bf9120e40787fd29921bd2240c4a11db910c640c953888134b6427b92ce83e3021c0f843e982c2041a1f3c20f0fbd07c61f385d50ba607c412443e7a6420a5c43b85d9269a092214bc29726410da62a9854d0a390a2e2bf81c32799095639d872d0bfd066605c819883bb1afc37d41a183864c62065c12327c1013e31c83f6805f013c01780cb0a2614b2027c04f0b6616bc0ee81a11961032e24785cb01950686204848f019600bc0d085ed04a9068624780cb120e0a2c9d0804f005e1fc42d981a10fde16c41b483e719022ca468e8d0f1a061c6c2c2836113ee34349ad8557060e30f21f3c04f09b90da624780cb04aa00ba145c82d0b1a173a12ac5d10b9627dc3e7858b0e9106a60b28d7e81bb0114b2740cb8b5a16cc0278cb303ba06a42d6804f0b66032c2d88d0b0b5e3444017848f09a2144cac5936701ba5194a87951683bb013c6da892f268a382a04ac095087106a6296802e834b54043de40cb805e186431085e1009e16cc2d68cb3094e48ac2c4404f805e123c065861d0c321bdc0658483005e186430e8621009e16b46698255194d032e0d287f901965744247804f035207743fd85ad12aa0a2c1b4848f034a1fe406595d10352255402781dd0ff61fdc01781a10b5a20c441c82ed09a23e3ca7c9517090206b421894030ab217fc28981d5158a296453c8a2f125e0d5c7f986492cd90da624781a50ff2032cae881a912aa013c0ee87fb0fee00bc2d6836910560bb456384d10bfe10c42404369891e06943fc80cb2ba206a44aa804f03ba1fec2d6828b895a38d2065c0cb0b62013c2d681dd034a00bc679828b06d20bb6418882b0e910a2e2d885ad009e06941458d351056069402785b10b5a33cc17681a90fee00bc1f3815d1f1a04942868197032a098c47f43e7805e069402785b10b5a33cc176828b1a6a34e441c8c9109de2cd42c383610c5a3b4a176c5b1009e16b401785131a26331a065c04f0b6216b4017861d0c423414679404f83520694416883303ba00bc2d8804f019607b42c587490906328a0f6c48f0b95032e0d4848f1a3a069441688371066077401787490c4200bc1f68d04809f06a40d2882d106e20cc0ee802f091e34743a483ed0906013c66c8cab07ce336a027c0cb005e07740d2882d1066123c0d487f91a3a1d24241883b0e361fc40d087ef0b964f3c2af858f0a86013c5868c65195a0d842ab40cb805e06944168833091e06a43fc8d1d12a657443ff85ab060604cc2e5879b279e052426f854700ba032c9a341a983ba06943fc848f03520c0c0f6848b198907b62d685af034a06a42d88d2d06061fe40178133279e14440a441a98b5e16b41f48ccb07d207b40d285af0b5a14dc0d48d43105e20ac64987071a7d06a60f686ff12fe23244ba88a707d206943fb85af034206a42d6870919260bb49c74709834a16bc2d68839121914de0f686ff07d20694017871b0fe216bc0d487ef0b5a243441588391a8614dc64946ff805e1c6c3f987ef0ee514de3fb897512ee229c4b687bb05db0d641b0835d166e317c94795e7053a0bb462243e9998a069441b85af07d233340d2882d106e07b43b381dd005e123c24187490a6e382c49783f10cc914de28985ca87d3069441d81ed005e16bc1f48c6b0dfe186429b4707805e1c6c3f981a10fde1b4c36b8b728dff06940f687670b5e123c1f4883b18d620dc65c86ff0cca14da1f4c48f034a20ec416883703da1d9c3fd802f0e361fcc2d781a10fde120c24f864d0ee225fc4648cb918f21bfc9a883a10cca568436b8f7883db07740d2848f0e0e0fa40f64707834a16bc2d68d41106224b21f4c30307d21fe4245c1330b9605246e193ce87d316bc2d885ad1a5a20cc69841ed83da069401785af0b5a35043bf8eb483db06942d78833106e35141f48cce83bb0694245883b105a20cc0f6802f0e1a1fe438d87f10b5e06843f785b1091e07746998c8f1a62172c2af87070aae0c0c183949118811c1e2d785b106b20d841ae8b33251e316a2abc7bd295a4e3a29bc02f0e361fcc0d087ef1eba1dcc36c8d5a891716b40f685af091e06943fd802f0e1616c469685f3018e4d4455187f9091e57cc29941ed805e1c2c0d287fb0fee123c24081ed091633e429b81a50fee00bc38581ed0ab206b43fc85b10b5a14cc6794537891e07b42e5448b8e6a00ba240c48519a24d420f6c1a50ff6123c68a81a5005e077438585ed0ffe1fec3fb85ab091e33449a8854b223a06fa0eec1a5005e1c2c3fc93ce834b00bc24781ed287206940ee848b0e161c1c24085371a5e14ca29bc02f0bca16bc2d585ad1a42332c289872d0f6224bc3248cf0890300bc245870b034a16ac24787b109022422245c02f0916120ca1c81ed0b5a1d1c65e448b891e) (q (ReplayFast.packedGroup 6 0x144c16d416d811205dc22780aa81f70ec40268ecd053a03bc775805f0396183c3b4939d1eaa21fc440885d01f63d9c16d870310ea18a4ad88f5a81f7183c0778eeb2b4e36bc04484510b121b946ee404d9c1e017c0d881b7037601341658c9d040e0b841688f670c2603bc77581d910ee228444e8b1f001603cc0f98f3d0c52143c7ad9589029501360268daf1bba383c01f80ef1dd6017c0b680491afa014c10481d710ee07347b0860f01f5073602f825f1c9a07c473a416d81de3baca64804d1b5e383c6ee803f1ec250f4307887701f709a402f838b071e57840ef8f1d1ece0ec4339808903d501367078ddd007e03bc775805f037609740268e4d04c639d47b0820504e6570433a8877269a22840e682491b423c7400480851e0e3dc49ab8f5b1f220382077ce0f01f63d840b6804301de07a474c82d11bba039c12f8e4d00be06dc0dd81b11cea081413981ef05c20aa61668c9c82db03bc70781e91d32010c30a80fb1ec20e2c1c78ecd055205b49ce887f10ba216c125d39d10ee22749a68087066e092c12293c90bba3cf478e82ad0e1614242a180e509d50aa670781e91d323b3407d8f6101de010c1de805f036e06ec0d88daf03020984726833703ce0b3c64e416d9eaa383c07780430c2a201c0d88461273a57947f0887f1e7a377442e85111cca156caf18e4c81df383c0f48e990086185407d8f611aa2017c1c5837f071e0e247b3870308421c7476682d5126621dc43e934d113a257445d83ad0f5a1c8c0778e4d2bc21aac78e8e7508960ca43dd40ef8e060cdc15493d527ba0ab41b2836305d20bac33c867d04f603bc0b6864a875b010c499887f11aa21dc9a681e91d32185402f85591cd63c74af183ad1c991566021893310fe217407d8f6107160e3c2ac885b9c9a5784343825b1e3a021422580a68ab313bc30a8043126621fc46a85591eaa217443b934d03d23a64043833727923c74052893126d51c760f48e991ece010c30a80fb1ec2017c0db81bb0362097c726939d10ee227438e85031bba0b2c64e82e1040e2c7c73a800b03e11c7607d8f610c2a3d9c0f48e9900864e7443f88d50ab23d543ee88650e06247ca8c8e6b08ae3c7479986850d3256f41658ddd01ce042a34cc6170dde1aba2acc4fd1c8d108670780fb1ec236bc21082631d99108607d8f6104c239340f48e990e06010c30a8933066e21dc43e8245269a257479e93c91e3a1a14adc95ad1262380c7aa43adabde39d20f4d5a51e7a07a47b3870109ee0ef403c804301f63d843ff880d075a38e416085ed0f12247ca8c84572b7a03ac79943adab4a3cf40f48f67130e37720f4d5a51e7a0ef403c86150e360b246ee842109f20b1c23f8ecc81f70ef407d8f6703d23a64ad280790592383c79e84631bba13e448f42ef84e63a920f4c2ef03d2027c1de818101f63d9c34982d104cd07a61778e4d1b5e383c043803d08c607a2177c0fb1ece18341de838b03620e3caf08f1d08920bbc7668559075a1a646d7871d03251a661c7838b2bc23c7404f8e0f03021da434c45598086383a1d6c2ef1d9a0e3c1c595e11e3a112407d8f670c1a0eb42ac8daf0e3b383c372c0890ce650f4372887710fe4d3c42e842d015614e41af8511048a3cf22acc38f0716578478e84490ce603ec7b3860d00be07841528e0f0bd6178c9ce8e7510f608149db89512b321b4436b8f5b0cca19a479987810a17036411b43ad85de3b341c7838b2bc23c741de8ddd01ce0eb404f8180875b11243398daf011205c4055885710b6217c9a7937112b610b40868d4f1d7e14e427787ad0b4e3d52177c0fb1ece077e12e8daf071e0e2caf08f1d00be06dc0dd81b1059a383c64e82070ab103ee1c5838f1c1e010c0ef8ecd01f63934af0825d1e3a36bc224808903d356d4a1e40fb83be3b34707804301f6140c6ee84f71e7a569474c860d00be19d49ce8877269a22740f48b1f001a35dc12441e980be06dc0dd81b105c20b2c64e41df9c1e010c07d84f71e7a569474c87030e36183434983ad00be072c403838b0ffe0e3c1ac87b303be1f8443b887b113a4edc6a78f1d2bc6393433a83370552250c0f48bec81f70e2c1c780fb1c9a578478e844912a907ae44e81cb0e06039c4a1883f03d62c7a07dc60d00be06dc406850b01f614cc4aa846308aa11246d78f331e3a03646be8e7500a6083c1778e19080a3d6c38e8f068a17142c23189548a170ef40c040fb81f62554231844908be36bc78e8f550a86142cad685f309d5255648f8e0e926313dc27e8f3d0a863d52497d06708024182496c5b929a5243e2f685e50cd522de1a08151117222dc247886d01be243604f90c491cf12cc37e44738e220af20cfc5e50d5d055620e879702aa421c4738927033e23e423949098a463e7429045138a2652d2244c0932ade1222023c0472c29241e33984430d45240e02f8d5f041e37ca47fc81b02a615cc1cf48e98ac61074473c5c529d61502199c8350665229e41c83a49067205cb4047f390724d22154c703066e0aa23f8ca4b149200b2155c0f305551fbe3f7910b22311fbe22284572211137614684dc8fbf499c930840724b91ef63de904f20a610fc82847bd8f7a48dc22292348f7b115c92247bb8f762e045f8828f18f91eee8e78c09175d1ec639996188f4b574429981bf01f655823b9c6070c22) (ReplayFast.packedGroup 6 0x9a403f813302862dcc0c08eeb08c6112c79447378afe070c9eb434986921eaa0e5cb4f065a2f3c1ff854f01ae123c8188e8100c601c41eb83b700fe07341938b41180a2bd40e58dcf114a12c43a887bb06ea525448e891911c224d4498959f15c61cdc7e141cbabfe04cc0e5814896e7074c7408b73037d2f3e32087572b552dce7408063076e213c04b95ab005a03fcaff45378a6e44d486e4b4fa06231ba59ac55b16671564594c44b0a872ca41028542965340f410e902887ff018c2a784b3268a0ffc1968da2963f4d1c4098163277924c61df84148a9f153c19389308a9f20c457e854f0df52bf636094e68a9f20c47408639268a56ac063936507421d5caff80df2b72153c00a938095f727944ee857513e124c674080631262037c063934507fe0fec7bf85e10bd62bea251c375180a125c64284a3181e0a347734afb83761eec04a958b0b2a1abc4148f010f86204a498c9f706ea301481887bb093a2bf449885e912c24642498cafd13ee0dd460287bb093a02e405880d3008a018c74083b729324ccc58f95ab15f624c42ba864a963f40c431c956495fb2c7c4fb8375180a1eec24e80b90162034c02280631d020edc57a88bd15fa5264999857d0c7a2becad54b1f93ee0dd460287bb093a02e405880d3008a018c74083b70bd617dcad5949926662bec49885750afa192c56c4afd8f76301424e85bd15ea3a0403183b7008a034c05880b929324ccc45e857d15f6373c6dc8aa3002a3bf257dd5ff1262137c07f85a11e6d2bd64fa89cb05222752577c2bd05a52b8e5ab8be105222e42340c353034d144e34086831025116e289953d08b64182568c04500460094046465b8bc2196a15dc2fb05fe0aecaf94ab9a7b217fc34393548e17168c7d5910f16762cba176c61d0e160bb2521c2cb04c925de3e187c70a4525d63e687d10a4525ae340868728b522a6165826e826f04dc2dc80ff11521742046c063076e00b406e808c92cb443489584f921052556983845525e524c63ab930e8c073f947f691130c06444236cc9310db242da498d2ad0dae4b0245dc111029122a63fc85328e4703fc39180de8dab478436a48a5979e2d3c1488b8690b71354290480785222d323dad07509ee41f21ffc6410eae0ffa3b4c457007a0f12391c1d300c60edc02296448e3b1c74108821d21bd1c7689b820523391b96a1887268d3f248c454467d8eb20c02325cc1517e60a3c6444625aa6616a22e9d6430b49162604480a68ab7156c86982112221156e10e820522fd15662ac821d040a462a2acd11f042243522a5c6111b0d150e1089034812b031c04a408d811a4d4229bc21d1f99149e08a95348a2b10fc22492f88a1f49e421f927289f7143c27d451388a654aa288d133220a0b44841450f887e112c83844fba5ba115c835446d8ff2202437d44218d56099a1d8c6151b810eb606282888743031c36084b326a10dfe3ab853286cb12842be8ec8834712540d143638e9e252a14ac64d2c39092e098912083e31d8caa341efa9fe1a7a0f5c66125a107a62a48c3a830b152c0c285a083cf050c119941b284e19aa0efccef19fe2c9c2d4857925e907363ac923e83971e343c587ff0a2206a40df41778b0e52040b6869310d2537c133417586b6517a0b6c15106be05fa086c57328cd004e009804528f503ee1df85750b8624e449b88df11e211b420c40ef844657a2026c447089a4ae200ac05f036e06ec0d8804d1d32569479e80151eaa03bc76680fb1bba0b041648e0f193a3d9c1038d5d0c26149c4b840fb9c1e013474c95a51e7a00547aa84f501de3b340ba80e900be06dc0dd81b1007e04349b8886510fa25bc6ae8f6705863274103957681df06c40268e992b4a00547aa8f3d00be06dc0dd82c7058a0afc7078f671bba327430984f301f500560268e992b4a3cf402f81b7037606c400a8f6701de3b3416282bf1c1e377464e861309f603ee07482072b2903be00a8f67009a3a64ad28f3d01de3bac0bb8f610f6605b46ee8e0f0e0213ec07d417782ee03bc76b8eea82ef00547b3804d1d32569479e80ef1dd636bc0bb8f611cda377401c8d7126e221f44998e0e82ef00547b3804d1d32569479e80ef1dd60a546ee816d9c721794a1f4015809a3a640778eeb07160e3438682bd002a144a07dc613007e1c9cac6939c809b383c0268ecd053a03bc77580fb1c9a05b40bb8ddd05b600fcad38daf010e092c2ea88b482ef3b34726833701de3bac1da805f100e0e2c3ff8e6d0a2a3d841368f812706183c33a95a70bc217a430d85371ece3d6c8ed87030f6618a452188a482db05b47aa87ff0b9a013476680fb1c9a0cdc14e805f071606c41c6838f0712377416d82d3032e05d438d830315ea2bbc57d8ae30ba60bac0e2882704e60cac1d0862515f905b60778eeb266e05b401a8d7d009a0a740a182d482db3d543ff85cd009a3b3407d8e4d066e017c0db8807071606ec0d881e7193a0b3c7b387e30e0624cc30987b510fa318c4ae88bb0e4e15e41b240fb809a3b340778eeb00be0e2c1c795e11e3a03ec01f803b1bba36bc13082a51ec2178c73a860f040a076443d93b7287e3d543db936081f70e3c1c595e11e3a05b47b0867301f505b61c7838b2bc23c740268ecd053a03bc775805f04c21a1c6d7825b1cea004c10281d710fe21740b68f551cda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c1fd864103be338c0dd81af1d0204cc03f87a5064a05221c8d54d07220f4c5fa85cb0e764f3c2e884df09aa20b42d343d3980a194c2de84a325ed077e1ff903118de077a1c8cc9b051e2fda0efc06307f619046e78f7f19c6072c09b80131d0201c41eb83b706c6077c03f838902664f3c07f802d011e54da0efc38910764ebc2e681df0f96204a1b1cc05171a2d141f88b83052a12649cd93aa839704dc1ff80131d02018c03883d7076e2bf40e5848f01ae12cc25a936f19c6373c1fd81330c820d8c1358b8b168a2e3c5bf8b831702207c9d588f711e6237c49a89310b7e2e142b1951717110d8e2f6838910720e9c40981df0f9218b2135c3ff169d077e099807f10264d1c77f93bd163e212a0e5cafd026e0ffc81883b70dee1beca5987ff106e072c06383a101be024cadc824d148a296452489d5093a46420e5cafd07fe1bec4158837296604dc81883d70396319c8c841cb97162d145c88b7f1706125c9d588f3126a567c5c0413787fe072c09b8afd096a48ca09bc3ff206231bc1c881cb00c60edc57a81df096259642449499076e01fc99984b1018e018ca6387fb0ffe04dc77f870883bf0e443dd8af5180a072c7408063076e373c1fd8f7f0bc217ac320958b03be09ac357897b105a17343e388131dd60efc4038bc684d7035c9e785ed0266005407f8eff04d625ec275426b81b2035c9e785eb026601fc07f8eff005a10d458f85c91331077e2e887ff105a1abc0ef80df026e52620efc0d3012a16520e5c39103be0d8c3dd83ff002601c41eb8afd0df6123c25981cb038a209c1e9828d181609ac5fd43d3974a2d2499193aa86c7077c1c083ff00263a0403183d7076e0f4c57e86fb0dea123c06b84b319c6373c1fd81330bd6190420a8b1b087a2d445ed8bbb0d5620842d993ab0d762f7447a88fb124615445ea88631dfe2ddc1c6879506c62d922a8c41d0ade1e4c843897316ee547c56d443d826601fc1468c1d181a1aac3298551268e3bfca6e8435182e1694574841d0ae24bb220ac06307a62bf40ef83ff0df612cc1fd86411b9e04cc67186f501ae123c0098e8100e20f5c1db81c5104e1054146843d0aa24d1c77f8813029e1e441358bfd11d230022a8c05f0422081470d443d904e07143498c110d5630842bd85c5126e25b421e838b17d6153e1ae957a887b04cc9a38eff1026053c60c879111d110560318afd07fe1bec25983fb0c82373c0998ce300fe1bd4a6480d7091e3a041db8015268e3bfc409814f0f2210545ca88e917351056320881300c601c41eb83b70b8e24e449a88df11e624c420a93cf01fe00b458f812112ed10565da93ab16990f4e1c88375002a0f5c03880130722301424e83d307e2071441393910c9a171c49a88f316a64eac5de80c71272237c20a893710d6248448d807f1d02018c1db854f087a4d1c0df88a5024e53f221ec39115ea053c0d494dd02c62ce45eb843d1179153e1c88af500fe1c640169333049a22f40df8b3917ae053c0af843d96f23a3c3cb844b0a810fc65aa8bde87a7209c0e28293051a307c135c6532721077e1c883ff20621fe43fd87ff03be30141ba826b01b202c43dd849d07a60fc48c88af487e3034c06c935100fe3a041db808d049a03fc55185eb279e56aa1e9c0d31d02018c1db8ce31b9e1544a4c426b8722077c1ba81c5002620f4602881500fe3a04031807107ae0f4c24780d7096e11dc3dd83f107fa1784ac5826b0a9e171a135c5ed0ffe09ac0df9387025a25d44cc87cf1fa509ae427826b0f9a1f449cb426b93321f5413543f18722077c1e9807f0ffe004c41e80d70ff23a0403183b702664d1c1f885e90d5a14cc07f802d012e09a21f8c7ff07a6035c9a3813300fe077c0098391107a12dc1f887bb08ee123c1ba81c5180a1fe440a8e8100c601c41eb83b7087a1f4c35396872baa3bfca6e85270b8a153e49c88df082e24c43258c7e8a4f158c2be8575165910f6ac587ff01ae4d1c099807f2c32266477f94dd0f9e1f542d0826b012e149c01643d383be1fe403f8063076e037c06380c119c6373c1fd802d0bc217ac1c880df018e128c06095f30a66137c26a843d07a650643dd41df87fe153c0ef8ce309c3031c25980de83bf0ffc2a787ff00fe018c0ef86f701ae12cc6e783fb268e213c13441df8e62018c81883ff0a9e1bc406f80c707f617ac2f08dcf076e01fcab095f31ffe20ac3fb87f9012a562ca4b85d3123a0c0c29984d50e16077c5718b1b077e156c2708faa9637300c1468b9c95c72cec7d541df83962b8c67281de95c715dc9ba92f51636125c586470b8e16072c58e937519dd247603f83ff0a9e1bc406f80c71b9e3ffcaf987ff0ff23a043d281488e630ffc2a786f101be0edc03f87308a9f3eb406987ff0ff201fc7408063076e153c1d08ce31b9e04cc48cc08f0b5700b42a8c0ff279d153e06987ff0ff20edc04995b9049a17c4ad593470aa24f3a126c07f04990ffe00983b70cda18e49a2955715fa56ac33580c7074212cc2f4932f0ffe0ffcac78aa287ff031c06f41cb980e0a345d640138a9e035c06c83ff179e072c31c934512c216acad584b10bc6185c30c861b123255043dd8fbb04d226643c487f70ffe20a448e801302662dca48ec36d068e525c2d24919864e072c1ff89610c36185c2a786392b5616ac06c80d70f76) (ReplayFast.packedGroup 6 0x292c2c380fb140e11bc20e939f124e23e4b1490aa82ab292c0aa956d14bd201e1db83b90d8212bc2424155876e0ee40aa8555949e12c4b23415581f6281c34e86b9102e161c1da83b90776520c24a8a571b1228dc419898d131623ec4b193ab0db6291c20192b881f70ed41db83b9077612640aa80fb2a9a293c4d88a671076297c40b884b100e28dc3ca8a4b0e5a161c34e9483092a4cac52b87370486296c2aa945b148e162cac38a5114a60efc1ec929c900f212c07d81552a9a299c41d8a5f0932293c4d8802b0042009c00c83b9077636244038a56909720ec0aa80fb2a9a299c4d885e706be28dca45967d2d2d20ee0aa80fb2a9a26c43c78a5b2882090c533883b1172510c51b483baa9a1e3c24c9612900f520c3f8476386be22da07dd54d01f6201c07d8763018a1264368822728b60984a9b48078d56297a3b1c82d0b9a12645278a4b0832295c20e876281f705544d88499149e03ec4168a4b0832295c20e85710b1a1d8e2cb8a510d2f292c1da83b91076291a2c6c3b5076e0ee440385cf254a4b1c06c87631fed10662c687a48147267c1d583b5076e0ee41dd88070b2e16345288a57077e107494892a7254241741ee83db0d2e1a6c26084c3014602849e540fb8056008401380190fe2068c51b81551362296c0e18499149e0ed41dc83bb0afa124c52385c1126a24848438a570f4a1e742c8855d14a2106452f84b701f6027c2ca441982aa26c42be81c3034628dc24c8a4f0926170449a8921210e295c3d2859114a20de4113879d0b6e0e3c41594352426204c324871b26d21d2ca078a6281f70efc3688823096e53c48f3807101f5068e113948a82ab553406290a9146e0ee40d1933114ae05545258499149e02e4403855f210e249446f859d14a2166ca53807128f2123c52384b7077e20aca1a864908310556aa681a302aa516452d41558932553452781a30d56297c35b8a4b28f2123c411815483475534533884b0e5a55344318a5714ce212c52f8499149e0ed41db83b914961a7420e81a325924a9c2018a4690c75534533884b28f212642c784b69097553406290a9146e02e4a53807128f2123c24c8a4f07720eec3c78a4b14b6291c2bd959f127224d446f8921210e295c244888b0b262004528893107b25744529483b877e4a8a403c3b50772266452547e987720eec51c8d8914ed1f560b585a48f9f1d2c4a347cb876a0eec984930109e24ada2aac3b9077654342aa81af10064d523d2c3b9077626523cbc7950e6d1e36a3494d912e5055624c8a4f0776406c8138a57146e158c0aa4763880a291a2c7c58f09111cee1af957a8d9b1a743f844998d9a12622a8ca370f26362452b44a3804217bc10a878d0eb207fa24cc3b707720344246419baae6066c2518551091204640cc81af0e4612622a8c5c70aa21cc63ab95d08e470edc1dc86c1091915462a885f90bce0ed41dd87490e334bfc95a84f726191c2e1db83bb0e1304cc29845c78d56535a2d5c3b507764bfc95a84f9217915462448551157e15a454b4551891215d42b08a9289bf1b0424244a3aae6066c4e184a30aea26e2251c3b5256a0efc4dc4499876a0eec24c83bf0946137c5558aa90ad212ec95944df877e0ed41dc83d92a522ad2251c3b5076e0eec94c929509ea427a24cc3b5076e0eec5498a87151e12ec1ec8f9889130574a86443da57a3fa42059298833726f405c819a882f5334a91872c882b03443f443ff8bc217b432f862c8397072c5d643f1a53640da18dc83906364d221c4c35d2d1504f60098e81076e0e24a8580d128661b34595813d20e50e2600980630c8a03141f8413d827a0e249bd43f1aa163dfc14443d78fa21f1c40943d3ad1e16a21d3c35f26550e261c7807f037e03fc04b828486c71c3c275426b8df21bec31c941683bf4dd456a41cb95ae4dd45d9419d89661bda0acc6410ec656aa009c26b002504de0f19168811b0c6ca08401383be023423b84b101b2123c06381cb026e0ffc009807107ae0d8caa68c05171a0fc414a87bb06ea4f8c1c48417033a493c47088a502b224ec9a385bf1e4a113c6db439182c652fa1c4c8230c9a4e421b1d54d03be023425880d9091e072c09b801300c601c41eb83b7180a0fc457a829506ea4f8c9c88417249e2384aae8117032a24ec2af85be833b1d3414a9391082e067446e408d83be031c0e5813700fe0ffc0098063076e037c1b183fd0bd617c431e808d26a22b440968391180a0e2477f8aa2872317c42f580c701be10ec126838900be265c5a283f1052a09cc72b436383be031c06f81cb026e0ffc1db83630ff22024406935115a2031c06f8391218e54945c64391ab72098c12683a715e90d8e09981df018e037c0e5813700fe0ffc00990311d02018c1db839106c6178c2f483d3071224621e9c0df180a2d141f89499052a404c79c82a502be4d1a1c8c391180a2e3424f87ba87234e8468c80c7071204cc06f808f274201fc7dc85aa86c704cc0ef80c701be072c03f83ff00263a0403183b706c60e2404793cf01fe00b44fa89d913f2272c326901486c7077c06380df039604dc1ff801320623a0403183b7180a2e345a283f1052a1eecac590131e724ab4130872311b242d44aa8967224d077e0e5813700fe0ffc009806300e20f5c1db8ce31b9e0fec32081df01ae55841c883631b9e)) (q (ReplayFast.packedGroup 6 0x22744ae88af276e0aac7ea830f0ece199407586d118465112187c3bb2002087c18783931fba0b141638155031e40322a8c3b5076e4e4c30a80370b024abc7c1821f0772101410d92c5248215449908f8910fa1d9c45783108b030b7c1db83b5255e3e0c10f80210bde0ee41dd8581272600dc30a858d080a086c96292cf2452155c2a893210e0a07fc1008f8910fa08c407d876712ba49041c9926d12ce429c16884090e4a4b622c6c3b5076e4e4c30a80370b020b7c957821f004217bc1dd90011faa1c142c681ff0402080c11880fb26423f641c9830710fa3f744b3895d1f360b446ca900c8b1b0eec80080f30e0a0ee47fa83b71fe2072410f85f5075614147df932100b621dc41f88a1113a022c0448da1055a3f147c38271066a0a922c0c3b5076e4e4c1dc8581080a3fd41dd9001076e0ed49578f830bde010c2c682c3058240347ca8701123e5464224876701d651122c6c0430c2a0eec2c0840520020edc1da92af1f06087c2fa8fd904324c8443e895d0b1a0b24162900d1fba13dc38085fd24aa1eb434c94448b1b087c2c084051fb208641dd900112ce3e6a2c0c2df076e0ed49578f83043e00842f385ef07720eec7f892c5259e4e4c10d85510aae19a41188201248203ec1c9926d12ce0b148534557843e0edc7f89183041e0ee496283b5255e3e0c2f385ef0aa219a47c48555865608da2a8c6d10dde4b5c339844912a114deab68a7e806f00dc0218fae843f087c87743e78896411a10fcfcf076a0edc363821f040647a401b91f50c2a3a2210fc0210bce17bc4ed90ef07ce088c10f914f242e47340ff8319282514169ef82052bf101de1db83b908923fd49628055006e01dc42088792642446a26fc3b90776111c27892e288eb1ed4225837125d511ae8f4812921dd11a63a5874d2ba22a3a233d62f20b50dc61da83b907764a8c27b92e2842b548c00c419b90021fdc3c4415d8c665a120aac3b50776028e85d92bb218613e4982402b8a6e085200cc02b0042009c00c87f10146296c0ae89b10386066c247815514ce03ec50383b7077215f42e0893511e6119c52b90ab06e2293a233c0a30336055453380fb004e17d41db83b9077636240b6825b035e089c1bc848d084212da0aec3b702ba293c1dc815514ce0dc60638227091905761dc815514ce4cc452b819b091e028c07d8a0708de11ac51b879f06e2056c2348a4b096e167423390ab0172484c52888f7122e0572235c0fb140e0ee40aa8a672662295c0cd848f0146296c0158021004e00643f885632b2111a61b8815b0331119e523815514ce167452883bf1495066e52380a314b6055453383b5076e0ee4b238a4f092e292c0cd89b12662295c20e92df253e16741df8a508337292c0518a5b148e0edc1dc9647149e125c07d8a07017e1aec2d6815514ce0e1c2fc802b00420ed42f783bb038615f42e0893511e611d485583d914ae294c6c487a50b2205b45f282bd14a2053c1008a21077e21348bc82e92449028e523815514ce106452b8a4b076e0ee4235846902aa299c20c8a57149603ec50383b70772123c25a84b114be293c35c80bf083a42ac47a88f311e2257c0cd89b10ae2028c3c686930fd6119c36d83bf080629442cb92c6833711a40aa8a670832295c52580fb140e166c4478a372b220df40cd4469813e02e40aa8a670832295c52589b10ae2291c0aa8a670832295c52583b7077211a4235d64727ea293c2ab8a5088d30554533841914ae292c41680fb140e123c2588a4f2156107447a88f108d611a434983bf0b1a165c528419b8ad25a0c528416d87720eec6d4415d89de157c1dc83bb0e361f143ed85050aba04246f341558aaa05544d8815d06ee0ee41dd8d890b0105760ae83b702da293c80f819a82db295c26f80fb140e05b452544df8aa20edc1dc848f2c8e584a0cdc02b0042009c00c86cd14bd05b6ace85be82bb163c52f855102ba123c26f961282bb154452d8a4b0af6163c52f881902aa26c40b680fb140e05742448a570b7e24d449b88f312da42ac3df8a4f06b21c8c52381af1c7a066a26fc3b70772137a0aec7ad0aa2057429c859f149605544d885bf024a16622dfc5512b3e296a2ccc55114b615ec40c816d076a0eec49b896d2bb21ee20aeca4b02aa26c452b859302ba29422c0c0fb004e069a0aec55114b615ec40c816d148e16fc49b88f112da16043df809f02aa26c40ae83590232064a2c7c7ad0da21cb42aa81552cb626c22aac155017226c22a8c1551362163c52b8a4b0aa216645288555100e293c2abc41d0d2d15560aa89b10aa2166452587ad14be1cb434e8a5102aa26c41da83b90776155c0c692e88aa3292c3d685512ae6297c396869d02aa26c42c78a570ade0ee4977841d0962293a2a8c1551362163c52b8a4b0ade1eb41db83b90b9e52dc3fd8a5f0e5a121434e92db149e4bf423892ee82db0ee41dd87950aa105563d681550e5a55b43d681550e5a0edc80f816c82ab0edc0aa816d0aaa407c52f416d94b6070c40c8a4b0b0e03ec50383b90776293cb0985c5126a24dc479886b12da42aca678a571b1228dc0b684510e7515560aa8a5b03862064525858702d61eb407d8a07076a0edc1dc83bb0d721a742508481259a24dc4b68a470e7628dc6c485a525b6100c95f4155876e0ee41dd815506be28dc6c4855514ae) (q (ReplayFast.packedGroup 6 0x26d41db964714da145420e8263082e1fa4287835b003101de1db91170772446c89184712c8e29b2039c4490b010136973844b20f100c61da91e9076a4434018804d0432276a026c3b5004e17bc91c89db040a45ec18b8e6280630ed488683b7252e009c1018031247208bc11a832322f64adc00c86330c12076443b887911424d0c6d082910cb100c61da83b92546009c53580310886114495480d920c100c653583b507724a8c95c80310d562a0c01b835906ee0d9c1b98263136a28e400c90610382161c3ca844527ae55b453d403786060ed42a8926280630c0c2f385f5076a359c396926327d60c3a013c027076a44340188203076a009c7f3803503ae21fc42a83b7252e01540394031876a009c7f3821f0062086c886403193be0ed401383b7252e179c2f78031255e00dc026866b0e6201dc1db83b50062009c7f3821f04364e4a03bc3b713d60f6480f89e2809b009c1da8037040601dc93194cd009901de01383b507724a8c1db80311f064abc01b86ef288a11448308fe7252e01541dd92b1075609749c991b1039200d4307808b264221dc41f80f301d2489c16290a0809b006401b83b7076a00c495782030772009c9518f830dde51143398fe7252e0eec958821f07560e4c91c8231272645ec0e480350c1e18cc990887712861c0438292bb0586489a01bc5e70bde0edc1da8031255e19a41018f89004e3f9c94b805507764ac41dc92a307560cc400c803713460284a22804d0ce6114483080b9138e070403b926304ba4e4c8d880350c1e022c990887710f64d3441f93b7279203cc07481ee80ef009c10f83b500ed02861db83b500624abc7c485e70bde19a41dc80272546087c39680a124c601de1c9832b247100de1db83b500624abc7c485e70bde19a41dc80272546087c1488077288a1cb49c980a124c60e4c91c8781006e184c95d40a184c61f74830844f256901de2f385ef076e0ed401892af0cd2080c7c480271fce0ee4951821f08a21a6c83080372472155c931825d272646c401a9388806f080c1db83b5255e009c7f3929700aa08c49c9917b006a18cc14b4031806e26d4018809f00ee1fa40a880a12ada54fc53d8019104e15f41ad81a08143009c1da83b7252e0ee4951821f014229b423892a900ee29dc53f84b708322a0c396869d257102861db83b90932407c0638a0b14fe1234147829113b60064198823e80ef00dc1dd83b5004e4ac41dc92a3043e0edc29c841d0a7629b495a8499203e591c5058a7f09620a4410a85a4806300dc4da89a1076a009c7f383b7252e01541dd92b107724a8c10f83ab20c24a4c9be803108a211140508531257229cc03b841d098e29b441f8499203e21445058a7f051e571a03bc3b907761fa453b855d02da1e44541872d06be55b439b8a7a806f26841da80271fce0edc94b805507764ac41dc92a3075605ac05c963720c24df40638031089e02242988a6d256a0294539841d10ae29dc41f8593097e29c2013c58d006e009c07d8a0b0032087c1db9523150654fc53f872d051e1a7489892d70316402a013c03714d600dc01389b500ee0d6c3f4818d147101de03b858f040600dc1db836e831b00dc01389b50ae207040c681990346282a0ccc21f07720a4453f956d074229ec5368aad104e320a013c18d00ee00dc10f83b92662516453b8a7b104e07142b185c3126a24840138a39204e282c14885c714fd009e0138335210e29b424c80b9034d063603b858f040600dc54183f103321fa453b835d0912157c0c64199806e2a0c1f880770b1e080c10f85390ade06341ae8a3902b6119c505829114fe02e40cc956d2a5a167a233c3b907761264b4e8a6d10021074ae892e3223629cc25d83b0831b0ed41dc83bb220a49cc94092830c2a119c0c68dc109f242721f8c0770b1e080c01b83b7136a0d841b7d10524da3f740c5c6152c7901de01b835900ee1fa451c858d07e2027c0c589b50382054c2b8836f02fe2a0c434881b021a2484224939e87e3163401b80770fd214e451c858f04060ed41dc85911f560db41b785a50b4e13bc2cb83b107e1165eab6872c8b23111c230906a80ef00dc03b83771369062e1da83bb0316064428e8a7109be16aa03bc03700ee29aa0fac4f90f6a0b44811407782a20d6401b821f077201dc505829114fe55b41d08a7b155a29b4413857d2cf21aec05f81a1126a112ca6a4077806e126453685b3018a163c1018381076a0ee403b944128b64c5c53f80db10121ac43fd81f5104a125404f82632ba22894acb8a73096e1d442e6855f1d1e577c4348a772afa10645414077840600dc1da83b904be09741f892e90c2a01da2c7c037043e0ee44ed8505052650a453f9441018a1e3ca21963714f628e44da81c506b6164412e80e3091e29ac9b982250b1d1646882821b1fb9163e7fa844b1f0d163601b8a6a8b03118c835455786b20e4c00c883507491546453830f87260062075c9eb07b2278a01bc581076e0ed410f9393006e03ac282830f080a3efc0ae88a110ee18c2187c0eb076a0edc2ab939281d700dc1da83b7255e3e0c2f385ef07720eec07582311d6e19a43c086d10dde51141878405258a102411e430f87720eec8008ff523f24032075c3b5076e4e4c30a80370b024abc7c1821f0bce17bc1dc83bb0aa240047fa8fd904324c8443b887d10f6) (ReplayFast.packedGroup 6 0x664830803b03b217542ec85dd273a21dc46d890b099e002c1f7841f0e162a3a0ecc3b5221a00dc055819920c200ec10f81c907764ac41dc92a3076e4a5c01883ab001e03cc262922705924aec309939d10ee4d3c4a183db085d066601383b50286098c91c91e90142498a0aac0770156087c1da910d006e13bc0e483bb25620ee495183b7252e00c401385f90bce0eac2f783df07b20f8425f84bd02aa10bc47788ed116221cc3048613256e4aec16482cf03ce369c913923922f61d9c1234155876a0ee495183ab0baa19fc0f981d881570ed488681c907764ac41dc92a3076e4a5c01883ab2caa428407480ab2572087c0aa800f0baa17749ce88771216066441f41558bf201dc01b84ef02aa0ed405592b91b4e1cc43eb83bb2562179c2fa8539097607bc55486af100e167a0f7c3b507724a8c20e8a8e801f07240f783dd07b2003c41f891510ee08ba0f7c1c9085e07bc47788eb07c22204488822f910e133a10fc3b50772087c95141ef801e23bc21740ab806e05541da910d2caa13bc1dc92a3004e17e42f386930c1e19cc9ce887b276e02ac3a487ad0d46241c03980d9255102ae01883b507724a8c1dd92b1221a00dcb2a815507561cc405481a30e0a489c16182c70e8207bc93140a9876a0edc94b802707b60f7c3198627155245ec95b8499015500de1da822f257600dc14e910d00ee00c401385f90bce17bc054860f0c124ae495b82310a2e079c6d3917b059e1ddc91c82fb05c228a2118c3bb076a4ac407981c92caa42841188861021508c61dd83b5256203cc38283b925460edc94b83ab1216132c1f0883f043f022c04481d9a362098483040a987760ed4958803701e61c1488681c907724a8c1db929700620eac0549655273a21dc4858d6b09960f7c1f0821f128502a61da822f25760eec95880370e0a0a7488681c907724a8c1db929700ee009c2fc85e7075617bc28b823124720b4493180a903ce4adc313822103b221dc8f489430aae19cc6d392b8815344348bd9155295602a2117c3bb076a4ac401b829d221a0ee495183b7252e00c401385e7075617bc309822f214208c491c823f03b208848aa81e7256d08fe1dd83b525621c1414e80270bce17bc43b887d113a25741558d7305c24adc0f3917a8463050c01341f3839208c201bc3b5075600c41db929707724a8c1dd92b1221a489c0f992bb045e00dc850423180760224a62403787760ed495887010c260b141609239006e1c944b88881042b08540ec4037876a1d9c3b692b7006e3e22117c7010c26072401f83b301d221dc440890b099613341ef83e110ea087e212883e83e70ed488682c92caa428416182c72472498c10f81ef03e5087e1da83bb256203a4ad441f3876a17bc307860925724adca238037806e47a20f7c55723d1068e0e4860f0ce6552c9ce419987c2133a075c1c907760ed495883b925460eac38280f3128620fc339867f0112068a054c05b0c6607cc17082c9244d01de0cc8031004e17d41da83b707720eec054910d223644ac88b93f901d6100489180d9206600f404480a710ae217c9a788d700ee391a0d1d1b120c2098495c40eb804e0ed41dc818b088e114c06c92dc81530664018802700e2179c2f783b7010607bc0d180a90c9219a433588312ada407c9a487310032087c11784f1046227cc4f180eb092e0714413939084630ee410c891f088e47f2117c3b707764b3c0758219241d087e1db901f076a4a5c0758215843247a2054c0270106068c1da83b707720eec10a821f0f96101c20186090442564c95192b101b214ec0c5956713de02a43d2858513fd087e013808303460ed41dd821f256e08844f381210a39087e10a83b5076e0ee430a804308064b9c22391f30792086438a4215876a0edc1dc83bb258a4a5c96792d5088e185402184f1044239220f7c1990062009c1da83b707720eec0a1851d03ae07bc9629297259e111c2788a8a83df0edc1dd8027028214c41da81430a3a07bc3e58403256213d485041ef8106279c55883d9154e1264a148c6e83af009c04181cf8bce17bc196866a8347179c1da85ef076e0ee41dd92392482491c994966100861004334924b0da21bbc11e9258833300c401383b5076e0ee489692b525a64b94021840125ea03640c59077031b0224053885d10fe366a039d2e900e64a8c228906083173eac2c892a3089e41820b6c81926f102861c983a3003101de2ea8089085625f4238912d2246013630880a1226500c60138077009a00c406c9032815708cca144031809a0eec89583b9223600c41da803d089602ac841896501d2351c1e140ab8772013488d80890062112c01e80ab29ee0f0a055c1090772013488d80890062112c01e83b7222e0eec89580770bea0eac1da93f909ee44b48998511059243dc0e7870501e602841e288cd11ae227441f885f055a0aac02d80ab05be43641ad80fb264902863068607226244bc3eb8698809b01dc01883b507720eec7d98d9b09de21fc43c88d52686406426f80a11f5605b423a83b5077201cc97486150bf217d416787d71b4e1a64396876710620134368865d04060874251416d87760294225907509f2408a050c0d9004d01de01880771b3621fc46a80a1203102961dc83bb25c613e485640a1876e0ee4b2380a114da4b7424a8537155902861dc84fb0172)))) (q (q (ReplayFast.packedGroup 6 0x207405540eb9e2e49dc9348447251902ae35b95de8153089c37a40a78d76580a052c28d28090286185937481131ae414884a11d9101de0e0815302f9013630a8e6a806f06cc40940318086185422387af1d81009e0138219041a4362013d0ef040e453a010c6152971003e3ac82fa801b056c1a7400580620014006800f009a009c1db8021046a00da026c027076e00840e78037a482415420093b28043009c1da83b72ace036400c400f801a001401880270bce0ed42f783b707720eec007911b21fe013422582350cd6050c3c0896528122a2a007c031000a003c201800d0772008497381d7248d0086002803d08960632007c005007a0edc1dc92c5089602240538005076e445c30a800d24820eec96783b9258a009c42f88d70c16050c853400d80620ed41db800d001e47ca00cd5930802103496a400f806200140068019001e009c1db91f50802481404180270bce17bc1dc866b0cd2036439883a1006e2a3c1ec8a86801f1eb40068005001e48646a7895b1102366c877400f8f5a0034002807707761f5c0108203001d013688b8403225d003e877920f2436010c0074021800a00c42f383b50bde0edc1dd90ef241e486c8f9804309ee1c046c5951880330ee48fe400d860601dc1dd80a100320034026912b220a008438087db226501362eb8019000a01dc1dd804304324c8443b887f10ba235402687ad01f602943ed87dd26261c0498140a5a5024a1c38087d7251101362eb8005006217d41db83bb009a49b4940840108061c043829279250a4a2491180a5079213e4164909c814b112434c9286809b175c0028031009a0f2473580f0809b4d3c0028031004e0edc1dd83bf009a4b3c20092f101b2162483a404d877e177401383b5076e0eec38084f9098210b404480eb01b2013420080ed0811013697d82d12165006600280770062009c1db83b907764b8c962911b24e6100420186150086086496e92e72642036443f88d5003200dc1e48371014a0b4497540378bea0ed41dc80f28033010c3d687db25d6003e27b848a801b0c0c050800500ee00c42fa83b7001a02a42258037222e441400c84010fba448c898804d001d00de002803d0c2a0864990887f10ba00da054c005006202ac30a8043015102ae01383b7222e40cc20080d9224502a63d6800500ee00c405487dd0156353c9dc80fa81570edc96b8401015503ee00284491a9e0f244ad80191102086499040ab804e4be406c907a815300140188027076e03ea006c00d01520c0c050800500ee00c401383ab076e00840e4861500860864990887710fe4d3c4a1885d11aa00dc05580fba4da416c20080d924f102ae1da83b7077603c41e480ab08024b3c20484f901db0b4485340ab81e202ac20183db0c560f7c31780ec81e3009c2fa83b5076e0ee407880d92ace03ce34c807281e30ee427d82630a2903b601383bb079213bc21385390b5e03ac0c880d90b464bc479889f70e1613dc29e8ead157503ae1dd81f520e902ae01383b720ce03649654037800a112c2c44021800a01dc01880270bea0edc88b84010806448c897804d00320364819844b001e1a648984019877644ac27c84f70a21003e01e83c911ae217c6c9400d86060284339867f001a4414898825f21c9003618180a10ce619fc00683bb25024c0c12f91b8801b086400280430baa4c8443e88af001e257443b890b0cee19ec33985d901520c0c05080770abe00c401b800b01e603c4076800d077e108c26485b100320e54010894913221fd448d88ab12da21c429487bf080617f4756831105e209e414b40218ea21d34188400d801a001410c80430baa4c8443e88af001e21dc9a786770cf619cc0548303014201dc2af891f098610a42d9801901f6008201bc0050062010c2ea8219264221dc48580ab123e13bc27b80770abe19cc33d867710fa22bc01b8019001e02a418180a1004e17e42f380210e965744075815506221d9c3a68749145642e494441558ea2020c4f540fb8e96574454784690ea20c42075c74b08d2143454f40218cee19ec339855f004e26444a5896d127a1efca128021152e1064385931e81570efc21184cc8043020c4ff4019801e02a418180a10042179c2f780fb00320c4c18683270e9e0b7c9a48991040220bc41c896d0cca1efc11c89fe81530c0c40a83972692006201bc5b10b5e133a007c38507020c32002c07700620eac1da83b707720eec94b92a32562443401b84ef0156001425d84c10986003c830803b011203ac9ce80a910fe108cad940a186b20282075c0270bf2179c1da85ef0c1e182430992b9256e4aec1648da7059e489c0f387310eee48e48bd82fb05c228aa054c03b039207cc9ce83e32a95003e01b83bb076a4ac400284c1015644340e483b9254600c401383ab076e066495c813f0286183c3398531247202a44a188770429001605583b5221a00dc0e483bb25620ee495183b7252e00c401383ab02aa4ae43078673000a003c001813f0a6202a40758873122623b426783d9085d03ae380870503b1003e1da8031221a055495c860f015600dc1d583b7252e0ee495183bb256200143398027001e4e740048877027e14c405481a301d61c040ecd22705924aea002c6730c1e003400284c5273a068c43b83db269e10ba0aac0ab076a44341dd92b107724a8c1db929702aa) (ReplayFast.packedGroup 6 0x7540e9834f02b608ac19a83110006074404381af03e6078c12489af051a5a1c12284dd000f433489c9141279219fc04588b511224d3484488a310ee0b3c0039156848b0014001828d03ae078c2fd85e90bee07442f8829f09a6075c19a85fb03aa00a40e881d3231a435489e915b0f6e1ecc30786752312463c1229631230d0a7eadc914a800f001c499424980060c440ea81d3069e056c04381af045607cc0f181d706c229542b9824904ca075c52a800303a20a7cadc82bb231245441478a5d0742292420e8a4c857717a42fb86af2ada169214fc1d7066a07542f481d103a6437c8ae913f23360a7c8c6867f01164f2445a934d211621dca1f8d9b23010a7e00285fb0bd217dc2f884d2848b1c14456824483e7287c1b089aa835f27541b089a4810f0c4400181f3035e078c04341f383aa074c1a7815b06a21e4411581d70006287c51689cf13560a340e0857303e506be18881af010f07540e9834f02b6075c4ea89ed134a206c0e0808683e723fc0f294b0835f0c4419a81d703aa074c1a88791069e056c0e8913b029e1fdc00185e9035e26bc4df828d10360c141cd88c7117e2304471889712da09fc14f917503e61efca31871b1126112416d943f22d90a7e2af85650b9a27020d7c00503a2074c0ea834f02b606bc1a888030f22075c18880030bf617a42fb85f1049245dc14f91750542295452486af0b4a134c8b8841d149a12bc9a842a1851a0704a58429f83ae161c2b98a908493074c4a6422b83aa07440e98351069e2004a8441e58d262da2046c1d503a202320e3c303073106961829411145d000eadd800282fb50444e74179826643ca086c795038a0e142d68151204215fc49a88cb11662134171833e817b07540e991bf066e4682055c33d05d20bac9e3407793820d6c51e400d8e9a02aa001d54d140a074c00689a9038201dc0018a1d10360d841328087013e284c50681d702ee280a001c00300ee0c8a043c1d304ce0994349809f021901de50683592a9a281400689a90382000c1c081d503a201dc0438a15106e12d41bc8a1d10360d9c501815102f21a4c131873b1dee5964af98985131e02f450788b3119216cc824839d109a0c0c17182f9140105e600287952a9a281440d8003001a26a40e08381003e17a42fb81d10be258649b286f9013e283c40486b11d1e16cc434886b1166251c4609049073a0c0c17282bb1401021e04383791439021e03b8359001a26a4aa68a0506ce280c3ca8087013e3a3c079c86f01e5021e00689a92c321a4c39b849d141101de00689a90006157c2be9573142900361bb83268007000c0d289a88007000c1788a03001a55345028a17104a07540e0815106b60de416d82d502120c0c1ce88c710da021a001ca1d2a9a28140d289a906c2070400681d502fa5224463886d00060b6c08481791406075c509857300ed05e6aa68a0506c207040a8808782f2027cb434003943a553450281a5135207040be9489118a258c45f88b3118e21b4461897906c2003450b8825133a071c0e8836714060544824834104560ca418b832d1396199c5008a1b1f4e193c14f82a10e9e1dc4390871f058e000c35a81e51c6e55f2001c87310ea219444a82490006021c0858178858f19e434a86dc8457553450281c12912231c43681d505b2042417d941c82fb06944d48a1d001a55345028a17104a075418182d505b20d9c501815102120c0caa68a0506c207040ea81d1024250445088a010b0a0c1c182947f02fa286c4e5869310de03cc50a89f70a1658620d2c00d03aa0ddc08c82da801b5534502822b143a06941b0835d1352003450141a583a606944d48377046f02e413241a5942e08ac50e871b2a9a281441281c1046e284c0a985730f26069211bd54d140a070450b822b143a1c6c41281d7140605443ca82fb034b069404f87b0801b07540e9836d001908ae1bc83571352285c198954d140a07540e99415140608dc4e58fa7058e05d413688c50d261f5c3e68963141a0dbc50a85cf091e08ac504436f894215f4a28423783a2020c194823686af0df419343318e365534502882503aa074c1ac941514060d6c4d48739143604641698303062e0ca450089cb0e9e3e9c327877112fe23244728a150b36091a193c0b92d0d0c8e0e98420862707448a2431183a6548ca66830f8e66099a186c12105b10bee2c38a0c81e7070c2bf894101e5075e0b381d685e307540e9836b28290b1e1498825013e56ec50689a914060b1c1ad8151073e160c508897b0b0e2872163ca0d142a26a4501857d2ce50ab64ea89cb13ea27444d2835b21610a9e27781db07aa1d0213cc00504f201ecaad949929d909e600280e301c2030ca4c41a38526193c0d1424786fa502a065c005019508fe31d823327ed068e0e2849b0d6e068a11cc0c72b3508c666b8b150ae6332a0accb2b02b251d2117c9dd13ea1a744fe421f8416432a10ac7550c8d07d6638814683e7206c6fe839a83df07bc4d391ff087e47aa0f7d1fb240e111c8f341e7800a1e8c3d3957883b318cc253417382e642520ebc1d503a61ea41ab41cf8afe1efa0e4cbc515b22e149ba8bca8347209470441998c2e1aba0c8c611078d04ae35d812a831b20c46df415d8aea2a6a0aac827150103ee0ae82a7004103ce40c85c281e3089c37c40ed8f2a07141c440ab8706)) (q (ReplayFast.packedGroup 6 0x69441380a500060d6c51f86b905223a4c3499449094228ea017c1d3000e0224017808d13560c442108a1f000628c4148836f144d023601781d503a6001ca0a808d135a02ac1888a34815707540e98007282a000c0d28a3f05220dbc51d408d817a000c0e8808d015609dc8a240ab83aa07440469159017a0cec01781d30156099c05280070d565a1c188809f01e626bc0bb8a5d02fe4cb424040f386222922055c1d503a202348ac80bd067a0cec0178313104e0744714805f014a16b40038003070e074c148828d2d0e099c0d2809f13ea271454c82410afa05fc8ba88690f9e0f5a046c0bd005e0294079800304f609f42d68007070e074c19d80ab08420232052c1c503860c444d7408d904e207c4118a5d06662b22017c089017a07540e98007282a000c1c381d1147a2704517815101e6099c18881a50d26296456190b10382209435c8291005e451413d80aa811302f40ea81d3000e5054001808d0112296451e89c1034a2b0c35c8291104a05d4464969b152a07540e881f1156e16c40e98007282a28f400183872ce6157c2c1857115662af43ce8853158a1d343fa833d01e5022604680a5017a022419d80f2811307540e98007282a0222052c0bd00060744052827504f64512052c08d03aa074c0039415014a022604489ac814b02340038003014a021c74986930d5605ec0d089af14ba29840e186b9298629120d0c1ab104e5a1c04f81a0835707140d5800282f7001c74986ab0d26023405e800302ee07140bd81ab938a26dc35c8291039d05ee0e2800303aa15f454c86b9052205ec19e91bc82ef26bc2be8a48814b02340bb85ad011a07540e881f1000e000c1c381a51d261a4c0d7828d038a515c46188c712f206ac09382f906020c0c3fc88010eb202942af87e30e36071c2be89c50d72073e2508c96838f2a347468a9c814b029400141af800626bc52e8a4903861ae4147836482ef000c13889d5034a2bd40bb41a58646001a0bdc5ad00060e1c0ea81d1104e515c46388bf0356073c4a340bd800e4ea405e4177934a27d41b789dc817b02f4003800304e2074c13386930d5605dc4d789d514b2297452481c31f4e1ae41b24177800e074c13386ab0d265a1c04f80bd02ee000c0e8817b034a07141ad89c5136e06bc4d286b90942438489c82070dc105ee05e8177000609c40e989c106ea0d6c8cf40bd82ee001c00181d3017a29644e0835b04ce467c3558291158502f60bb8007000607540e881d32d0e099c04f86930d5602f44d78a5d149205440e186b9104615f425092cd02f61924084823b01b246d43eb82da817b1a4c04f800303a207140d2835b138a26dc35c8291094202f437080d92c150696413800303a6467c14889c5153205442be81a082ef07540e98007282a26b451e81d503a6001ca0a8089946a004e0e181d503a6001ca0a800304ce1a4c3558a3b147e15f404440078026001a043c1d503a20c7c007401383a6099c009832b010d03ce00181d503a2074c8d291bd04e64562043c5e90bee36b433186ae8027075419482d305aa04844a940078622001c04380f32d0e004c05c8fee80275a1c18889d50836000c13881d102ee0a3c52e83a1149a0694868821b1f6e004c06c916f08e245ca0d2c00303a609cc10290e282ef074c1339687062227542fb81d10d42292434c908522924762079c0870836001c18880030bee07440e980f3051a5a1c13380b90e663fbc1d0914521d21a8410486991f924764842934523a6475421f8471150903ce00389fd13a25a1c04f881b017227744d281c102ed021e0038311010e03cc0d28311038e06bc01285f703a6099c8eb843929ca1cca0e7c74b2c2103ce00380f30622071e1938fee81e7021c18880f3034b0c9c4d740f3810e03cc19389c881e7021c0d7881b034a23044b680f32d0e02e44e0857b136d06be001828d2d0e02e44d241a583aa07441cd9457060606944f840f39036021c00381d301e625343df415b894226da079c1d30f2a08dc4d64087800e0c44001816b1fde021c0d780f302a228d44e88a3d0afe0292079c311000e05ac7f78087035e056c463898d039e296407981c6839f000c0e9881b03824094146968704ce27444f8809f0d2655120e3c1d3146a29643ca8819218a07940e7415b90da0c44003816b1fde021c0d781d302b62964b4d90c482b721b40ea81d3038e4094460896d02b628f42bf90c51d8a027c084826d0d2655246e6415b90da056c0e3c003051a5a1c48689f082b7056c2bf8587152906beab681d3061d056e81288c112da206c0a881d30a9e07941cf40878622001c0b58fef1482021c0a8831114ca27f4001828d03a606bc0ad8ac6835f021c4fe800306222994146956d02a20c4453285e90bee074c5658825073e027c357826c82b7209cb4d839e810f05442af80871466056c563857d1541056e1888a6502b62abc25885ca82b707044fe8003051a07b400180bf0d760e1c0ea81d1299e349c47e81271192071c17c4087862229944fe8003051a074458240078622000c0ea81d303ae0d441a7822b0f22053c0ad808714ca27f45198ac113920a3418281c103c6001c0d785410ae22a820d7c003124e24ac44c88c904fe2394b5b8aaf158e53945654007810e27f41158a33066a000c0f1831114ca0a340ea81d103a613740039144810f) (q (ReplayFast.packedGroup 6 0x16dc2dd8bb9176a12ec5db432f865e3bba1b2c70106c90ece1ed8db2874713dc2818f410ed63782178c3b31b02384c1788f5f07463c2c02a83bb1dde18541e4884687b716dc2dd843f1db10f2610d8e7885e30bc442243b39b0216e42dd83b31bf23d7a1d9c3bb07650f167658e531d150eee0de934101b50ee61708e9c87670e8c1d98f0a876f394c71f43b588c604a2197c125065e3d621d9cd81080a3bba1d5cdd71e090e8e2dc85bb009d0e7e0208eb887271c0438183931c190e762dc85b71d2a375c78d43998b7216dc7538dd71e9d0e4e7298dfa870b19343288ade86e70dcc58c42118422082c6fb437b872639e2177c30b187d065e74a8e9708e23a42092c12506f20ddc1cc4125824a157c0d981971c7a0e620cbc8050ffa5932092c38505de157c0d98125032d0bbe17785b50b6e0e6c67b8cff0ad633aa092c55f100a1ff42db85bb06f604943f28dd91ba2387c7778f410a4a3c821cdc39b0aee158467d439b99de1594674439985de16d42db839719fe33dc2b98b22872f0e54593856516410e562b3857f19f50e1617785b7070a0e1e1c385792d790e1e590856116390bbe17783871e410bbe1c382ef0b6a16ec2208447096e0e5c1ca43879ba60e1a178c05300aa348a177c2ef0b7616dc1788389886a3c82177c5bb0b6e0bc421a8441089a111c17783990dde0e249a08efa8733203c3fe86f9072f38c477242ef888e113c220880f0ffa1bd47af8e311b4a3b946ff8e6901b235bc17782611c890bbe01a892901de21dc1778d22832f0dec0cb42ef91420bba178c2f10bd617cc2fb82c685e31ff41c3838905e20e5c79684471df50e5e22f844d1dc10e561ca8459089a3c621cacf2d08823cea178c5e30bee17cc9a082f087130e246de844f1e590e26232844d1b550e1e2db85bb26b23d942328db2870b16d42db8385165e2c8c2b48b36870b16d42db8ec7011a33aa1c1c38b0b6a20b43cf832285ff0c5c17f438186da1e221b9caf715fd0dc624a89cc86df15ec465436d8e7a1cbc0e240cb86ee032a1b2c615008613dc3724357857a0afc6e5417d83aa07440be433f8c263d1a085c57302150cf65598aa509262a2219dc4d10a610ba60e7814680d701ac7bb419585d2065219cc3172899054e0d68193015e02d40e7410b82a614fc42c948c80030004005810a866f17c42f4866a80df17c431d863900de00b2187c66103ce0c3c0b443338f3a1f82198c6110e4a4d2c4b7849f0cad0c9e31d82330cd10c8e31e90a4849b136c3868106800b0014126431f800a2ae2189c00524e90c4600283fe83d700140f54047800a011a12ac00504a9037600280dc861f00143d042fb800a12aa178c0050c5906a600281a885d7001437f41dd800a0772142c00505090ba600294dc8247001409142e7800a27ea172c00525a10b8e0029578858f0014a4d42bb800a59c2156c0050d950a7e00289d684ff0014a60409d800a027213ec0052bf909ee0028efe84ef00147c54275800a556a12cc0052ab9092600291b6848b0014ab04117800a045a08fc005023d090600288d8846f00149ec405d800a0172115c0052931085e0028cd483e7001435f41f1800a09620f6c00526ed079600293b483af00143cc4139800a04e20e7c0052665071e002933480fb001403e402d800a00b20e2c0050bfd070e7b28f351dde3c8436b961e835f1c4c2a284ec834707440158007035e0b2c0d141af83a200ac00382cb211106ae0e88c6e834b0744009802a834742041059096801f07540e88319001d06860ea81d102ff0c5ca08417b80be38cc0df417790061bea01bc1b1006d05d60ea81d10cf902f60e180bc8157179405541618616068a018c4f1006100be0178af482b73d144814157825e575a0a8c16109c5043e3a9872a81e7209c31a40c9800a09c400180c8817b2064a7940ab8bda31d2052cce1299502362c1910e811318fca1b408782ae043a00bc5fb00524fa40518a6e80270b34003c327034a004c00b8007105a022200bc013000e021c0e881a5138a02344d280a5042e26dc00185e903a2005c4bd831713760f544d989ab0ca20efcaf640a5810e02344d281d10056001c009882d03aa050c2e885cd05b61f5c7dd4087800e004c41681a5010e0226b4385d100ee17a40e885f101b2155433240878112021c0d28311000e004c41681d503a6505400182712d0e099c04f8693011a274457a89d513ea0ab40a88825091e0e7c2af85ce811b0744041823a8113021c0098311000e20b40ea81d3282a0744044823b2d325a1a044c9d106b62752043d6870406004c0d28007105a074403b969913a501de2f485f10cd100be001828d051e2972009c311034a074c001801314b2297405286b904ce023434989d5149205dc25092cd065219246d6401383aa074c0039415005e01dc043835b0025021e0ea81d3000e50540178077104e02942d681a5010e02f4001838703a226b44e2815b066e0ce435c829104ce4504349866f05ce1b82043c1d3000e02242108086811302241888a58810f02241888a1f010e2754046c1d304ce1a4c0d740878be2074c04383151b5a511c1334089805e02f40ea81d3000e5054001838703a201dc2d680a5104e069404489ad1356271419c86b90522056ca7089351282251c464874b2c1a2392044c1d503a6001ca0a802f00ee) (ReplayFast.packedGroup 6 0x90630a942e847b0e3c1c683c900bd08d604b816884671e541af828a8443202432082119b720fea000c0010645070e0008512837f00041b141bd80020f5a0dcc00108e506ce000962a832f0004a71408f8002023a0c8c0010e1d063e000945482df0004864416d80024c6a0b5c001270d04a60008f92824b000438840ff8002090207dc00101fd0176000805c81eb00049f940e9800242ba035c0010f05016e000938080b3000407a40578002204a026c001037d01261818f531f3e2fe2019c1c106b6139ca0e402180021c3c9b6400b800201ac1fd400996760e5a000ce1300921854026800108ae00f402d8982800300246d984ef000204947ac85b50b6e253c6f04009809a123c02482f1024a3d647098615008600243b5800b1ebe2eac1f083b12a8605bc11088d312ba050c7588ec31c5a063a005c04d00920bc42dd934500161004785400b9c263ecc02440099bc20006024800b09f200040d9891f1c2500060048f6b001603a402484f900b6010402681251eb2000422a843f1e5a3aac094816b267a550a000cf210092002c27c804100b60f0c466889d11b6000430c85bb05e24d14026848f077a06f47858ea31c66074411f863b07ba0b7c73c82ab1d3a1c3418f81c31c25002e0c88009809a01240058009087e06cc010839c801300cc024861100b6010428183c711ae220446680090042366c6fd4009a69e236c2dd82f100024d1402d804d0b7216dc0ea829d1bae0e647828dd10c2e0e7402b8ea3001238bc343823f0c760acc0e24057809a123c2dc85b7073a46cc0cb8471075500ce0108057001600ca02bc0490c22016c0208503078e234c4ae87270bba3ba2019c1251eb216d42db87ad0f660f141bb85a48043012402d854a80170124308805b1f4500261db8e4a800300840248041009a123c7af80fb1b1e23449db80010d22374c004820b0092181c0268df10016388a004c0011ba6106c026848f009201047af80fb1b1e23449db860702de00247be8d9100171b4c9df40099ebe00cc0b78d230002374c348804d091e012402080fb1b1e23449db860700420ed4004864f1eca4efc72840098002374c026848f009201047af80fb1b1e233c9a186070e52016c32a83310da61c0c1cc4001837200047af802104223524026848f009201047af80fb1b1e233c48088d312ba23349a788db0c0e1ca4010805b1a4605bc01984711c4e0fac1c980090016016402b934b0e4e10a41cf864f02da1292000c04d091e01240208f5f01f6363c46b8867119a236c394802100b6082c691803308e200041f541b99c0e3d7c026848f0092010407d8d8f119e4d0c394805b128a39ba0d9c049009a115c22a8dd31d5e36f20c8c1251eb23dac7308f4082530134024843f08aa16dc2dd8e231ba2381a07dc049009a115c1d940218042384a02dc049009a0bc42dc85bb00b50086026804905e216e42dd802100b710046e78f0a80430124010887f11aa1854020804d274a1da4094805b1b7a10fc7578f2c80b716ec2db81251eb23744024804d076204a42778503087e37b4797404d809204947ac82a91ed60e8c197819100920ef42dd85b905e2373c7858ea91ebe06cc0de81b9009a327411a8f3507be36cc01e85b70cda555c36886ef01f63d92026c2a91ed601240c88f3507be36cc01e83bd0b7616e41788dcf1e163aa47af87fd101616dc1818789009a19b448795570da21bbc7b2805b01f708f41c4405b809216e42db84ef09ee13947a0404d809218446d9803d05e216e42db82030466384c73c8e33004218cc02d80fb052e21fc170827311aa3a747288dd70d223d0479084f700990aa60c88049077a16ec2dc82f11b9e3c2c7548f5f037a06e40d982a91bc20b3c64e82fd0466384c71982c9077203ea17ec1b3037a06e41548de1059e327470983ef0ffa04947ac82a91bc2396c0c885bb0b720bc46e78f0b059e0e940d981bd0372327476885171cc23d041dd83d906f62e1a154c1251eb239847a080491e6a0f7c6d981bd037206cc27c80e91c26185423f8ed1055201240928f591cc23d0427c80e91c2618540c88f3507be36cc23f8ed10fb60f8c1de85bb0b720bc46e78f0b1d523d7c181820705fa38ca1f1c0490c2a04947ac85b50b6e1f546bd42fd85e206e440582fd047d03ee024820701f50ed602484f70c0e0f9446b88d310ce25741ff419183223cd41ef81bd037206cc64e8db307c6384c1f78049024a3d642da85b707620ed427785031eca167c3eb8f6a87c70f7c6d981b3037a06e464e8e131bc20f8c1f7c2191cf10f8e0928f590ed63d0402483b1076a13dc7b28e7b1ed506461788191028637820c8c04900820fbc1f88f6b0a06064446b88d310ce25741ff83e31e810ffe0248503008204241de81251eb216d42db84b926fe17f42908ed487e301240928f591cc23d0423c8e1287df012430a8e1287c701240928f591cc2394c7b5854b1d390f86024820b07610f7e06c82f087bb01841199470865f04947ac81b90b6a202c2db95850a1a167a024ceef05e20124a648eef05e23e447af8729101e0f7c3fe86f31d020cbc09285b70b7636647b58f0b1e823d9479a83af0e021b4c72e8f210d223abc21a8e511b6619c41ee43df85e201242da85bb1f22120c25b43dd9d0a255c25443db8bda179433443c99862078c60143bb8b72))))) (q (q (q (ReplayFast.packedGroup 6 0x4f3c6e78019099222340ef40cb8dee1a9413c80230a2610e49dd86a902ee050c0a0807f00f616f41d98fff07fe55fc0a880cb0ba6077429182cd05861a020eec1770b7a590c37b93bb08da0774a6d8533027a0bb425341ddaafe373c00c839a82a305dc0ee841d02a200641cd84db049a14821cdc5bd0b3e062c1cd83af232d0d8e1468330867b0cf437780d92c310cf60a18141000e17c41b185270df20cbcb0c881115fa4ec4069804d03120cf2293c3630286001c01485f10dce098c27083b3268a4ec402b833d035f06bc291433d8bf600a40e893e9002e028c867833d2c122792292c01913b1107e1d98fff083d06fe07d81be8a2f12b428ac5770af22c9a0aac57b0a2e15f4576815515c111ce0e589d320e64abc632851508e5145e2bd857d16151116b1b837702450f261e493d1088907960f292e48a2b2e4c1468bfa89a7266c26945138dee031c1d086c10472138434286fb2c4e2a8c3ff80048a231f64003440ba4ae49040ed96610816562c7ec450f9b3e4d14a47450d84e62212285c0d7009914260e280568903078402f806129e20a5a1b5c82b06d61e7c24087e505861d1458b81670b41092e125829705f607f20aac28d02a903a60e88801083603a2223c2e5088e1f0c02b44f7812e0c6221bcf9109ee10041ced0f9040a4582049c337018e0e8480f84b309c234249fd87f90ffe024a187c099086d081e1ce830f040d1416803912d04364852107c20f1f8208147d845038a0a220a22dc45b24290e7e013839e89f73e948778fb323d113de7c89345238e10048e444f582c64d1a274c0fb09d5057e0af827489cf0c8c04c827489cb07840fd80f580be03d21e4d2ab27a2418a022c045079200b2045d19f23a647648a291d50116475a271cba3173a15fc56a44dfa20e3f7c111928a880f15ec20344d789d2028a263c779098d05960b281630f55134e01683cb02a1133e0d48904897b1fbc25e902c899b0b6ca9082bc899757cc1c944c9a2a2481c8d191ff23d6022c8fb44c783860db20c4c5230a4206242a385a4898b0e1c67b8ceb0ada2c8a1c3c527070d130e5b28b51179a2eec24885528983130456b857515b113062bc8ba6809301247e344bf882227620c7c18f0e91101e2c38ada8773466424c927f077212ba00cd59300324a5c20392b6875f2e4c1d78bfa897b1fbc817427f9c82493422b905684ef09fc01680fb04ed129e7d285d303de148c25341cb83962e02050ccef039231dc58e8ced014233aa23cc02508f112ee623902a83cf0b940f344b597f62e4c26e8c2c840f43b48a68207239512be56f8acf060e2b4a255c05901f61482254c35102d1117e22f82ba894f12b490a44718222051a21fc2cb028d022e21f867f011611c444f8ea2875f078c6164319839e00b402c814883b30ebc0ec431196fe25645ce400f8632003c41883112ad21bd43c386bd06d912965af8bad174a2d240958ba8894707ec6f781f889370484638449996d62e441838be2892b329ca288c64891730d45bf8b9317460dbc5ce41af835e1482244c6370ec909f613e8144890730d48e6448190561f8223fd217081a47a223cc3cb1b8a29a223ad5691b4508c6004823081e320ac078437b86f6115c21f904288e731940aa8ca6883f049420f420f8436083c86d4469abea051a233c4d70b4902f64e889fd13e202f44d24465a826555222fc04b0299116600a805688a70914070444d81064f4a13ec11d04f906460c781910a41041e15f82cb020d112e40487fb0f11011e023818101f50f260e783c88833034c0228259015e1062223c2e50f09111621f906c8127011404980dd038e03ec299442b802a10aa054c82b015106ee0dd80da82ef1fdc0bb4225844a08347df4441852e07e2218c42d011e05a2217c0f502d910b606a804c8857106c02b401180360042214c11f028d077e5bf8ba303be2e72213cb7f27162e72212c27100060e3c02b82890836190c0ff43c78d8609c4001838f10620b9402b401180220f1a0e2c92d0ebe0712211c1cf1f09108607d93e8883f0644083441d80020fea20dc7610eba071220cc1cf0099105e3468056881344bc8868403222d10163e487d300ad0ffe1c781cf05f50fc60dd80e087df03840dd93a287d71ffc40886f487cb1f7c937927d080649aa1f1c01500990f868d591a9087e46b21efc6fd0b290f6637e80728787497c1e1926087af078402f804d027205b21e4c15f00990f1e00e8284878b063c09282da8787497c93d844724e10ef60a0804c87771bbc0714315862a56fa1dcc57f249e10c21dbcda30f16187417243b5968a2e0c0538b86876706ec06f43abaa821fcc33643a58ff2202437c434784d20d1c13743a3a1f6458c10291c8873f473487f820522cd0e7687e91cb040a4592187c20d0432435a00fc01d003e006c32f830e845b0c140f1822c87331e740b443978cd6555c094838b04b5079e1c581e700ad008613d80208727037c7ff810704890e268cb912d040a48521bdd04123ce11148f2436386c61bdc9a08f9101c50d8e76b861f1b910cc68348c4d240610fc8f7432f89664d92191c38d0262013218fcdcb0e2d0bf6088811d01910bee062804c845b08b444488e485e30beca2942b38c2e2582155c82d29490aa67bd814a83eb53bc0fa429d8266052214bc06900ca0132145c50919f9) (ReplayFast.packedGroup 6 0x55b403786a50d52097ca20827700f601fc0a0957f2b1600847bf801510061ba40f9801901be09e42698ca7173a08c404a85d31b8a0f24ab2427783764a4c9be814701b611041e880c1018602544e9811f175a16a40c54021aa7e01bcab686a92b1600540a1814106ee097ca2086a509c20b341b380210fee1bc406f8279012a174c9cb81dd003204f47d28dc519d507766538c6d18062e741468dc480431aa4ac5825f28821a94349956d0df6035c010835900ae013413d8791031207140518b2f190e2f146948ceb182634941504021ab162004406850904f600840ee80a31a42321c6948ceb1a0e518462b423d847a2e72107c01f08590826347845883c7329c6368c0306c62e720e4d073255d071e0518cea82d307444e989f080df0ca403740ed80be3bac70786b30c2a4c847a3887b1aca358c44d8d828197027c1f59341030102a640882768143071c299409386b6314a037c5bd00de20ac35580a1017202c405b8093000e02a4065836b01da507c1ff9413290a186400e833302d103b606595570d5616f41b58bd08197001c1738781242502a635580a8814301bc355826f01270de4037407596fe2fbc0f18c2480df0a2c10480d501421bbc1968337016202dc0e780930472555c97093410172083ca6685bd0606051c15481210222099c2d48155045601bc4cb80510cd610b430080cb288601d428292b503960efc0e4407580ea313c6508c65195603b46564075815a01d47fb8fe908924042065c90f2aae16f49f382a5019652f438c81c8841302841968337051602c405b81cf01260822145c09306d1077e07186ef04dd024e196820f014205040a181df00b70cdc03d822b0162034c04f8093268a08fca0f8f91121e555c0c08047008a09ec38482a50f56122402d826683bf028410781df0dde3eea0efc0a1065a0cdc10782ad00f6024c9a2823f1f22050c0a0807f060609e4011941f299a0cdcaab85bd1ad209940d386ed0c2e0f2c15a82f1072e0b6c1c987a9051600241c481df03161292107c0a107360cb419b80b1016e073c107843e8737083c1b4c0a1065a555c07180db294e1bbc0608d68841f028419683372aae16f403d814102863e4411f8093283e083c04f80d901a602e405892e1045609740c0804704f61694004851d2d5e58d41c491bb1695083ea9f820e867f025c12d420f81420cb411f941f1f22050c0a0807f2aae0c0c1bb8367057e083c37780d704d235a404b83e2841f507c19b890f2aae16f413c83b301be0e4c0118d69012a1bb41638129277a13642a2815503160e240e5420988e209e2065c20f1fa2454410490f081430c0c05080cb03a2001c4e98359293a27f44ee848f06de54fc4ea40cb8196048419f80b1016e073c0508146867f028406580db26fa0304061842885eb0ddc0c941e58b7a077c5c38b8316b604ac5a241558b7a549c28b40e983f617ac2f694bd04b5032e05085bd088a16a407483cd0a5a07d406585e105e903a62de80a1088a16a411c830301d21bdc1f5848f067e027c05880b701aa0ba40e7804d021254fc16582a9029e099c31180cb0dfa41cc95781df02aa50d440a850503ca0d262ba851483cb328499d8b1082ab16f42d4847302aa079219fc0e9014205469be88a9028d03a62de80a1088a16a418180e9016202dc131826105d2073ca6694410552044413c848f019641cc23992af02aa14140ef40e98d5216f42d480a1065a038c0dd8b6701b6529c37880c303f2063c065c9d30982401c8cb912d067e4c32050c32d0b7a05040a180cb0966036406b80a10bd2001c67196192b161bc437480e902a2536c406804d059a06220a8c0070bf617dc2f88765002a013402b8369069103a605081d10b7a03a46378afa81d3032c25980a119c605041968143091e17a4ac580e90a6200a42fd84eb01ae536c406804d0a8e0364b0c800303a2074c0a891bb23e5054601283cb03a22764534847916663d0a074c953000e0d642fd802903a20c0c9f4938b01460542050c0cb01ae03642598143028201fc03d85bd014255a41f5827b009a09642d2800901d20bb40bd91f1276209a4a0f884e85db0364ac58269068e17842f180971cc6507c12d417b8a3a03ec6f440e9828605040fa80e90a664ec407d85ed09d503a66e781b325a64c2c98490bd256a41dc97f8463080613e465040a18196035c06c84b3028605042de86a50de21ba49dd80a109de03a493291f1058e1d7c32395170a6604f421a84d504ea0e449de95a3006e015c0bd8e7f1cbe371c10f8df281d3050c0a08dcf01d2077440695810c8e1cd416341dd84f6013401082590b4a1472074c1430282148c2908021101a560432382c708ce0ddc15640a181964eec35486e90de21a9406b80d90966050c0a0832d014203a42998015038b09ec0df40e98b7a373c00a827b009a008421a859f04b2062c00492d32942063c05140a181964eec35486e90de21a9406b80d90966050c0a0832d0b7a0c0c400880d038a03a413d804d031e008421a859f04b2028c00481dd299a062c050424d84ca0f1442782c683bb032c247830306b2232c0a8d53f18de2e12065c6f72776032c0e8800704c61384671801918de2762065c6f727761a940bb846d028601ec2de830304f2144c01184390196027c06980b904c6098402381812c86174c00494cd050e)) (q (ReplayFast.packedGroup 6 0x1bdc2478053184e01240bd418396120c24578417b81521264257927f080e060cb33810913a20a7a029c011024e02e400987f3009202a4029825d2461014e00987f3020e004405c8127009205cc37b80a9091e122c368944100a641cc25192ae80a701248e692571fb246bc029916682e7049c00880b70162004c13180070575049e00880b9020e004c3f986d11f5a0364354826304c25104abf802b0152049c6138c3524fe562c1f2849d027a4762093d1a722be4714286813d245d032e060825a80a7014c314851a802305a4009807f00f6004437b80d72c320fac18c80cb2afe093c14340cb80221bdc06b801300fe58641f5807b0632041c00987f3019630d400886f701ae123c1f5819d04de09a4b2d802b06b2090c04b8499095e49fc0269347204222dc093893916e22dec5ba891b2a0d032e00880cb04dd048e25a8c648197004437b80d72c320fac00980cb2afe0184091944081970d6408380110dee123c00987f30056122c8e6813d081500c6af980310291004600881688153032c054416980264f4a0adcb6d16b20c1c5bd405b9dd609ea008c01300b60e3cadd94410d8603140088123849e017603f831880b7044c3548693020e004c3f9957f00564eec02e848f09661ba437880d702ae01fc00a815b0246008c0b481b90e36063c090814905a604cc1ac805b07724e2c0f24123802a069c091831882d3005401181b905b20c340b585a90132062a0adcc2703950176009957f005657cc1d98fff01be05240608111034e0174091c3590179044e1bb800702460ab4b1b4107802611d4352883100264f0c6d183b70df61d5c0e88003096600ac077c9f113b2273c4f080ed825627a2074c1c12cda39643a68b6281971b3c1b0835b16f902a6570876f15a501be2c185871a5101ae0e0803280b72eb42618b9c8067206c53a40138652004a012c8210065008694291051fba03bc9364013aada004c41586ab0042001c0788025017202c405b80d905d2073c15481210fce0ccc2d0402580261aac137802186f2004eab6806f060600840098239004a001ca66844503be02c405b82e90212016c377934104ce1bf409085a900d6140c9f394430d1603ac67f8b2318f63154675881b0b0a00ca035cbad17ba2b6c0748b8a80b70084009802503be02dc00380b105d200c60888278804b0084012832d066d00960098031016202dc012403180261114010803101c606ec0c4403184c60eea009c0310042004c076826f01b2286406980b10286050403f807b00b6032c3c08661015201aa018c021002603b40a1814100620cb402d40318042004c377827900464eec37686e70d521a9407694cd047e507c0a1814100fe55b403784e1038e0ecc20f934508720b1c1788129034e1ea42d281dd219e00c425e84c3040a041c497903a820f4f448c9844f2309004eab68337002620c408340ed81da008411f941f028601fc03d956d00de044c0ad809f01620364069822b268206040238005074a02842d2817b1a12407c9ac953f03c6433c16680a3190e2f141468c1282b7056c0768113002a06220adc4e101da008411f941f00de037c060815b031a555c6b4415ba68a3e44134956d0dfa078c2ca8031219d044e0a180b904b20bd2076c0212ada1bb407683370026041e3bd833c81db54fc01082630dde050413c86a501be13842878377012a3ffc9dd823f283e55b403781070c4a0774867818b00632eb463d828d180d008601080b1016e05a400380ed1f5a0ba424d802101da1bdc05b80b102d2001c0e783eb085a06747d694cd017255b403782670dfa00c43618c1b2cae274c0b38bad17ba2b6c5c585a501d30d840754031804203b40ce816904ce1bf437b80b70162001c0e783eb085a3eb417494cd0172027cab6806f0dea205409082c10b5200c4a2193630d164abc0e28ca6806316a40a7803119fe33ac5918bad18f6301c2c28ffa806303ac0568281082200c45ee8adb06c22e2a018c9d3043a086c074803081db00840b494cd000e02dc05880b92ada01bc3688261288205cc11c82e91c02044c24780d50dd21bc4a6481c902b603b20e4c00705d20c0c09082c10b5211cc00381c505021a2c6e58351037e200405084c30392274a0e2d63b19ae2c545ce858709bd00c67eb900f1ff2400c0188fea82275104a66800702ee53c41f8827906aa110408985d30d16274c70f83c3175905ce05b80b1000e073ca6680b9013e55b406c80d300f6050c9dd82750a2611b40c080fb1dfa380402280a10b4a1a2c6e783c307ca329a0b4c0b7016255b403782631f5a05a4012c2cb05d100860378025004209bc03780250042071cab686a50d5205cca53827682e701bc0128021038e05040a181730dd201bc0128021038e55b40a093bb002a050c0b980d704f6169402686f100fe01ec35486a5299a0cb40e2818f02f609348f8941e838b09ec2d2807f00f601342679397038a028c5978c871a5233ac1b0964a82e755b49dd80150d4a53340128fff01be05dc13c82fb012a174c0ee8019027a05cc6e28b22838f111410b8143280d0096270956d03a200942f48a7913e2586467181690796562c8f9855b0ab22ca454a402186ee008437b83eb03130b2c99f84e104d21bf416682cb2ada01bc0a080d7009a09ec17680970312169413a899901f6071a010c37709c2) (q (ReplayFast.packedGroup 6 0x460058131003e003c008826304ba1bdc1d2944106021204a384079a40e3ff410d9124809f001c08b8192803f007c35486a50016003c0d080378836573200fc00b003e003cab495cc803f003c008800b071a007c949937d006e1784125817e806f1194335401f8022002c00f86ef01ae555c191803704d20d1c19f40378022007c19b800b01ae0c8c12c84b302620e3413d830f00fe0c6c37586ef091e3e44a20941f049e0a14a09810300b2186413783590292028c29083030b4226646758c77098a232a00fc00f0022002c1c68fff2be6007c354807b05f651c4aa8401f801e57cc00583a500220e34180863b1ffe092a007c079017a00dc027800b071a1d6405c80d50162075405b8139009a0404115800f10621bac00f8056817b002c0278037001e01e4005804f0eb220c401b81d5071a1bac02b812505c61a3c134404f80f2002c0988037071a013c05e800b02620e3403c80bf885a036418b93c4817b00dc065956900f2002c0988011071a09a405f80bd0bd64a4c12582fe819701e401b80110016555c098838d0196013e027842d068a0d2c13340cb826207541c680bf085a0404115831702ad02fe13480bd01b6529c06540bd83aa035c285827b012e096415b407980160754158827880bb1244ac8405380a64134a25904480a7014c8f384632415014e22e845723dd013e134834304dd00de00581310d520754352841b0d560e349ad831705620abc16381f328ea09e40fb86f100ae1eac4cd827504f9004e2d485a50a8e1482008d5750017002c00980110162020cafd845e8023002c009844c8017002c355801301e20de40038011016202dc06c82ba80632f245df8b8480235a24005c00b006202c40088013006e2044375804e806f00dc009800b006202dc058801100a6036419b82ba80a7004c00580310162004437c87ff009f544c069833700b90126267804c806f00c405b80b1013e004400982630dde001c13c81cf003a044413e82d301a63e4403c802782020132005c03101720044418865f0cc2002c1c794410d86507c05e82610df25214890820f078d002e0058031004e20c4093832f0162004c22f879b01de000a005c011006202e44188127065e014c3758049004e013c005801327ce4d0405887f3006e0894363404f80be084c1068d64806f117c0018a2309ba2912005c65f1062013c6cf800b0eae007c01b4053817e009e09388310062036437c86bd074a012419780110cbe004c9a293e7004e0e0400189f113b2273c4f094db01d90126029801127ce004cb5580531062049c1978031016202e400987f3021a01240e5412389c62e744658b7e821b4b842fb845e817f004ca894053806220c409380d90df21af40088013021a00c40588831024e0cbc06c86f92c4600449a293e72682004c3f9825d017e000c09489dd00a6048a094c3e1066209cc8b2916b08aa458205fc0311062004c09380d90df21af405f8010824f00c400886a504c6004c086c007017d00c60188168817b0944a204031817a00c413740bf8cbe20c40b94031817a001c00886ef002600c205ec01100261fcc05f810d09c2309c05e8f910251043600987f3002208fca0f8177017a20c419793450cbe02fc7c8961904d21bf408686eb024e1e24104836c824f004c3f9823f283e048c3ab80270949043609195f3024e0432095cbc3176a2d840958b4c82ef004405e8f9110620cbc094c3d904d102fe0088f91002602f413480bf06b200443f98129091e05dc5d6938b170105de11f839e8253004c3f98269017e08fca0f812306b204a49a2805302f504a61d083672bc1043687984a480a7081c0298401074502fe82c88e7249102f61ac8011047e507c00987f30d261a9437786ed1f220ecc05e80bf282e4fec6138c350252025409381130f22126493f84af093a1cda05fc0bd00221bbc1d995f31f221bb4373823f283e004c3f9865f03160e849a2812702ee004c3f980110d4a1aa437386ed017a08fca0f86ef1f22062c1d0812706ce0d641bb80bf0d260d640c489f1134a27f44e8849d0f2d02fe4ec8b4716ba2e8c5ce8b7f172a2b5464a81e7017e04345b74127840e049c6338123060a30e424b8c3683171bbc3528094824f12f410c837a817b004437783b31f221bb437386a506b208fca0f80130fe602f4a0b826b27f604a409380950f7a048c0bdcbad174a53445c04095812a037a093cf91047e081c02983a3086e048c3de827f0a92374205ec0111f221bb437786e7047e004c32f812702f60d9c3498359017a062632f86ed0d4a05ca0bdcfff076657cc352941f00261fcc9f091dd001602543de8177824627742528197058d0516146822c824f004411f86a50dde3e4432f81450026014c1038fff076657cca0f87f32b0a138400585a9074609fc093417383d60e020a2c01300a6081c7ff83b3283e1fcc9f091dd001602541d187bd024f10040914053873a471a024c1db24b2491c9b384492471004602480070022014c09380b10026117a093cfad01b2098c1308177000e0d441aa810104f1014e029937d0022004c06d8145023a04441b380070489041e56a8ba306c22dfa029c0110092014c1328253000e0e2c06b801300bb01ec02e40539ffe0124008817706a6001c15a827880930d9c008c127002202dc05880b9013e041c00987f302e6) (ReplayFast.packedGroup 6 0x5fc02a92050652301202ac07905c602e413180070606123c25b80d5286601a41768055024616a411280bd9942330c65e8c69045a0dba02ac30305c601e424784b7286601a417680d504c61a4c3538227091a56e46e59433016e02c4003805505d101a611d89d3180a2e5c5c98b7f02ba2e7202ac2cf08de035424780b9000e0c0c0f082ed00be123402c822b00d20a5cad7827d17ce015460281d305622b9a03cc2e304c602f405c84ef032201e40e194f107e2045409c8125058603e4179852306ae1692092c65b000e0b6c30e81252cba05fc41e82ef0d0610ba08ac0b9000e0c0c1608115069e08ac049802100da0a4a0e1c23b13a634620c8c2e304c602f4a7893e5044e1d1435386ad07e2001c090897712ea064416d842b01f20af2091c1390cb618741e0967d091902f618182e30172123c05e812303c2017c06a865b04c6001c25b9433016e02c41eb8f7505da04841778201003a070c16180130a45070e0d681390cb60b6c14381c2824708ec4e98122817b0b8c25b82270e8a1a9c35680d50162098c04f81210302148416d80bd12ee25d4ae78001091901e603c82b4844b0abc0e982ad0125065e32d819707d9070e3b281c280f3024c14082251b960a0c2d2807905a90bbe0f0805f05ee070c42140bf85b602fc84c42ed862a40c2175c37502e61eec079933a854b581c1f7416983c2017c35386ad02d10a4e11d89d31a32109a0b4c169021d01568188c0500a902361c382a5011900d68748fc9006a0a4a02ad0e923be3f248ea85df00aa5722173c31504750a4e87491df1f9235648ea428d82e60d6c1498f4b051a2fa2149c29300850a0e2b1857d162503b61d891ea819f121c24280cf1f69019ea19864501da019c141408b8126022a0fec65b03f90b8e521933e82db196c0b640c981924d520e3c24501b5024e1b98093038e0cd41af837285bb0acc7c14065a06207e460d80650919021e04384cc85ab4aac1d89124858f32a46328b0d21622fea13ecf0304f90aee1588bfe82ef0e34356817685732e7c5bf837117290abe1579282856f1dcc309860925850ad68818fb324c10ac665f8c6916221ae4a7a41d9aa762f820e9c1d30e31024e0498c7283a7074c27e81d883a7074c95d408d870e023426242afa51213f493142a1826614cc3fc82a0855b372c38b8351069e1c4ca5e42a5898a15a42c18b3680bb017425642a190022024284429f82062f9a147c9690dbd0a2e2d387f70b990a1e29a833b100212a20a2c18918ca2fec6538b93028a30b20ecc4f3256102fe18f95a280931a1423d8048803707ec05f879f03c2017c0fd81f9088202fc00d801d0731060e38281d88063060c257401f803e00c2091c1070245060e0c1830b060a2bca142c3bf0879075e0eb87e084ff106ca3a4025961a009462741bf9dd606fa13ec47b009904ee09d80cf07e509de400864684e71f743f6426b85aa389416e425b8c36260212acba329062e6a126c1331f2e55640ff424ba2023e8491d423faa3608fc804840d1fcd08fe209840f256d08e61df8036846f1484291852b07a508c69bd90730a5e14c43219120844b32b4632836116190676112819d191a0d7c625422d98d2330c1b08b10844b06741b0835b18b102360468b2e8373043c31e81b883e3009c0f8403b80764e720e1d65d107a070a10dc4871a2a1b147814219a3221c742218558830f061c0264135871a009c09a40fd800e08aa013c0fd004d06660cc8268840f156438e84510a8505ee0bd8206842f08741d8403d807a10d2109c061262d06260c48d01175e19345d8420f8b4a37a20fbd0e90762474a0b4c63f0371010685181f702d100f63448416807300e4020803d202d076e67081da841b373cad586c91b71082e8f390ed241a0ae484840f981f25a7a092c77f0249010e5b68291168500ee021803a8413127c2488bbc8333079c0cc417b8ca605ec64d420782f62e32102c64d16f507de8518f5109fe4c520f9c461153506f60e186ae821f043c18941778d4e106c0de417382ee05cc14988bc837b089c0de41ed8ec251ca0f5cba316de2e741198ad483cf17ac2f1866883cb11fc902403f8c963f0a01dc03b007e40720f1ccbf172e0a4c63441dfa0de43d20eec299188657820bbc177160d076e9008ca683a713c498241cb972631941498ca883932e145e5836115b1071e1b08c48805f56ec01741c5a43647a427e9214837320a4223410583a60414ad182530059067e1668152833b2be4598835d1605065e3bf84c682ab05548f6418fa6124ad420192d2831b0e1459f865315b9062e11b82888073410401c908e83132e4c655864f195105fe4b5945b044e1aba0bdc6510c9a2e3a0bbc8bd051a2baa0b9c8bd051e2b920b4d2c30a024af20aad147041643aa030d58100c255fc062828682a759743438264827317cc0cf41298a4614842c584ec824f13bc26b41258ef2070c12a410da3fa0f9c8f44101800e0baa07ac007055903c62be839481df001c0a940ab8be602aa076d5bb03d9032e1c782fa817f078407a40bd8d0a2422037c1032bd501760aa806f165d00de95a92bb0a02428200fc2ef18520c2464540118a42148c2c984ec801f2e245a28b6d00ba2e0a005d56d0016003ca00801f00160e3409880bf0016003c0088007017a1a943548036817b002c00783a52b99)))) (q (q (ReplayFast.packedGroup 6 0x600782c3059a187401a8329062e0124000865b2cba5684731868712d64d7413280d901720064602808a801f0ca401a831700c6097c030931700f20d9c1bb826306b205040a1804900021a4c181873300fa00648f98409091e035c01d887b113600dc9cb8521002a157c3dd8173009a09ec009829f2cb22cd4007803316ae42c45f04033838200cc0208795008500de3dd801901ae00fc01b83bf00b6169a03ecc0509f5018e01a8329062e0124000865b0272398c003807b00fe0c5c0a182db00c609940828521014601f400c91f301ae00fc1c783ad100607c203ec1e309f501e615b8773222a18148884071817201ae1bb810080c7027c069822b0302009a020cc6100d60a6a01bc239008200dc201818f1fc2429a024c03500c601c4404881100ea539c02480c7279e037c07d826301f901d6031847c80e3000401a807100fe050c031865b0e6601e41fd85e3018e36e406f84cf013e06041de4071806a000406c819f006a018c000865b07f612c403e80d90282050c038823706ee03d2038c03501060c5caa6832d00c6000432d83fb096204e40a180d9060601d42d4807080fb196cad540798cb65684108407586ee021a033d1ed212e487c2a591c2800b32fc3278cc08003089c0338001006a548c35386ad010600148f9802f05ca043c0b48646800b2f3c00a800480cf548c00086a70d5a00d4033882d1f7a17344bd82ab01ae1f5c3e38143010601ec212807523e600fc3dd80a3077e06fa03ac01501a1019ea918001006a0c0c0a18141010601fc03d8075003247cc06b84b7005e019c2464075aa461a9c356813d002a03441238071240a508c6708db9099e3c8a038c13d091e036425b84771b8a062490e874316462c945668b00809318f4ad54001865a089c000960f105a1a9c35680350d260c0ca2c8fbd0b9a25ec24780d70fae1f1c0248143010601ec7d2842505750126041807b084a3012000c0010d4e00d4a91807102860504041807f00f6012468a807500fa01e4700809480f307bc3eb820a80eb329c6548cab18ca2e4c0b08c9e80931a4c24784b701b2035c24680750a1601249938003000e29f452289b306b242c203ac303071e0e3402f82a31dd608f46ce819103e601d2038d523006a01c40a08083180a0e3c062945b019609ec1308079096e3ffa03ec0a509264c7465a4071800629f41488a4480cf005402440058d4e1ab4780851103710006196803500ce0004416814312f60aac7de85cd298e03643eb8dd11f4a04346504001844e00d400081432a46019c03186a70d5a0c0c03e8071013e098c05880d30302001c13a8005008e10ec150820c80e3050403883b31ffe0344065845b062e051203ec693091e12dc06c8477021a329c6548c6503120a3c4724001844e00d4040820300ce018c35386ad0f5a02fc083809f04c602c4069800700fa011c05087d700023a1c7758df306ca39c2083c6a70d5a0ecc068845b08d503463ee8007000102fe01a820300ce12dc06c84772d69028603180bf0442028410640bfab72133c9af4067806a0ca409e40018f8e1f4428480012b5500d603380350d8e034431c80bf288d034603384110069019e01a806701a20b741958067006a041c068c0d100cf490c03340bf86560aca033c32d2a9a019c131937d087d019e0338035000e56bc092809f04c202e405880b701aa073c95780bf2062274c24780152c76051c02680a902120b04090814f02ce0d4414582ea824b001c091d37d028e044408e81c680cf00d4957837900ce00d417682e70f76048cb1d800713a6099405c80b1016e0ba41608121282a00fc14683bf171e0a5495b412380ce09849be929301b6051c060819680cf1ab4062806704c2036a08ad081123e423a083c6170cca18e47c140bfa86602fa068c23f0069033682580cd01a20fe2076cc99243902fe03386450bc250b205dc0ed21e102ce67f85711a8502260b68288809f0354a974035a4860c9401a82cd009d015602a8b0d194215b4652405580aa32ec2b88b1080ab15a42c18b12809f001c01a804f02a6196c0448329059e041c05980bb05d1013e02a804f0069022601a8055009e054c1308114809f1f5c9ff4035806a098c1ac80550d260c0ca5380db01c65964060848f0796013c6028089024a274c15c8b928113098c1ac86930fba0df46e282c6809f036c061929303760c7411d8089024608043218404806b00d405c95af009e196c05f8107980a0c0c196831703f6274c0c88b7f173e2b545d08ba3020e1f040fb40bf806a098498b804f0cb6516c1528803000e02dc05881cf0172051c16089930041013ead780350172098404f80550d5a25ec416817f180a0cb418b801b13a606445bf8b9f15aa2e845cb881d017e160cb3982c1282a2dba01ac055294e036cb2c92930186030402795af180a069c32d812507f6274c0838034834f036c0609293294e4df40a3819785824fb40d34191875e06248a9416d85fa51da0aec229043a3ea2010c0930041049606d80c303f9048e0f0805f252605b208ac61d02fd02f62e481bc80f350cc14c841480ab015413080e32c42036a034d0eb23da088c7e5405586060b8c1318007017201e402a83f100d216a40cb8225194232f465f84a1017901a602a86ad044e05fc03481c305da345407cc0a503b61284b1c40698d5a) (ReplayFast.packedGroup 6 0x2e7c1d89128817f156c36c8b9e8157180c1988b9302aa4f0408a409d801200ec005800104cd022e00680b10076001c05b812105d1018e84690e923a609048de403b824200ea030c019011500ee01d907f0076003404f8009001602c405b825d0302053403d808301a603640308149063204b409985f10bd200bc031866923c6022e01589d880c70364ad5820d0be2037201dc121001a02c404f8009030200ec0a080d3009a0b341b3939709564194290401983ca04f400c403b864a0ca41968009001a02dc058800b05d20744333802f13a612fa00ec3f902de00743ce8430801b018c0068007011606d406080c30075022e031808b00c6003406d807f000e00240058121029204b409981cf013a1cd43a3874501562bbcad083908157036c031800d001204840a4812d0266001c03f81cf013a1cd413682d304a60af204ec1af05ae40e405582bc81370f0404e408b8262560a006c0630012002c065807f001a25ec04581390cb61ccc12f809b02420524096809d078204a2045c0cb0116035c067408b80c6003406580830012002c04d808b0242561439f812d1dc60f6c094409b82420a72045d619001a596405f832300c6032c1d4897b010601fc03d80091b9e04841b38149039e0126005866d04d25a8c121809b03f200ac0249661249230140c8404980621264a068c2702b6205c34e8049074d0036065808300f6018c004800b001a06d406080d7018e052408f85f103a217a4671866900561492006c00d019601fc03d80bf00c6002400580df04be022c026816b268e04b41398733096e083c18c84330139003606580bf00c6034419180630196034483f800c81a301ec0da80c10292586408f400d80c60034045c1b72b050036065800b01be12dc2479619010601fc03d80bf00c60024285816b268e0c64096837901160e4401a809d04860034771873f07b65712006c00b0cda00ac00640cf80c648f2065c06327a502fe0d680632b05029e5e08b57014e2f4a050d1f313b1018e004800b000209bc19282cd0016002400080b3010605040a185230a42018c13480bf2cb2032c1968317248655fc05083df0f7607940c840a1816605040504063801202cc0a185230a420d640058001028209a405f80cb0142586400485230abe020c00580df04f2031c42d83df1b9e018c3dd90cf092902fe13483470a8e040c11a405380a60642059c121267d022e25b8433041d01f60e7803a8013022c004807d0242562c2f28339029204b4ae2403b823e0522006c0a9001600340ad849900621d8c01d408b811600240a5812f025a08ac2f4936681174f4c004c009011602cc9b385e9002a1062059c08b00fe01ec004811b02020afc059808b00fe002408d807b2b1617a40ca8507099502ce04580090282562c2f4825901430054285408b801202e4004811b267d00260908008810f485c87788451f9d017e0b987bb0afa0dd2023c231027500f68cb90071e8e44b2006c00d084d004e5a88bcd16ca154c5dd400d801a493c9c58b87171e05ec3ba400d973a2f6c56d8b8b17b2193407440098012051c096800d000e04bc115937c801b00240a3812f025a002c19683290026003411586670355004e1bc832506520d640048147025e04b4a3b800b001a08ac0708003005e011c4d289d5045e123c35c9486801b4cfc004c00900fa0b6cac593bb0bc6001c13782671f7609e40698997004d0026004850700fe01ec0a0800d279e1c243fc8801101a107479194c72b1617a40d483790b4900361bc805f002a0024283807d06ce0afc0a08087062e0cb41ac800b01063e442af807f00f6562c2d285e10bc607fc1fe800d0ff6172404584cb086a097463780b31fc602940098189041224fa006c07b2b16178418b85e5065a1d9404181ff0282021c9dd832500163e4418185d1298e036401e82690486003405084bb200a06240ef845123f9028605980a1242d02ce5ca8b9f15aa09545c9400d80160034052d301262242fc4c3912e801b062410380a117322e545b78b9f174200345cd40a182f606340ec81c1131222fc459953106820812045cf23018e086c13e848c80bf17a4ac5400980fe050403e851f062e0024003805f09aa091413a82db2b4a13d4ad1405f80fa147c16d95a5014900260059243064a01f428f84b902820c0c27782bf0116134426a805f06f2020c059800880bf172c258957126de562a004c00900be0282059c1ab134a27544f6810b13f9017e02f8e151d3e378c10f8f6c814309d403f8245268e023c04b93bb04d1022e03e851f028202841bc808a8143172c2e6958b01ae1ffc2f285e901f609ec276408b802a0afc0059243064a020c181808b014200bc0d5804713e22754a1584e28143050403e851f0016490c15f808b01420022045c4ef217a44b4984922d0116432a052c1d51bae028626c899b04e902560b1815e8117087490a408793360fa413a40818d721b8a03ec5190c424d9cac5933e80f31f8413b81d680cb0574a884037a42a4c2497f92b5217a44b427c8216801300dc0048b23167a15bc59b406399c203e201bc0f1006d016eadd818a8093157c4cc4047801627d2022c38b008900a60148046808317ec211403b985649fa01bd625016500d6839841500c900ce9109031019d004e849921b130e483a000d2432a9a0002007c1a513b1)) (q (ReplayFast.packedGroup 6 0x11a4006c0150016008404180d7002219b41ed8077002634240064013826601141bf400d8042035c009815700fe002c041801100ee0c64011808503ce0f6c33680092b1203640bc8421003e18643bb877d064e581413f80570e7205940b58027057a1eac00692110072006c016402786ce094c132400d8042020c0058011003e186419380d707b6016c00983ab0012055c03f80770632079c33687772c0a1df402b873904fe1c6c0bc958901b2123c3d59211001a557c05e87bb03d201ca006c39f0019007e01080830016004433680d70026055c03f80770632008c1ed80d90896066c12483dd039a571481c816b04d6025c1bc81988037557c05e81e923d2453c8fe91c123ea483c84992190c1a19cc07381828023004c00d81330292008406b934701ee004403a8083027a036403f8157091e0024005824920fe40c4084802b00660d9c16883790f165ab400f8be3171e2b7c5bd85852bba409200dc02101ae004c0ab807f002256ac2f88319004600246e783cf0bda11dc5958159010604f406c8391057a00ac086914f239a47041708b5e8023008406b80830026055c004800b002204cc9a3801b049a536c384814901ee00ac3ad84eb20fe011401780288023008406b80d900fe004c0ab8027027e05ac02c8033058a00c424d80108063020c03f803b21720be404b88090ec20324a3940118026055c010807f01b2035c013816b00660de41688031002100ce00384f704c900c6041807f02ae56ec019401180261e2c0108027027e41fc0418009001655fc008802b007a008406b800904f606cc2d381d2804f008403f80130012052419c812d004e0f542f286212b89009e0098149025a0ce483f802101ae0364041807f02ae002c013803127860924abf802b042a00d401ec02f014100d6397831906da095c04d82688063004c0a4812d001200840138849067241fc06b80d9010601fc0ab800b006a001c1328319049e00c201ac0130042009c19c907f01ae0364041807f02ae0024005836706f2254c18c83ed0091009e0a4812d035a0ce483f808300fe055c004800b0f16571416c8041024e009c0084033804e0c62018c011054e30d40188c27077e559c93181712141009e12782128043004c0a5812d029a4f6c0ab800b004200cc08e8077004d00ce009815727b6052c0968021029a0424004800b20fe04741e793d3045600bc0d184be804f08ac0e34021a92657ec11540138012004ca778009002600840d681f48043004c010947705960024010947701aa387c13740218012013406d812d025e02dc11585e907a9007616682bf00ce3e94002401baae201bc38440138016490c00980d70282002c00080d92c3201340a1832900120cb4134809704ea03ec7dd82cd014600140524013801600041948009062e0c94921806901aa02c405b8047000e099c0e782e901fe014401980130822021a009c26709621bf405b80b1000e0ba408882a90016004c2e687e70ff6006cb4b8089004e4abc0e5809301d5006e30180090016301400e87bb007e05cc32283bf015a160c7f48f4722f9004e25882a90c46035405b80b1000e0ba413380ff022210b42e480132d2e094421882ab0a9a151c150816f255e0082009c5c90552188c21680070012002c60287bb007e58ec1df8063006a089c009806500360fd403c40358b4e059c054403380d202dc058800b00120ca4023800705d20b041968325039e0aa4216800104ce490c3018317096e00cc3f3883d007a059c1a69697011a139401a80ed161e071405d403d80da067402e9282806b002c0ee805f006a00f2023d243064a0b2c166956b05d200bc2088016806701a400584b7016202dc06a809f24860c9418b800106520c0c24780090abe16a42d0822706f2001c13381cf05d203fc21682a90212053c0c285470666013c01a8047102a03344e9803308225172036c2af01521a2c1a4850480d3002c000815080cb001c31181d680c70194034404399820c2c634401f800a2e145a68ad9178e0724040400d801a07ac1ba8173003e493c0798233014d007e0218b78803b00fc0b987bb0b060a12009c4b1003659041fb8383003900463368005003e00fc8e8400d801a02a41888011002500360068b968023493c008895910460ed2002d0e71a560012022c00904f613a2016c00b096d00a6041800904f6059c8ca402783a201b4016401197b22e34a108adc801b04ac5e24009801a046c004807b00fe01c2004c00d023602cc05a80af05d2547409680092ad603bc0a685fb059a0042006c00b001a009c1c68131011e00a403d807f0106034c031866d0089018e098838d064205d418c4045801a00a4069802702620e340478317007701fc03d838d0632074404182df026a00ac0be827480671eec1ba933b02e500a60909353004f0034005803b000e022c03f8083004e19b405881cf2b09009e006808b00fe01ec01d8007004e02c403e4027801a022c06c80d3010601ec01d8007013e0024277800b0606050c0a08019013a090c048804504ea09840728181005209ec013851d0532157c05581e123e200cc03180bf0662031c8948fb30db1031e6198cc9199a32d462895530d3e421a05fcc4f161a0d6caa68c6480c7018c36a8c331992333462895532a9e51f2055c019015602fc063919104321c7436b8ca8818f) (q (ReplayFast.packedGroup 4 0x4b445d400f8006002c9214005801a544c196800300160ca4333801080070014006801300f6031403f801b04e2000c18c802304e2000c11593ac800b004c00494ef000a004c041800d0031001600d907f0026020c03f807b0016301400e80050f16003c18c800d01061e2c007802304f10016009800929de004c03f80830036002c83f8c05003a01ec0068009002e003c18c802301620014084813f02d60b2413d80950132009461a87bd003d00160a48339026655fc61a88490e822e5c5ff8005026e30ba00bc01300fe020c00d800b20fe301400e807b001a002400b813f02d60444010870726b6068427393ef063208ac13d8097004a0b1413680270052010c5cb402983a605dc2d340278f7a496c002824a804b0be40f694908043004c041801b001641fc6028482803f319465580550049005e0068009029204b4099801704f100760da81490212044412281a313b1006e009800929de004c0a1808300fe01ec00680090036034c1de8019003a001c11581a901f6007c7de85a70b95007e02a85a1006d00761928317065a050c04180090016097400e82131809006e0098083001a00640098083001a4eb40058325180a0c5cabf832d0002014a009c013001a544a009c013000e004600680e30022012c08884528027003416584688023) (ReplayFast.packedGroup 3 0x18119000206c4001800d0172064a000c003017200140058001001e01dc004807b000e037c00181b50182045c0a4400f80020014001800b00ee002406b825902d60bd2006c377000500260058005000201dc09140018106001400180090016036c06080c3001a096c08b80012bf50036041937d0bb600160018009000a020c003800d01b21064a7781d100c100360898002800f00140018141001a034c20c8187000d0036002814300fe01ec035800280030004b0c4005800a02e400140058006046499f4003802a000c006800b000a020c03b800f04f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35936 : (runProg 6 (evenMask 217) (s35936,get4 s35936 0) p35936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h44 h72 h76 h82 h86 h88 h90 h100 h102 h108
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35936 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3253 127),(R (R Z6869 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z969,Z4318,(R Z7543 u88 88),Z969⟩,⟨Z1819,(R Z5468 u100 100),Z1819,Z1819⟩,⟨Z2541,(R Z6198 u82 82),Z2541,Z2541⟩⟩,⟨⟨(R u72 Z179 72),Z3496,(R (R Z7039 u82 82) u88 88),(R u72 Z179 72)⟩,⟨Z1168,(R Z4584 u100 100),(R (R Z7718 u44 44) u108 108),Z1168⟩,⟨Z2015,Z5726,Z2015,Z2015⟩,⟨(R u113 Z2727 113),(R Z6394 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3690,(R Z7235 u82 82),(R u65 Z449 65)⟩,⟨Z1393,(R Z5139 u102 102),(R (R Z7834 u44 44) u108 108),Z1393⟩,⟨Z2155,(R Z5814 u102 102),Z2155,Z2155⟩,⟨(R u49 Z2920 49),Z6570,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z696,Z3866,Z7360,Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5259 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2365,(R (R Z6012 u44 44) u108 108),Z2365,Z2365⟩,⟨Z3112,(R Z6714 u82 82),Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3271 63),Z6893,(R u65 Z27 65)⟩,⟨Z985,Z4428,(R (R Z7573 u44 44) u108 108),Z985⟩,⟨Z1875,Z5508,Z1875,Z1875⟩,⟨(R u113 Z2575 113),(R Z6227 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z256,Z3557,(R (R Z7132 u44 44) u108 108),Z256⟩,⟨Z1248,(R Z4618 u102 102),Z7742,Z1248⟩,⟨Z2044,(R (R Z5754 u100 100) u102 102),Z2044,Z2044⟩,⟨(R Z2776 u22 22),Z6435,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z3733,(R Z7270 u82 82),(R u90 (R u76 Z501 76) 90)⟩,⟨(R u76 Z1430 76),(R Z5160 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2186 u108 108),Z5843,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2977,(R (R Z6612 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z730 15),(R Z3934 u100 100),(R Z7404 u88 88),(R u15 Z730 15)⟩,⟨Z1631,(R Z5275 u100 100),Z1631,Z1631⟩,⟨(R Z2396 u102 102),Z6054,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3162 127),Z6747,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3318,(R Z6949 u88 88),(R u1 Z44 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4510,(R (R Z7655 u44 44) u108 108),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1926,Z5638,Z1926,Z1926⟩,⟨(R u113 Z2634 113),Z6310,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3615,(R (R Z7165 u44 44) u108 108),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u90 Z1317 90),Z4706,Z7766,(R u90 Z1317 90)⟩,⟨Z2089,(R Z5772 u100 100),Z2089,Z2089⟩,⟨(R u127 Z2840 127),Z6490,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u76 Z599 76),Z3764,(R Z7307 u88 88),(R u76 Z599 76)⟩,⟨Z1471,Z5209,Z1471,Z1471⟩,⟨Z2319,Z5864,Z2319,Z2319⟩,⟨Z3008,(R (R Z6656 u44 44) u108 108),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z761 15),Z4174,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u15 Z761 15)⟩,⟨Z1733,Z5291,Z1733,Z1733⟩,⟨(R Z2476 u44 44),(R Z6102 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3203,Z6775,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3412,(R (R Z6996 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u86 Z1112 86),Z4546,Z7690,(R u86 Z1112 86)⟩,⟨Z1942,Z5699,Z1942,Z1942⟩,⟨Z2684,(R Z6354 u88 88),Z2684,Z2684⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3656,(R (R Z7188 u82 82) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1343,Z5072,Z7801,Z1343⟩,⟨Z2125,(R Z5792 u102 102),Z2125,Z2125⟩,⟨Z2883,Z6540,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z657 79),Z3828,Z7333,(R u79 Z657 79)⟩,⟨Z1516,Z5240,Z1516,Z1516⟩,⟨Z2349,(R Z5963 u82 82),Z2349,Z2349⟩,⟨(R u127 Z3062 127),(R (R Z6682 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z917,Z4222,(R Z7520 u88 88),Z917⟩,⟨Z1774,Z5311,Z1774,Z1774⟩,⟨(R u113 Z2525 113),(R (R Z6152 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3225,Z6839,Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3257 127),(R (R Z6875 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z973,(R Z4330 u100 100),(R Z7549 u88 88),Z973⟩,⟨Z1825,(R Z5478 u102 102),Z1825,Z1825⟩,⟨(R u49 Z2545 49),(R Z6210 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3510,(R Z7054 u88 88),(R u1 Z201 1)⟩,⟨(R Z1180 u88 88),(R Z4594 u102 102),(R (R Z7726 u44 44) u108 108),(R Z1180 u88 88)⟩,⟨Z2027,Z5735,Z2027,Z2027⟩,⟨(R u113 Z2738 113),Z6402,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z459,Z3696,(R Z7249 u82 82),Z459⟩,⟨Z1403,Z5146,(R (R Z7843 u44 44) u108 108),Z1403⟩,⟨Z2168,Z5820,Z2168,Z2168⟩,⟨(R u113 Z2943 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z707,Z3875,Z7373,Z707⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5263,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2369,Z6019,Z2369,Z2369⟩,⟨(R Z3120 u108 108),Z6727,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3291 127),(R Z6901 u82 82),(R u65 Z31 65)⟩,⟨Z989,Z4444,(R (R Z7600 u44 44) u108 108),Z989⟩,⟨Z1893,Z5601,Z1893,Z1893⟩,⟨(R u49 Z2598 49),Z6252,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),Z3574,Z7143,(R (R Z271 u8 8) u22 22)⟩,⟨(R Z1257 u26 26),Z4628,(R (R Z7749 u44 44) u108 108),(R Z1257 u26 26)⟩,⟨(R Z2053 u8 8),(R (R Z5758 u100 100) u102 102),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u86 Z2792 86),Z6454,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u15 Z525 15),Z3739,(R Z7276 u82 82),(R u15 Z525 15)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5166,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R Z2214 u44 44),Z5849,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2991 u26 26),Z6622,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z737 15),Z4130,Z7424,(R u15 Z737 15)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5279 u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2400 u102 102),Z6070,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3166 127),(R Z6754 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,(R Z6955 u88 88),(R u65 Z65 65)⟩,⟨(R Z1046 u22 22),(R Z4518 u102 102),Z7665,(R Z1046 u22 22)⟩,⟨Z1930,(R Z5653 u100 100),Z1930,Z1930⟩,⟨Z2647,Z6318,Z2647,Z2647⟩⟩,⟨⟨(R u79 Z340 79),Z3619,Z7171,(R u79 Z340 79)⟩,⟨(R u90 Z1324 90),Z4722,Z7774,(R u90 Z1324 90)⟩,⟨Z2104,(R Z5776 u100 100),Z2104,Z2104⟩,⟨(R u127 Z2849 127),Z6510,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z3773,(R Z7311 u88 88),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1483,(R Z5213 u102 102),Z1483,Z1483⟩,⟨Z2329,(R Z5886 u82 82),Z2329,Z2329⟩,⟨Z3012,Z6663,Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4186,(R Z7503 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1737,Z5296,Z1737,Z1737⟩,⟨Z2494,(R Z6115 u88 88),Z2494,Z2494⟩,⟨Z3212,(R Z6795 u88 88),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,Z7009,(R u65 Z128 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z4554 u100 100) u102 102),Z7695,(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z1946,(R Z5710 u100 100),Z1946,Z1946⟩,⟨(R Z2696 u100 100),(R Z6364 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z415 1),Z3665,(R (R Z7204 u82 82) u88 88),(R u1 Z415 1)⟩,⟨Z1355,Z5098,(R (R Z7810 u44 44) u108 108),Z1355⟩,⟨Z2133,(R Z5797 u102 102),Z2133,Z2133⟩,⟨Z2888,Z6548,Z2888,Z2888⟩⟩,⟨⟨Z669,Z3832,Z7340,Z669⟩,⟨(R u90 Z1532 90),Z5245,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2353,Z5982,Z2353,Z2353⟩,⟨Z3073,(R (R Z6687 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨Z935,Z4230,(R (R (R Z7526 u44 44) u88 88) u108 108),Z935⟩,⟨Z1787,Z5451,Z1787,Z1787⟩,⟨(R u113 Z2529 113),Z6162,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3229,Z6844,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3261 127),Z6879,(R u65 Z19 65)⟩,⟨Z977,Z4342,(R Z7554 u88 88),Z977⟩,⟨Z1834,Z5486,Z1834,Z1834⟩,⟨(R u49 Z2549 49),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3522,(R Z7088 u88 88),(R u65 Z226 65)⟩,⟨Z1191,(R Z4602 u102 102),Z7733,Z1191⟩,⟨Z2031,Z5739,Z2031,Z2031⟩,⟨(R u113 Z2745 113),Z6416,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3703,(R Z7254 u82 82),(R u90 (R u76 Z488 76) 90)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5150 u100 100),(R (R Z7847 u44 44) u108 108),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2172,Z5828,Z2172,Z2172⟩,⟨(R u113 Z2953 113),Z6591,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z717,Z3880,(R (R Z7378 u44 44) u108 108),Z717⟩,⟨Z1606,Z5267,Z1606,Z1606⟩,⟨Z2380,Z6028,Z2380,Z2380⟩,⟨Z3124,Z6736,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3295 127),(R Z6910 u82 82),(R u1 Z36 1)⟩,⟨Z1005,Z4458,(R (R Z7638 u44 44) u108 108),Z1005⟩,⟨Z1911,(R Z5613 u100 100),Z1911,Z1911⟩,⟨(R u49 Z2609 49),(R (R Z6274 u44 44) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u86 (R u72 Z276 72) 86),Z3587,Z7151,(R u86 (R u72 Z276 72) 86)⟩,⟨(R u90 Z1264 90),Z4652,(R (R Z7754 u44 44) u108 108),(R u90 Z1264 90)⟩,⟨(R u72 Z2065 72),(R Z5763 u100 100),(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2806,Z6472,Z2806,Z2806⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3746,(R (R (R Z7285 u44 44) u82 82) u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1438,Z5177,Z1438,Z1438⟩,⟨(R Z2237 u108 108),Z5855,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2997,(R (R Z6633 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z749 79),Z4148,(R (R Z7448 u44 44) u108 108),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5283 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6083 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3194,(R Z6760 u82 82),Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z88,Z3351,Z6974,Z88⟩,⟨(R u86 Z1053 86),Z4528,Z7671,(R u86 Z1053 86)⟩,⟨Z1934,(R Z5669 u100 100),Z1934,Z1934⟩,⟨Z2666,(R (R Z6332 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u79 Z346 79),Z3635,(R Z7177 u82 82),(R u79 Z346 79)⟩,⟨(R u90 Z1333 90),Z5061,Z7783,(R u90 Z1333 90)⟩,⟨Z2110,(R Z5782 u100 100),Z2110,Z2110⟩,⟨Z2859,(R (R Z6516 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z621 15),Z3795,(R Z7316 u88 88),(R u15 Z621 15)⟩,⟨Z1495,Z5218,Z1495,Z1495⟩,⟨Z2339,(R (R Z5935 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u63 Z3037 63),Z6670,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4206,(R Z7509 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5301,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6134,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3217,(R Z6802 u88 88),Z3217,Z3217⟩⟩⟩,⟨⟨⟨Z141,Z3460,(R (R Z7017 u44 44) u108 108),Z141⟩,⟨Z1129,(R Z4564 u100 100),Z7705,Z1129⟩,⟨Z1978,(R Z5715 u100 100),Z1978,Z1978⟩,⟨Z2700,(R Z6378 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z424 1),Z3672,(R (R Z7211 u82 82) u88 88),(R u1 Z424 1)⟩,⟨Z1367,Z5116,(R (R Z7818 u44 44) u108 108),Z1367⟩,⟨Z2141,(R Z5802 u102 102),Z2141,Z2141⟩,⟨Z2899,Z6555,Z2899,Z2899⟩⟩,⟨⟨Z688,Z3849,Z7345,Z688⟩,⟨Z1536,Z5250,Z1536,Z1536⟩,⟨Z2357,Z5994,Z2357,Z2357⟩,⟨Z3093,Z6694,Z3093,Z3093⟩⟩,⟨⟨Z940,Z4238,(R Z7530 u88 88),Z940⟩,⟨Z1808,(R Z5455 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2533 113),(R Z6176 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3239 63),(R (R Z6851 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3267 63),Z6888,(R u65 Z23 65)⟩,⟨Z981,Z4360,(R (R (R Z7559 u44 44) u88 88) u108 108),Z981⟩,⟨(R Z1844 u44 44),Z5501,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2569 113),(R Z6220 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3540,(R Z7094 u88 88),(R u65 Z238 65)⟩,⟨(R (R Z1205 u8 8) u22 22),(R Z4610 u102 102),Z7737,(R (R Z1205 u8 8) u22 22)⟩,⟨Z2036,Z5749,Z2036,Z2036⟩,⟨Z2761,(R (R Z6430 u44 44) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z3716,(R Z7265 u82 82),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u90 Z1424 90),(R Z5156 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2182,Z5832,Z2182,Z2182⟩,⟨Z2961,Z6604,Z2961,Z2961⟩⟩,⟨⟨(R Z721 u80 80),Z3885,(R (R Z7389 u44 44) u108 108),(R Z721 u80 80)⟩,⟨Z1627,(R Z5271 u100 100),Z1627,Z1627⟩,⟨Z2387,(R Z6036 u82 82),Z2387,Z2387⟩,⟨(R u127 Z3151 127),Z6742,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3299 127),(R Z6918 u88 88),(R u1 Z40 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4476 u100 100),(R (R Z7647 u44 44) u108 108),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z1920 u102 102),(R Z5621 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2623 113),(R Z6294 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u86 (R u72 Z287 72) 86),Z3596,Z7157,(R u86 (R u72 Z287 72) 86)⟩,⟨(R u90 Z1271 90),Z4680,(R (R Z7761 u44 44) u108 108),(R u90 Z1271 90)⟩,⟨Z2083,(R Z5767 u100 100),Z2083,Z2083⟩,⟨(R u63 Z2815 63),Z6478,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3760,(R Z7293 u88 88),(R u79 Z555 79)⟩,⟨Z1456,Z5184,Z1456,Z1456⟩,⟨Z2295,Z5859,Z2295,Z2295⟩,⟨(R u90 Z3004 90),Z6642,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4156 u102 102),(R (R Z7474 u44 44) u108 108),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5287,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6091,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3198,Z6769,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3375,Z6980,(R u1 Z103 1)⟩,⟨Z1063,Z4538,(R (R Z7680 u44 44) u108 108),Z1063⟩,⟨Z1938,Z5692,Z1938,Z1938⟩,⟨Z2670,Z6342,Z2670,Z2670⟩⟩,⟨⟨(R u72 Z392 72),Z3642,(R (R (R Z7183 u44 44) u82 82) u108 108),(R u72 Z392 72)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5066,(R (R Z7790 u44 44) u108 108),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2116,(R Z5786 u100 100),Z2116,Z2116⟩,⟨Z2878,Z6534,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z646 79),Z3813,Z7321,(R u79 Z646 79)⟩,⟨Z1500,Z5235,Z1500,Z1500⟩,⟨Z2344,Z5954,Z2344,Z2344⟩,⟨(R u127 Z3051 127),(R (R Z6676 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z4214 u100 100),(R Z7515 u88 88),(R (R Z886 u22 22) u26 26)⟩,⟨Z1770,Z5307,Z1770,Z1770⟩,⟨(R u49 Z2514 49),Z6146,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3221,(R (R Z6824 u44 44) u108 108),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3489,(R (R Z7028 u44 44) u108 108),(R Z165 u12 12)⟩,⟨Z1135,(R Z4574 u100 100),(R (R Z7713 u44 44) u108 108),Z1135⟩,⟨Z2006,(R Z5720 u102 102),Z2006,Z2006⟩,⟨(R u49 Z2713 49),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3684,(R Z7228 u82 82),(R u65 Z440 65)⟩,⟨Z1388,Z5131,(R (R Z7825 u44 44) u108 108),Z1388⟩,⟨Z2145,(R Z5809 u102 102),Z2145,Z2145⟩,⟨(R Z2909 u88 88),Z6563,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z692,Z3860,Z7355,Z692⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5255,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2361,Z6007,Z2361,Z2361⟩,⟨Z3101,Z6703,Z3101,Z3101⟩⟩,⟨⟨Z964,Z4246,(R Z7536 u88 88),Z964⟩,⟨(R Z1813 u100 100),Z5463,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2537 113),(R Z6182 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3249 127),Z6860,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3254 127),Z6871,(R u1 Z4 1)⟩,⟨Z970,Z4322,(R Z7544 u88 88),Z970⟩,⟨Z1821,(R Z5469 u100 100),Z1821,Z1821⟩,⟨(R u49 Z2542 49),(R Z6202 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z3498,(R (R (R Z7048 u44 44) u82 82) u108 108),(R u76 (R u72 Z184 72) 76)⟩,⟨(R Z1176 u88 88),(R Z4588 u100 100),(R (R Z7723 u44 44) u108 108),(R Z1176 u88 88)⟩,⟨Z2016,Z5728,Z2016,Z2016⟩,⟨(R u113 Z2731 113),(R Z6395 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3691,(R Z7241 u82 82),(R u65 Z450 65)⟩,⟨Z1394,Z5141,(R (R Z7835 u44 44) u108 108),Z1394⟩,⟨Z2156,Z5817,Z2156,Z2156⟩,⟨(R u49 Z2921 49),Z6578,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z697,Z3868,(R (R Z7365 u44 44) u108 108),Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5260,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2366,Z6014,Z2366,Z2366⟩,⟨Z3115,Z6722,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3272 63),(R (R Z6896 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z986,(R Z4430 u100 100),(R (R Z7583 u44 44) u108 108),Z986⟩,⟨Z1879,(R Z5589 u102 102),Z1879,Z1879⟩,⟨(R Z2593 u82 82),(R Z6228 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨Z265,Z3559,Z7134,Z265⟩,⟨Z1251,(R Z4619 u102 102),(R (R Z7743 u44 44) u108 108),Z1251⟩,⟨Z2047,(R (R Z5755 u100 100) u102 102),Z2047,Z2047⟩,⟨(R Z2778 u22 22),Z6438,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u90 Z502 90),Z3735,(R (R (R Z7273 u44 44) u82 82) u108 108),(R u90 Z502 90)⟩,⟨(R u90 Z1431 90),(R Z5161 u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2188 u108 108),Z5845,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2987 u26 26),Z6616,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z732 15),Z3962,(R Z7407 u88 88),(R u15 Z732 15)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5276 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2397,Z6062,Z2397,Z2397⟩,⟨(R u127 Z3163 127),(R Z6748 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3320,(R Z6951 u88 88),(R u1 Z45 1)⟩,⟨Z1023,Z4511,Z7657,Z1023⟩,⟨Z1927,Z5639,Z1927,Z1927⟩,⟨(R u113 Z2635 113),Z6311,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3616,(R (R Z7166 u44 44) u108 108),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u90 Z1318 90),Z4710,Z7767,(R u90 Z1318 90)⟩,⟨Z2090,(R Z5773 u100 100),Z2090,Z2090⟩,⟨(R u127 Z2841 127),Z6492,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 Z605 76),Z3765,(R Z7308 u88 88),(R u76 Z605 76)⟩,⟨Z1478,Z5210,Z1478,Z1478⟩,⟨Z2326,Z5865,Z2326,Z2326⟩,⟨(R u90 Z3009 90),Z6658,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z762 15),Z4176,(R Z7498 u88 88),(R u15 Z762 15)⟩,⟨Z1734,Z5292,Z1734,Z1734⟩,⟨(R Z2477 u44 44),(R Z6103 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3208,Z6776,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3417,Z6997,(R u65 Z118 65)⟩,⟨(R u86 Z1122 86),Z4548,(R (R Z7692 u44 44) u108 108),(R u86 Z1122 86)⟩,⟨Z1943,Z5704,Z1943,Z1943⟩,⟨Z2691,(R Z6356 u88 88),Z2691,Z2691⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3658,(R Z7191 u82 82),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1344,Z5090,(R (R Z7803 u44 44) u108 108),Z1344⟩,⟨Z2128,(R Z5793 u102 102),Z2128,Z2128⟩,⟨Z2884,Z6542,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z658 79),Z3829,Z7334,(R u79 Z658 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5241,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2350,Z5970,Z2350,Z2350⟩,⟨(R u127 Z3063 127),(R (R Z6683 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z922,Z4224,(R Z7522 u88 88),Z922⟩,⟨Z1775,Z5312,Z1775,Z1775⟩,⟨(R u113 Z2526 113),Z6154,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3226,Z6841,Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3258 127),(R (R Z6876 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z974,(R Z4332 u100 100),(R Z7550 u88 88),Z974⟩,⟨Z1828,(R Z5479 u102 102),Z1828,Z1828⟩,⟨(R u49 Z2546 49),(R Z6211 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3517,Z7066,(R u1 Z213 1)⟩,⟨Z1181,(R Z4596 u102 102),Z7727,Z1181⟩,⟨Z2028,Z5736,Z2028,Z2028⟩,⟨(R u113 Z2739 113),Z6408,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3697,(R Z7250 u82 82),(R (R Z483 u12 12) u26 26)⟩,⟨Z1412,Z5147,(R (R Z7844 u44 44) u108 108),Z1412⟩,⟨Z2169,Z5824,Z2169,Z2169⟩,⟨(R u113 Z2946 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z714,Z3877,Z7374,Z714⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5264,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2375,Z6022,Z2375,Z2375⟩,⟨(R Z3121 u108 108),Z6729,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3292 127),(R (R Z6903 u82 82) u88 88),(R u65 Z32 65)⟩,⟨Z990,Z4448,Z7611,Z990⟩,⟨Z1894,Z5604,Z1894,Z1894⟩,⟨(R u49 Z2606 49),Z6255,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3575,Z7144,(R Z272 u22 22)⟩,⟨(R Z1259 u26 26),Z4632,Z7750,(R Z1259 u26 26)⟩,⟨(R Z2054 u8 8),(R (R Z5759 u100 100) u102 102),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u86 Z2794 86),Z6458,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u15 Z531 15),Z3741,(R (R (R Z7278 u44 44) u82 82) u108 108),(R u15 Z531 15)⟩,⟨(R u90 Z1435 90),Z5169,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2229,Z5850,Z2229,Z2229⟩,⟨Z2992,Z6623,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z741 15),Z4138,Z7426,(R u15 Z741 15)⟩,⟨Z1659,(R Z5280 u102 102),Z1659,Z1659⟩,⟨Z2401,Z6072,Z2401,Z2401⟩,⟨Z3175,(R Z6756 u82 82),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3326,(R Z6956 u88 88),(R u65 Z66 65)⟩,⟨(R Z1048 u22 22),(R Z4520 u102 102),(R (R Z7668 u44 44) u108 108),(R Z1048 u22 22)⟩,⟨Z1931,Z5656,Z1931,Z1931⟩,⟨Z2653,Z6328,Z2653,Z2653⟩⟩,⟨⟨(R u79 Z341 79),Z3620,Z7172,(R u79 Z341 79)⟩,⟨(R u90 Z1326 90),Z4726,(R (R Z7777 u44 44) u108 108),(R u90 Z1326 90)⟩,⟨Z2107,(R Z5779 u100 100),Z2107,Z2107⟩,⟨(R u127 Z2850 127),Z6512,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z3774,(R Z7312 u88 88),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨Z1490,Z5214,Z1490,Z1490⟩,⟨Z2330,Z5911,Z2330,Z2330⟩,⟨Z3018,Z6666,Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4194,(R Z7505 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1758,Z5297,Z1758,Z1758⟩,⟨(R (R Z2502 u80 80) u108 108),Z6118,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3213,(R Z6796 u88 88),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3452,(R (R Z7011 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z4556 u100 100) u102 102),Z7698,(R (R u86 Z1126 86) u88 88)⟩,⟨Z1948,(R Z5712 u100 100),Z1948,Z1948⟩,⟨(R Z2697 u100 100),(R Z6366 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u1 Z420 1),Z3666,(R (R Z7205 u82 82) u88 88),(R u1 Z420 1)⟩,⟨Z1356,Z5099,(R (R Z7811 u44 44) u108 108),Z1356⟩,⟨Z2134,(R Z5798 u102 102),Z2134,Z2134⟩,⟨Z2891,(R (R Z6550 u44 44) u108 108),Z2891,Z2891⟩⟩,⟨⟨Z671,Z3842,Z7341,Z671⟩,⟨(R u90 Z1533 90),Z5246,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2354,Z5990,Z2354,Z2354⟩,⟨Z3082,(R (R Z6688 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨Z937,Z4232,(R Z7527 u88 88),Z937⟩,⟨Z1788,Z5452,Z1788,Z1788⟩,⟨(R u113 Z2530 113),Z6163,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3232 63),Z6845,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3263 127),(R Z6884 u82 82),(R u65 Z20 65)⟩,⟨Z978,Z4350,(R Z7556 u88 88),Z978⟩,⟨Z1837,Z5490,Z1837,Z1837⟩,⟨(R u49 Z2550 49),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3524,(R (R (R Z7090 u44 44) u88 88) u108 108),(R u65 Z227 65)⟩,⟨Z1200,(R Z4604 u102 102),Z7734,Z1200⟩,⟨Z2032,Z5743,Z2032,Z2032⟩,⟨Z2753,Z6418,Z2753,Z2753⟩⟩,⟨⟨(R u76 Z489 76),Z3704,(R Z7255 u82 82),(R u76 Z489 76)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5152 u100 100),(R (R Z7848 u44 44) u108 108),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2179,Z5829,Z2179,Z2179⟩,⟨(R u113 Z2955 113),Z6594,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z718 u80 80),Z3881,Z7379,(R Z718 u80 80)⟩,⟨Z1617,(R (R Z5268 u100 100) u102 102),Z1617,Z1617⟩,⟨Z2381,Z6030,Z2381,Z2381⟩,⟨(R u63 Z3127 63),Z6737,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3296 127),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u1 Z37 1)⟩,⟨Z1006,Z4466,Z7643,Z1006⟩,⟨Z1912,(R Z5614 u100 100),Z1912,Z1912⟩,⟨(R u49 Z2610 49),(R (R Z6276 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3589,(R (R Z7153 u44 44) u108 108),(R u86 Z281 86)⟩,⟨(R u90 Z1265 90),Z4658,Z7755,(R u90 Z1265 90)⟩,⟨(R u72 Z2066 72),(R Z5764 u100 100),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u63 Z2808 63),(R (R Z6474 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3756,(R (R (R Z7286 u44 44) u82 82) u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1439 76),Z5178,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2238 u108 108),Z5856,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u90 Z2998 90),(R (R Z6634 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4150 u100 100),(R (R Z7469 u44 44) u108 108),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5284 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6084 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3195,(R Z6761 u82 82),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3352,Z6975,(R u1 Z91 1)⟩,⟨(R u86 Z1057 86),Z4532,(R (R Z7673 u44 44) u108 108),(R u86 Z1057 86)⟩,⟨Z1935,(R Z5671 u100 100),Z1935,Z1935⟩,⟨Z2667,Z6334,Z2667,Z2667⟩⟩,⟨⟨(R u72 Z380 72),Z3637,(R Z7178 u82 82),(R u72 Z380 72)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5062,(R (R Z7787 u44 44) u108 108),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2112,(R Z5783 u100 100),Z2112,Z2112⟩,⟨Z2871,Z6519,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z622 15),Z3799,(R Z7317 u88 88),(R u15 Z622 15)⟩,⟨Z1496,Z5219,Z1496,Z1496⟩,⟨Z2340,Z5939,Z2340,Z2340⟩,⟨(R u127 Z3045 127),Z6672,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4208,(R Z7512 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1762 u100 100),Z5302,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2509 49),Z6138,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3218,(R Z6803 u88 88),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3465,Z7020,(R (R Z162 u8 8) u12 12)⟩,⟨Z1130,(R Z4568 u100 100),(R (R Z7707 u44 44) u108 108),Z1130⟩,⟨Z2001,(R Z5716 u100 100),Z2001,Z2001⟩,⟨(R u49 Z2706 49),(R Z6379 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3680,(R (R Z7212 u82 82) u88 88),(R u1 Z426 1)⟩,⟨Z1369,Z5125,Z7820,Z1369⟩,⟨Z2142,(R Z5803 u102 102),Z2142,Z2142⟩,⟨Z2906,Z6558,Z2906,Z2906⟩⟩,⟨⟨Z689,Z3854,Z7346,Z689⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5251,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2358,Z5998,Z2358,Z2358⟩,⟨(R Z3094 u44 44),Z6695,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z941,Z4240,(R Z7532 u88 88),Z941⟩,⟨Z1809,Z5457,Z1809,Z1809⟩,⟨(R u113 Z2534 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3242 63),Z6853,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3268 63),Z6890,(R u65 Z24 65)⟩,⟨Z982,Z4362,(R (R (R Z7560 u44 44) u88 88) u108 108),Z982⟩,⟨Z1871,Z5503,Z1871,Z1871⟩,⟨(R u113 Z2570 113),(R Z6222 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3547,(R (R Z7113 u44 44) u108 108),(R u65 Z239 65)⟩,⟨(R (R Z1208 u8 8) u22 22),(R Z4611 u102 102),Z7738,(R (R Z1208 u8 8) u22 22)⟩,⟨Z2038,Z5750,Z2038,Z2038⟩,⟨Z2765,(R (R Z6431 u44 44) u108 108),Z2765,Z2765⟩⟩,⟨⟨(R u76 Z498 76),Z3719,(R (R (R Z7267 u44 44) u82 82) u108 108),(R u76 Z498 76)⟩,⟨(R u76 Z1426 76),(R Z5157 u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2183 u108 108),Z5839,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2965,Z6608,Z2965,Z2965⟩⟩,⟨⟨(R Z723 u80 80),Z3886,Z7393,(R Z723 u80 80)⟩,⟨Z1628,(R Z5272 u100 100),Z1628,Z1628⟩,⟨Z2390,Z6042,Z2390,Z2390⟩,⟨(R u127 Z3152 127),(R (R Z6743 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3300 127),Z6925,(R u1 Z41 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4478 u102 102),Z7649,(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z1922 u102 102),(R Z5623 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2624 113),(R Z6295 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3602,(R (R Z7158 u44 44) u108 108),(R u86 Z290 86)⟩,⟨Z1277,Z4688,(R (R Z7762 u44 44) u108 108),Z1277⟩,⟨Z2084,(R Z5769 u100 100),Z2084,Z2084⟩,⟨(R u63 Z2826 63),Z6479,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3761,Z7296,(R u79 Z556 79)⟩,⟨Z1464,Z5186,Z1464,Z1464⟩,⟨Z2300,Z5860,Z2300,Z2300⟩,⟨Z3005,Z6648,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z754 79),Z4162,(R (R Z7479 u44 44) u108 108),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5288,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6095,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3199,Z6771,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3376,(R (R Z6987 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z1075,Z4540,(R (R Z7681 u44 44) u108 108),Z1075⟩,⟨Z1939,Z5693,Z1939,Z1939⟩,⟨Z2671,Z6346,Z2671,Z2671⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3644,(R Z7184 u82 82),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5069,Z7792,(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2119,(R Z5788 u100 100),Z2119,Z2119⟩,⟨Z2880,Z6535,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z647 79),Z3817,Z7324,(R u79 Z647 79)⟩,⟨Z1503,Z5236,Z1503,Z1503⟩,⟨Z2345,Z5958,Z2345,Z2345⟩,⟨(R u127 Z3056 127),(R (R Z6678 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4216 u100 100),(R (R (R Z7517 u44 44) u88 88) u108 108),(R Z887 u22 22)⟩,⟨Z1771,Z5308,Z1771,Z1771⟩,⟨(R u49 Z2515 49),Z6147,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3222,Z6826,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z3491,(R (R Z7029 u44 44) u108 108),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1141,(R Z4576 u100 100),Z7714,Z1141⟩,⟨Z2007,(R Z5721 u102 102),Z2007,Z2007⟩,⟨(R u49 Z2717 49),(R Z6386 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3686,(R Z7229 u82 82),(R u65 Z441 65)⟩,⟨Z1389,Z5134,(R (R Z7826 u44 44) u108 108),Z1389⟩,⟨Z2146,(R Z5810 u102 102),Z2146,Z2146⟩,⟨(R Z2910 u88 88),Z6564,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z693,Z3861,(R (R Z7357 u44 44) u108 108),Z693⟩,⟨(R u90 Z1545 90),Z5256,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2362,Z6008,Z2362,Z2362⟩,⟨Z3106,Z6706,Z3106,Z3106⟩⟩,⟨⟨Z965,Z4248,(R Z7539 u88 88),Z965⟩,⟨(R Z1814 u100 100),(R (R Z5464 u100 100) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2538 113),(R Z6184 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3250 127),(R (R Z6864 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3255 127),Z6873,(R u1 Z5 1)⟩,⟨Z971,Z4326,(R (R (R Z7547 u44 44) u88 88) u108 108),Z971⟩,⟨Z1822,(R Z5470 u100 100),Z1822,Z1822⟩,⟨(R u49 Z2543 49),(R Z6203 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z194,Z3500,(R Z7051 u82 82),Z194⟩,⟨(R Z1177 u88 88),(R Z4590 u102 102),(R (R Z7724 u44 44) u108 108),(R Z1177 u88 88)⟩,⟨Z2024,Z5729,Z2024,Z2024⟩,⟨(R u113 Z2732 113),(R Z6396 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3692,(R (R (R Z7243 u44 44) u82 82) u108 108),(R u65 Z452 65)⟩,⟨Z1399,Z5144,(R (R Z7836 u44 44) u108 108),Z1399⟩,⟨(R Z2162 u44 44),Z5818,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u49 Z2932 49),Z6580,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z704,Z3873,Z7370,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5261,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2367,Z6015,Z2367,Z2367⟩,⟨(R Z3118 u108 108),Z6723,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3273 63),Z6899,(R u65 Z29 65)⟩,⟨Z987,(R Z4432 u100 100),Z7590,Z987⟩,⟨Z1891,(R Z5598 u100 100),Z1891,Z1891⟩,⟨Z2594,(R Z6230 u82 82),Z2594,Z2594⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z3561,Z7139,(R (R Z268 u8 8) u22 22)⟩,⟨Z1254,Z4622,Z7744,Z1254⟩,⟨Z2051,(R (R Z5756 u100 100) u102 102),Z2051,Z2051⟩,⟨(R u86 Z2783 86),Z6442,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u90 Z504 90),Z3737,(R Z7274 u82 82),(R u90 Z504 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5163 u102 102),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2189,Z5846,Z2189,Z2189⟩,⟨(R Z2989 u26 26),Z6618,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z734 15),Z4122,Z7412,(R u15 Z734 15)⟩,⟨(R Z1655 u80 80),(R Z5277 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2398 u102 102),Z6064,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3164 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3322,(R Z6952 u88 88),(R u65 Z62 65)⟩,⟨(R Z1044 u22 22),(R Z4514 u100 100),Z7660,(R Z1044 u22 22)⟩,⟨Z1928,Z5643,Z1928,Z1928⟩,⟨(R u113 Z2636 113),Z6312,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3617,Z7167,(R u79 (R u72 Z334 72) 79)⟩,⟨(R u90 Z1320 90),Z4714,(R (R Z7771 u44 44) u108 108),(R u90 Z1320 90)⟩,⟨Z2093,(R Z5774 u100 100),Z2093,Z2093⟩,⟨(R u127 Z2846 127),Z6494,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z3767,(R Z7309 u88 88),(R (R u76 Z612 76) u80 80)⟩,⟨Z1479,Z5211,Z1479,Z1479⟩,⟨Z2327,Z5866,Z2327,Z2327⟩,⟨(R u90 Z3010 90),Z6660,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z768 15),Z4178,(R Z7501 u88 88),(R u15 Z768 15)⟩,⟨Z1735,Z5294,Z1735,Z1735⟩,⟨Z2478,Z6110,Z2478,Z2478⟩,⟨Z3209,(R (R Z6788 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3418,Z6999,(R u65 Z126 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4550,Z7693,(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z1944,(R (R Z5708 u100 100) u102 102),Z1944,Z1944⟩,⟨(R Z2694 u100 100),(R Z6362 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z406,Z3661,(R (R (R Z7197 u44 44) u82 82) u108 108),Z406⟩,⟨Z1345,Z5091,(R (R Z7808 u44 44) u108 108),Z1345⟩,⟨Z2130,(R Z5795 u102 102),Z2130,Z2130⟩,⟨Z2885,Z6544,Z2885,Z2885⟩⟩,⟨⟨(R u79 Z659 79),Z3830,Z7336,(R u79 Z659 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5243,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2351,(R Z5974 u88 88),Z2351,Z2351⟩,⟨Z3068,(R (R Z6684 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨Z926,Z4226,(R Z7523 u88 88),Z926⟩,⟨Z1783,Z5436,Z1783,Z1783⟩,⟨(R u113 Z2527 113),Z6155,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3227,Z6842,Z3227,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3259 127),(R (R Z6877 u44 44) u108 108),(R u1 Z12 1)⟩,⟨Z975,(R Z4334 u102 102),(R Z7551 u88 88),Z975⟩,⟨Z1830,Z5484,Z1830,Z1830⟩,⟨(R u49 Z2547 49),(R Z6212 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3519,(R Z7084 u88 88),(R u65 Z221 65)⟩,⟨Z1187,(R Z4598 u102 102),Z7728,Z1187⟩,⟨Z2029,Z5737,Z2029,Z2029⟩,⟨(R u113 Z2743 113),Z6410,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3699,(R (R (R Z7252 u44 44) u82 82) u108 108),(R Z484 u26 26)⟩,⟨(R (R Z1415 u12 12) u26 26),(R (R Z5148 u100 100) u102 102),(R (R Z7845 u44 44) u108 108),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2170,Z5826,Z2170,Z2170⟩,⟨(R u113 Z2947 113),Z6586,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z715,Z3878,Z7375,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5265,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2377,Z6023,Z2377,Z2377⟩,⟨(R Z3122 u108 108),(R Z6731 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3293 127),(R Z6907 u82 82),(R u65 Z34 65)⟩,⟨Z995,Z4450,(R (R Z7623 u44 44) u108 108),Z995⟩,⟨Z1896,(R (R Z5608 u100 100) u102 102),Z1896,Z1896⟩,⟨(R u49 Z2607 49),Z6256,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z3579,(R (R Z7147 u44 44) u108 108),(R (R Z273 u8 8) u22 22)⟩,⟨(R Z1260 u26 26),Z4636,Z7751,(R Z1260 u26 26)⟩,⟨(R Z2055 u8 8),(R (R Z5760 u100 100) u102 102),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u86 Z2797 86),Z6462,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3743,(R (R (R Z7283 u44 44) u82 82) u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5173,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2230,Z5853,Z2230,Z2230⟩,⟨Z2994,Z6624,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z747 79),Z4142,Z7427,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5281 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6078,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3177,(R Z6757 u82 82),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,(R Z6957 u88 88),(R u65 Z68 65)⟩,⟨(R u86 Z1051 86),Z4522,Z7669,(R u86 Z1051 86)⟩,⟨Z1932,Z5659,Z1932,Z1932⟩,⟨Z2664,(R (R Z6330 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u79 Z343 79),Z3632,(R (R Z7174 u82 82) u88 88),(R u79 Z343 79)⟩,⟨(R u90 Z1327 90),Z5058,Z7779,(R u90 Z1327 90)⟩,⟨Z2108,(R Z5780 u100 100),Z2108,Z2108⟩,⟨(R u127 Z2852 127),(R (R Z6514 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z3793,(R Z7313 u88 88),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨Z1493,Z5215,Z1493,Z1493⟩,⟨Z2331,Z5915,Z2331,Z2331⟩,⟨(R u63 Z3024 63),Z6667,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4196,(R (R (R Z7507 u44 44) u88 88) u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5299,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6122,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3214,(R Z6799 u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3456,Z7012,(R u65 Z130 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4560 u100 100),(R (R Z7700 u44 44) u108 108),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z1950,(R Z5713 u100 100),Z1950,Z1950⟩,⟨(R Z2698 u100 100),(R Z6370 u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u1 Z421 1),Z3668,(R (R Z7208 u82 82) u88 88),(R u1 Z421 1)⟩,⟨Z1364,Z5101,Z7812,Z1364⟩,⟨Z2135,(R Z5800 u102 102),Z2135,Z2135⟩,⟨Z2896,(R (R Z6551 u44 44) u108 108),Z2896,Z2896⟩⟩,⟨⟨Z685,Z3847,Z7343,Z685⟩,⟨(R u86 Z1534 86),Z5247,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2355,Z5991,Z2355,Z2355⟩,⟨Z3086,Z6690,Z3086,Z3086⟩⟩,⟨⟨Z938,Z4234,(R Z7528 u88 88),Z938⟩,⟨Z1789,Z5453,Z1789,Z1789⟩,⟨(R u113 Z2531 113),Z6166,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3234 63),Z6847,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3264,Z6886,(R u65 Z21 65)⟩,⟨Z979,Z4354,(R (R (R Z7557 u44 44) u88 88) u108 108),Z979⟩,⟨(R Z1840 u44 44),Z5491,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2551 49),(R Z6218 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3525,(R Z7091 u88 88),(R u65 Z233 65)⟩,⟨(R (R Z1203 u8 8) u22 22),(R Z4606 u102 102),Z7735,(R (R Z1203 u8 8) u22 22)⟩,⟨Z2033,Z5747,Z2033,Z2033⟩,⟨Z2755,Z6420,Z2755,Z2755⟩⟩,⟨⟨(R u90 Z495 90),Z3706,(R Z7256 u82 82),(R u90 Z495 90)⟩,⟨(R u90 Z1422 90),(R Z5153 u100 100),Z7850,(R u90 Z1422 90)⟩,⟨Z2180,Z5830,Z2180,Z2180⟩,⟨(R u113 Z2956 113),Z6595,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z719 u80 80),Z3882,Z7380,(R Z719 u80 80)⟩,⟨Z1623,(R Z5269 u100 100),Z1623,Z1623⟩,⟨Z2384,(R Z6034 u82 82),Z2384,Z2384⟩,⟨(R u63 Z3128 63),Z6738,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3297 127),(R Z6914 u82 82),(R u1 Z38 1)⟩,⟨Z1016,Z4470,Z7644,Z1016⟩,⟨(R Z1918 u102 102),(R Z5615 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2621 113),Z6279,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3593,Z7155,(R u72 Z284 72)⟩,⟨(R u90 Z1267 90),Z4676,(R (R Z7759 u44 44) u108 108),(R u90 Z1267 90)⟩,⟨(R u72 Z2076 72),(R Z5765 u100 100),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u63 Z2811 63),(R (R Z6475 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3758,(R Z7288 u82 82),(R u79 Z550 79)⟩,⟨Z1447,Z5179,Z1447,Z1447⟩,⟨(R Z2240 u108 108),Z5857,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u90 Z3001 90),(R (R Z6636 u44 44) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4152 u100 100),Z7470,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5285,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6087,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3196,Z6767,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,(R (R Z6977 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u86 Z1058 86),Z4534,(R (R Z7678 u44 44) u108 108),(R u86 Z1058 86)⟩,⟨Z1936,(R Z5676 u102 102),Z1936,Z1936⟩,⟨Z2668,Z6335,Z2668,Z2668⟩⟩,⟨⟨(R u72 Z383 72),Z3639,(R Z7180 u82 82),(R u72 Z383 72)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5063 u100 100),(R (R Z7788 u44 44) u108 108),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2113,(R Z5784 u100 100),Z2113,Z2113⟩,⟨Z2872,Z6522,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z634 15),Z3800,(R Z7318 u88 88),(R u15 Z634 15)⟩,⟨Z1497,Z5220,Z1497,Z1497⟩,⟨Z2342,Z5943,Z2342,Z2342⟩,⟨(R u127 Z3049 127),(R (R Z6674 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4210,(R Z7513 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1763 u102 102),Z5303,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2510 49),Z6139,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3219,(R (R Z6813 u44 44) u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3467,(R (R Z7022 u44 44) u108 108),(R (R Z163 u8 8) u12 12)⟩,⟨Z1132,(R Z4570 u100 100),Z7708,Z1132⟩,⟨Z2002,(R Z5717 u102 102),Z2002,Z2002⟩,⟨(R u49 Z2707 49),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3682,(R (R Z7213 u82 82) u88 88),(R u65 Z434 65)⟩,⟨Z1375,Z5127,(R (R Z7823 u44 44) u108 108),Z1375⟩,⟨Z2143,(R Z5805 u102 102),Z2143,Z2143⟩,⟨(R Z2907 u88 88),Z6559,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z690,Z3858,Z7349,Z690⟩,⟨(R u90 Z1539 90),Z5252,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2359,Z5999,Z2359,Z2359⟩,⟨(R Z3096 u44 44),Z6700,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z948,Z4242,(R (R (R Z7534 u44 44) u88 88) u108 108),Z948⟩,⟨Z1811,Z5460,Z1811,Z1811⟩,⟨(R u113 Z2535 113),(R (R Z6179 u82 82) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3247 63),(R (R Z6858 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3269 63),Z6891,(R u65 Z25 65)⟩,⟨Z983,Z4366,(R Z7561 u88 88),Z983⟩,⟨Z1873,Z5504,Z1873,Z1873⟩,⟨(R u113 Z2572 113),(R Z6223 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z244,Z3553,(R (R Z7123 u44 44) u108 108),Z244⟩,⟨Z1235,(R Z4614 u102 102),Z7739,Z1235⟩,⟨Z2041,Z5751,Z2041,Z2041⟩,⟨Z2767,(R (R Z6432 u44 44) u108 108),Z2767,Z2767⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z3721,(R Z7268 u82 82),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u76 Z1428 76),(R Z5158 u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2184 u108 108),Z5840,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2968,(R (R Z6610 u44 44) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z727 15),Z3915,Z7395,(R u15 Z727 15)⟩,⟨Z1629,(R Z5273 u100 100),Z1629,Z1629⟩,⟨Z2393,(R Z6046 u88 88),Z2393,Z2393⟩,⟨(R u127 Z3153 127),Z6744,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3316,Z6929,(R u1 Z42 1)⟩,⟨(R Z1020 u82 82),Z4498,Z7650,(R Z1020 u82 82)⟩,⟨Z1923,Z5626,Z1923,Z1923⟩,⟨(R u113 Z2632 113),Z6298,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z300,Z3613,(R (R Z7163 u44 44) u108 108),Z300⟩,⟨Z1287,Z4694,Z7763,Z1287⟩,⟨Z2086,(R Z5770 u100 100),Z2086,Z2086⟩,⟨(R u127 Z2834 127),Z6482,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3762,Z7299,(R u79 Z557 79)⟩,⟨Z1465,Z5189,Z1465,Z1465⟩,⟨Z2312,Z5862,Z2312,Z2312⟩,⟨(R u90 Z3006 90),(R (R Z6654 u44 44) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z755 79),Z4164,(R Z7490 u88 88),(R u79 Z755 79)⟩,⟨Z1712,Z5289,Z1712,Z1712⟩,⟨Z2454,Z6096,Z2454,Z2454⟩,⟨Z3200,Z6772,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3378,Z6993,(R u65 Z115 65)⟩,⟨(R u86 Z1110 86),Z4542,Z7688,(R u86 Z1110 86)⟩,⟨Z1940,Z5694,Z1940,Z1940⟩,⟨Z2673,Z6348,Z2673,Z2673⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3652,(R Z7185 u82 82),(R (R u72 Z401 72) u80 80)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5070,(R (R Z7798 u44 44) u108 108),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2121,(R Z5789 u102 102),Z2121,Z2121⟩,⟨Z2881,Z6536,Z2881,Z2881⟩⟩,⟨⟨(R u79 Z648 79),Z3823,Z7330,(R u79 Z648 79)⟩,⟨Z1504,(R Z5237 u100 100),Z1504,Z1504⟩,⟨Z2347,Z5959,Z2347,Z2347⟩,⟨(R u127 Z3057 127),(R (R Z6679 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z888 u26 26),(R Z4218 u102 102),(R Z7518 u88 88),(R Z888 u26 26)⟩,⟨Z1772,Z5309,Z1772,Z1772⟩,⟨(R u49 Z2518 49),(R (R Z6150 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3223,(R (R Z6834 u44 44) u108 108),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3493,(R (R Z7030 u44 44) u108 108),(R u72 Z173 72)⟩,⟨Z1142,(R Z4578 u100 100),Z7715,Z1142⟩,⟨Z2009,(R Z5722 u102 102),Z2009,Z2009⟩,⟨(R u49 Z2718 49),(R Z6387 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3688,(R Z7231 u82 82),(R u65 Z446 65)⟩,⟨Z1390,Z5136,Z7828,Z1390⟩,⟨Z2153,(R Z5811 u102 102),Z2153,Z2153⟩,⟨(R Z2911 u88 88),Z6566,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z694,Z3863,Z7358,Z694⟩,⟨(R u86 Z1546 86),Z5257,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2363,(R (R Z6010 u44 44) u108 108),Z2363,Z2363⟩,⟨Z3108,Z6712,Z3108,Z3108⟩⟩,⟨⟨Z966,Z4250,(R (R (R Z7541 u44 44) u88 88) u108 108),Z966⟩,⟨(R Z1815 u100 100),(R Z5465 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2539 113),(R Z6194 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3251 127),Z6865,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3256 127),(R (R Z6874 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z972,Z4328,(R Z7548 u88 88),Z972⟩,⟨Z1824,(R Z5477 u102 102),Z1824,Z1824⟩,⟨(R u49 Z2544 49),(R Z6204 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3501,(R Z7052 u82 82),(R u1 Z200 1)⟩,⟨(R Z1179 u88 88),(R Z4592 u102 102),(R (R Z7725 u44 44) u108 108),(R Z1179 u88 88)⟩,⟨Z2025,Z5734,Z2025,Z2025⟩,⟨(R u113 Z2733 113),(R Z6398 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z455,Z3694,(R Z7244 u82 82),Z455⟩,⟨Z1401,Z5145,Z7840,Z1401⟩,⟨Z2167,Z5819,Z2167,Z2167⟩,⟨(R u113 Z2940 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z705,Z3874,Z7371,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5262,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2368,Z6018,Z2368,Z2368⟩,⟨Z3119,(R (R Z6726 u44 44) u108 108),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3274 63),Z6900,(R u65 Z30 65)⟩,⟨Z988,(R Z4434 u102 102),(R (R Z7592 u44 44) u108 108),Z988⟩,⟨Z1892,(R Z5599 u102 102),Z1892,Z1892⟩,⟨(R u49 Z2597 49),(R Z6232 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3572,(R (R Z7140 u44 44) u108 108),(R (R Z270 u8 8) u22 22)⟩,⟨(R Z1256 u26 26),Z4624,Z7746,(R Z1256 u26 26)⟩,⟨(R Z2052 u8 8),(R (R Z5757 u100 100) u102 102),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u86 Z2788 86),Z6444,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z512,Z3738,(R Z7275 u82 82),Z512⟩,⟨(R u90 Z1433 90),(R Z5164 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2212 u44 44),Z5848,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2990 u26 26),Z6619,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z735 15),Z4124,Z7423,(R u15 Z735 15)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5278 u102 102),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2399 u102 102),Z6066,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3165 127),(R Z6752 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3324,(R (R (R Z6954 u44 44) u88 88) u108 108),(R u65 Z63 65)⟩,⟨(R Z1045 u22 22),(R Z4516 u100 100),(R (R Z7662 u44 44) u108 108),(R Z1045 u22 22)⟩,⟨Z1929,Z5648,Z1929,Z1929⟩,⟨Z2645,Z6314,Z2645,Z2645⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3618,Z7170,(R u79 (R u72 Z335 72) 79)⟩,⟨(R u90 Z1321 90),Z4718,Z7772,(R u90 Z1321 90)⟩,⟨Z2096,(R Z5775 u100 100),Z2096,Z2096⟩,⟨(R u127 Z2847 127),Z6498,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z3771,(R Z7310 u88 88),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1481,(R Z5212 u100 100),Z1481,Z1481⟩,⟨Z2328,Z5883,Z2328,Z2328⟩,⟨(R u90 Z3011 90),Z6662,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z811,Z4180,(R Z7502 u88 88),Z811⟩,⟨Z1736,Z5295,Z1736,Z1736⟩,⟨(R Z2479 u44 44),(R Z6114 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3211,(R Z6794 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3420,(R (R Z7004 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4552,Z7694,(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z1945,(R Z5709 u100 100),Z1945,Z1945⟩,⟨Z2695,(R Z6363 u88 88),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z414 1),Z3663,(R (R Z7203 u82 82) u88 88),(R u1 Z414 1)⟩,⟨Z1350,Z5095,(R (R Z7809 u44 44) u108 108),Z1350⟩,⟨Z2131,(R Z5796 u102 102),Z2131,Z2131⟩,⟨Z2886,Z6546,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z660 79),Z3831,(R (R Z7338 u44 44) u108 108),(R u79 Z660 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5244,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2352,Z5978,Z2352,Z2352⟩,⟨Z3071,(R (R Z6686 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z934,Z4228,(R Z7524 u88 88),Z934⟩,⟨Z1786,Z5447,Z1786,Z1786⟩,⟨(R u113 Z2528 113),Z6158,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3228,(R (R Z6843 u44 44) u108 108),Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3260 127),Z6878,(R u1 Z18 1)⟩,⟨Z976,Z4338,(R (R (R Z7552 u44 44) u88 88) u108 108),Z976⟩,⟨Z1831,Z5485,Z1831,Z1831⟩,⟨(R u49 Z2548 49),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3521,(R Z7085 u88 88),(R u65 Z225 65)⟩,⟨Z1189,(R Z4600 u102 102),Z7730,Z1189⟩,⟨Z2030,Z5738,Z2030,Z2030⟩,⟨(R u113 Z2744 113),Z6414,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u76 Z486 76),Z3701,(R Z7253 u82 82),(R u76 Z486 76)⟩,⟨(R Z1416 u26 26),(R Z5149 u100 100),(R (R Z7846 u44 44) u108 108),(R Z1416 u26 26)⟩,⟨Z2171,Z5827,Z2171,Z2171⟩,⟨(R u113 Z2952 113),Z6590,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z716,Z3879,Z7376,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5266,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2378,Z6026,Z2378,Z2378⟩,⟨(R Z3123 u108 108),Z6735,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3294 127),(R Z6909 u82 82),Z35⟩,⟨Z1004,Z4454,Z7634,Z1004⟩,⟨Z1897,(R Z5610 u100 100),Z1897,Z1897⟩,⟨(R u49 Z2608 49),Z6272,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3585,Z7150,(R u72 Z275 72)⟩,⟨(R u90 Z1262 90),Z4646,Z7752,(R u90 Z1262 90)⟩,⟨Z2064,(R Z5761 u100 100),Z2064,Z2064⟩,⟨(R Z2800 u102 102),Z6470,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3745,(R (R (R Z7284 u44 44) u82 82) u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1437 76),Z5174,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2236 u108 108),Z5854,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u90 Z2995 90),Z6628,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z748 79),Z4146,(R (R Z7429 u44 44) u108 108),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5282 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6082 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3188,(R (R (R Z6759 u44 44) u82 82) u108 108),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3328,Z6972,(R u65 Z70 65)⟩,⟨(R u86 Z1052 86),Z4524,Z7670,(R u86 Z1052 86)⟩,⟨Z1933,(R (R Z5663 u100 100) u102 102),Z1933,Z1933⟩,⟨Z2665,(R (R Z6331 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u79 Z344 79),Z3633,(R Z7176 u82 82),(R u79 Z344 79)⟩,⟨(R u90 Z1330 90),Z5060,(R (R Z7782 u44 44) u108 108),(R u90 Z1330 90)⟩,⟨Z2109,(R Z5781 u100 100),Z2109,Z2109⟩,⟨Z2855,(R (R Z6515 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z618,Z3794,(R (R (R Z7315 u44 44) u88 88) u108 108),Z618⟩,⟨Z1494,Z5216,Z1494,Z1494⟩,⟨Z2338,Z5919,Z2338,Z2338⟩,⟨(R u63 Z3025 63),Z6668,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4202,(R Z7508 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5300,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2504 u80 80),Z6130,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3215,(R (R (R Z6801 u44 44) u88 88) u108 108),Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z139,Z3458,Z7014,Z139⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z4562 u100 100),Z7702,(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z1977,(R Z5714 u100 100),Z1977,Z1977⟩,⟨(R Z2699 u100 100),(R Z6372 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u1 Z423 1),Z3670,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u1 Z423 1)⟩,⟨Z1366,Z5115,Z7813,Z1366⟩,⟨Z2136,(R Z5801 u102 102),Z2136,Z2136⟩,⟨Z2897,(R (R Z6552 u44 44) u108 108),Z2897,Z2897⟩⟩,⟨⟨Z686,Z3848,Z7344,Z686⟩,⟨(R u86 Z1535 86),(R Z5248 u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2356,Z5992,Z2356,Z2356⟩,⟨(R Z3092 u44 44),Z6691,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z939,Z4236,(R Z7529 u88 88),Z939⟩,⟨Z1791,(R Z5454 u100 100),Z1791,Z1791⟩,⟨(R u113 Z2532 113),(R Z6174 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3235 63),Z6849,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3266 63),(R Z6887 u88 88),(R u65 Z22 65)⟩,⟨Z980,Z4358,(R (R (R Z7558 u44 44) u88 88) u108 108),Z980⟩,⟨(R Z1843 u44 44),Z5499,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2568 113),(R Z6219 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3536,(R Z7092 u88 88),(R u65 Z237 65)⟩,⟨(R Z1204 u22 22),(R Z4608 u102 102),(R (R Z7736 u44 44) u108 108),(R Z1204 u22 22)⟩,⟨Z2035,Z5748,Z2035,Z2035⟩,⟨Z2756,Z6424,Z2756,Z2756⟩⟩,⟨⟨(R u76 Z496 76),Z3710,(R (R (R Z7260 u44 44) u82 82) u108 108),(R u76 Z496 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5154 u100 100),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2181,Z5831,Z2181,Z2181⟩,⟨(R u113 Z2958 113),Z6598,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z720 u80 80),Z3883,(R (R Z7388 u44 44) u108 108),(R Z720 u80 80)⟩,⟨Z1624,(R Z5270 u100 100),Z1624,Z1624⟩,⟨Z2386,(R Z6035 u82 82),Z2386,Z2386⟩,⟨(R u63 Z3140 63),Z6740,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3298 127),(R Z6915 u82 82),(R u1 Z39 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4472,Z7645,(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z1919 u102 102),(R Z5617 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2622 113),Z6283,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u86 (R u72 Z285 72) 86),Z3595,Z7156,(R u86 (R u72 Z285 72) 86)⟩,⟨(R u90 Z1268 90),Z4678,(R (R Z7760 u44 44) u108 108),(R u90 Z1268 90)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5766 u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u63 Z2814 63),(R (R Z6476 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3759,(R Z7290 u82 82),(R u79 Z551 79)⟩,⟨Z1452,Z5183,Z1452,Z1452⟩,⟨Z2241,Z5858,Z2241,Z2241⟩,⟨Z3003,Z6638,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z752 79),(R Z4154 u102 102),Z7471,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5286,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6090,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3197,Z6768,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3372,Z6978,(R u1 Z101 1)⟩,⟨(R u86 Z1059 86),Z4536,(R (R Z7679 u44 44) u108 108),(R u86 Z1059 86)⟩,⟨Z1937,Z5689,Z1937,Z1937⟩,⟨Z2669,Z6338,Z2669,Z2669⟩⟩,⟨⟨(R u72 Z386 72),Z3641,(R Z7181 u82 82),(R u72 Z386 72)⟩,⟨(R u90 Z1337 90),(R Z5064 u102 102),(R (R Z7789 u44 44) u108 108),(R u90 Z1337 90)⟩,⟨Z2115,(R Z5785 u100 100),Z2115,Z2115⟩,⟨Z2875,Z6530,Z2875,Z2875⟩⟩,⟨⟨(R u79 Z645 79),Z3810,(R Z7319 u88 88),(R u79 Z645 79)⟩,⟨Z1499,Z5221,Z1499,Z1499⟩,⟨Z2343,Z5947,Z2343,Z2343⟩,⟨(R u127 Z3050 127),(R (R Z6675 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4212,(R Z7514 u88 88),(R (R Z885 u22 22) u26 26)⟩,⟨Z1765,Z5304,Z1765,Z1765⟩,⟨(R u49 Z2511 49),Z6142,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3220,Z6815,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3488,(R (R Z7027 u44 44) u108 108),(R Z164 u8 8)⟩,⟨Z1133,(R Z4572 u100 100),Z7710,Z1133⟩,⟨Z2004,(R Z5718 u102 102),Z2004,Z2004⟩,⟨(R u49 Z2712 49),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3683,(R (R (R Z7222 u44 44) u82 82) u108 108),(R u65 Z437 65)⟩,⟨Z1376,(R Z5128 u100 100),(R (R Z7824 u44 44) u108 108),Z1376⟩,⟨Z2144,(R Z5807 u102 102),Z2144,Z2144⟩,⟨(R Z2908 u88 88),Z6562,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z691,Z3859,Z7351,Z691⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5254,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2360,Z6006,Z2360,Z2360⟩,⟨Z3099,Z6702,Z3099,Z3099⟩⟩,⟨⟨Z963,Z4244,(R Z7535 u88 88),Z963⟩,⟨(R Z1812 u100 100),Z5462,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2536 113),(R (R Z6180 u82 82) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3248 127),Z6859,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3270 63),Z6892,(R u65 Z26 65)⟩,⟨Z984,Z4426,(R Z7565 u88 88),Z984⟩,⟨Z1874,Z5506,Z1874,Z1874⟩,⟨(R u113 Z2573 113),(R Z6226 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z247,Z3555,Z7128,Z247⟩,⟨Z1247,(R Z4616 u102 102),Z7741,Z1247⟩,⟨Z2042,(R (R Z5753 u100 100) u102 102),Z2042,Z2042⟩,⟨(R Z2775 u22 22),Z6434,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u76 Z500 76),Z3722,(R Z7269 u82 82),(R u76 Z500 76)⟩,⟨Z1429,(R Z5159 u102 102),Z1429,Z1429⟩,⟨(R Z2185 u108 108),Z5842,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2976,(R (R Z6611 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z728 15),Z3930,(R Z7400 u88 88),(R u15 Z728 15)⟩,⟨Z1630,(R Z5274 u100 100),Z1630,Z1630⟩,⟨(R Z2395 u102 102),Z6050,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3154 127),Z6746,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3317,(R Z6948 u88 88),(R u1 Z43 1)⟩,⟨(R Z1021 u88 88),Z4502,Z7653,(R Z1021 u88 88)⟩,⟨Z1925,Z5636,Z1925,Z1925⟩,⟨(R u113 Z2633 113),Z6300,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3614,(R (R Z7164 u44 44) u108 108),(R u15 Z320 15)⟩,⟨(R u90 Z1315 90),Z4696,Z7764,(R u90 Z1315 90)⟩,⟨Z2087,(R Z5771 u100 100),Z2087,Z2087⟩,⟨(R u127 Z2837 127),Z6486,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z593 76),Z3763,Z7305,(R u76 Z593 76)⟩,⟨Z1470,Z5190,Z1470,Z1470⟩,⟨Z2318,Z5863,Z2318,Z2318⟩,⟨(R u90 Z3007 90),(R (R Z6655 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z4170,(R Z7494 u88 88),(R (R u79 Z757 79) u80 80)⟩,⟨Z1723,Z5290,Z1723,Z1723⟩,⟨(R Z2475 u44 44),Z6098,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3201,(R (R Z6774 u44 44) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3380,Z6994,(R u65 Z116 65)⟩,⟨(R u86 Z1111 86),Z4544,Z7689,(R u86 Z1111 86)⟩,⟨Z1941,Z5698,Z1941,Z1941⟩,⟨Z2678,(R Z6350 u88 88),Z2678,Z2678⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3654,(R Z7186 u82 82),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1341,Z5071,Z7799,Z1341⟩,⟨Z2122,(R Z5791 u102 102),Z2122,Z2122⟩,⟨Z2882,Z6539,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z656 79),Z3826,Z7332,(R u79 Z656 79)⟩,⟨Z1510,(R Z5238 u102 102),Z1510,Z1510⟩,⟨Z2348,(R Z5962 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3061 127),(R (R Z6680 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z4220 u102 102),(R Z7519 u88 88),(R (R Z889 u22 22) u26 26)⟩,⟨Z1773,Z5310,Z1773,Z1773⟩,⟨(R u49 Z2524 49),(R (R Z6151 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3224,Z6835,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z3495,Z7032,(R u76 (R u72 Z178 72) 76)⟩,⟨Z1154,(R Z4580 u100 100),Z7716,Z1154⟩,⟨Z2010,(R Z5723 u102 102),Z2010,Z2010⟩,⟨(R u49 Z2719 49),(R Z6390 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3689,(R (R (R Z7233 u44 44) u82 82) u108 108),(R u65 Z447 65)⟩,⟨Z1392,(R Z5138 u100 100),(R (R Z7833 u44 44) u108 108),Z1392⟩,⟨Z2154,(R Z5813 u102 102),Z2154,Z2154⟩,⟨Z2912,Z6568,Z2912,Z2912⟩⟩,⟨⟨Z695,Z3864,Z7359,Z695⟩,⟨Z1553,(R Z5258 u100 100),Z1553,Z1553⟩,⟨Z2364,(R (R Z6011 u44 44) u108 108),Z2364,Z2364⟩,⟨Z3110,Z6713,Z3110,Z3110⟩⟩,⟨⟨Z967,Z4252,(R Z7542 u88 88),Z967⟩,⟨Z1817,(R Z5466 u100 100),Z1817,Z1817⟩,⟨(R u113 Z2540 113),(R Z6196 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3252 127),Z6866,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35936 ok35936)
