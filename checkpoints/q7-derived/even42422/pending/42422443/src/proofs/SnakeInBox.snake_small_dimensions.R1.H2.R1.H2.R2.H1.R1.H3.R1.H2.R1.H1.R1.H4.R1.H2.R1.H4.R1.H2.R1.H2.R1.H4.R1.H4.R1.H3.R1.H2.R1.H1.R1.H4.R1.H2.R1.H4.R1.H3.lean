import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s25428 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954876383787122766) (lf 57349) (lf 57349)) (node (lf 819750800901554310) (lf 1062926485121916940) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728595) (lf 8560280119092047478796) (lf 1728595) (lf 1728595)) (node (lf 1007711) (lf 1044932977064640562) (lf 1007711) (lf 1007711))) (node (node (lf 9731907717) (lf 7822347307946563190800) (lf 9731907717) (lf 9731907717)) (node (lf 129753983254668) (lf 990907373118521426) (lf 129753983254668) (lf 129753983254668)) (node (lf 67626206978131) (lf 8707745989688981749780) (lf 67626206978131) (lf 67626206978131)) (node (lf 3178821) (lf 8560199085085080240196) (lf 3178821) (lf 3178821))) (node (node (lf 1204243) (lf 819749698234925100) (lf 1204243) (lf 1204243)) (node (lf 12282405017) (lf 8560054936911655288840) (lf 12282405017) (lf 12282405017)) (node (lf 7852564549) (lf 8560199067492894195748) (lf 7852564549) (lf 7852564549)) (lf 3342709)) (node (node (lf 6107127827) (lf 927841587118587958) (lf 6107127827) (lf 6107127827)) (node (lf 1044949476048404616) (lf 8559955859918876213260) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 62129856946257) (lf 1098971775351881770) (lf 62129856946257) (lf 62129856946257)) (lf 963877534184423468))) (node (node (node (lf 1204363) (lf 117660831383638) (lf 1204363) (lf 1204363)) (node (lf 1333122667527847972) (lf 990882084351082532) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 133605361344659) (lf 747678906030800916) (lf 133605361344659) (lf 133605361344659)) (node (lf 3326217) (lf 8117504239017405317170) (lf 3326217) (lf 3326217))) (node (node (lf 13624500363) (lf 6641602569237720039448) (lf 13624500363) (lf 13624500363)) (node (lf 3288702993) (lf 630578718649188360) (lf 3288702993) (lf 3288702993)) (node (lf 53332555817045) (lf 8707908119275567382548) (lf 53332555817045) (lf 53332555817045)) (node (lf 3359055) (lf 9003074065242245660740) (lf 3359055) (lf 3359055))) (node (node (lf 29138736029701) (lf 94566053969964) (lf 29138736029701) (lf 29138736029701)) (node (lf 68723570860085) (lf 7453286321284087955464) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274535) (lf 801731996492890150) (lf 7047274535) (lf 7047274535)) (lf 3441023)) (node (node (lf 14765211796) (lf 954876378217087054) (lf 14765211796) (lf 14765211796)) (node (lf 7315529803) (lf 7674593209172499939340) (lf 7315529803) (lf 7315529803)) (node (lf 16443662515) (lf 936846584397054000) (lf 16443662515) (lf 16443662515)) (lf 837765199141748782))) (node (node (node (lf 10000343173) (lf 7822104113566684741648) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 97862910705714) (lf 1417261) (lf 1417261)) (node (lf 14832804051) (lf 801722100888240148) (lf 14832804051) (lf 14832804051)) (node (lf 3178789) (lf 1044942872669356092) (lf 3178789) (lf 3178789))) (node (node (lf 1140973575) (lf 7822239225953552613400) (lf 1140973575) (lf 1140973575)) (node (lf 8929061900174174208146) (lf 7748299118475156291592) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12986944728738600452128) (lf 9002776810074652622884) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391835) (lf 8560235120479169036368) (lf 3391835) (lf 3391835))) (node (node (lf 7822230218758660702340) (lf 954858786836348974) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1663171) (lf 7748515291257270468616) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 1044926379994873894) (lf 7449976939) (lf 7449976939)) (lf 981891930814890000)) (node (node (lf 1269903) (lf 116556286525524) (lf 1269903) (lf 1269903)) (node (lf 7315431437) (lf 1044912086343614476) (lf 7315431437) (lf 7315431437)) (node (lf 134706416615636) (lf 945863679390810160) (lf 134706416615636) (lf 134706416615636)) (lf 837768497676632116))) (node (node (node (lf 13355786375) (lf 6641611572038928285712) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416781) (lf 990899676537126980) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510330671253) (lf 8117369114535909539860) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277107) (lf 1062964968028782652) (lf 3277107) (lf 3277107))) (node (node (lf 26939175837705) (lf 83571206193176) (lf 26939175837705) (lf 26939175837705)) (node (lf 99517816152213) (lf 6272640657369000624136) (lf 99517816152213) (lf 99517816152213)) (node (lf 1892515) (lf 882795691481989156) (lf 1892515) (lf 1892515)) (lf 3309923)) (node (node (lf 7896026202252887867526) (lf 8043735278220454035508) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1630405) (lf 8560280116893024223240) (lf 1630405) (lf 1630405)) (node (lf 7584194605) (lf 9002947947960004640806) (lf 7584194605) (lf 7584194605)) (lf 963877532842246168)) (node (node (lf 3020201989) (lf 891787499385962504) (lf 3020201989) (lf 3020201989)) (node (lf 114363102445710) (lf 7674728317161321299980) (lf 114363102445710) (lf 114363102445710)) (node (lf 8389615675) (lf 1062963868517138480) (lf 8389615675) (lf 8389615675)) (lf 954870335600754742)))) (node (node (node (node (lf 155655) (lf 113262784675918) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 891794096455729172) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63228026200147) (lf 9003074034455920082956) (lf 63228026200147) (lf 63228026200147)) (node (lf 3162371) (lf 7674728338052042227762) (lf 3162371) (lf 3162371))) (node (node (lf 2885787659) (lf 927820696397660176) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122169870) (lf 1044956066809110620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 104576584825608357357961290) (lf 8560199058696801173524) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3342661) (lf 8560226106682844512324) (lf 3342661) (lf 3342661))) (node (node (lf 5570453523) (lf 927836087681400876) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 74770817613832) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 8707800041680603316260) (lf 16443580645) (lf 16443580645)) (lf 3424633)) (node (node (lf 1269899) (lf 100063075106870) (lf 1269899) (lf 1269899)) (node (lf 7181393995) (lf 6272631652368769122316) (lf 7181393995) (lf 7181393995)) (node (lf 62129454063665) (lf 7748515309948968140842) (lf 62129454063665) (lf 62129454063665)) (lf 94568939651116))) (node (node (node (lf 1089541) (lf 119859854639194) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 990883183862710310) (lf 58827831877675) (lf 58827831877675)) (node (lf 8929206032956583854226) (lf 8560036929110215540756) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3178773) (lf 8560235103986494619698) (lf 3178773) (lf 3178773))) (node (node (lf 3020038157) (lf 774702705234247704) (lf 3020038157) (lf 3020038157)) (node (lf 1466419) (lf 7674476113383164837896) (lf 1466419) (lf 1466419)) (node (lf 8389369947) (lf 747687702123823140) (lf 8389369947) (lf 8389369947)) (node (lf 3539279) (lf 8117504252211544850506) (lf 3539279) (lf 3539279))) (node (node (lf 10182981059645284720658) (lf 810743597954924590) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 11658900734477227950124) (lf 8560090965708674318344) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15638257863) (lf 936839987327270950) (lf 15638257863) (lf 15638257863)) (lf 95668450910254)) (node (node (lf 270351) (lf 113257751511118) (lf 270351) (lf 270351)) (node (lf 5033730061) (lf 765688906493804556) (lf 5033730061) (lf 5033730061)) (node (lf 66528306159701) (lf 1062947375842476080) (lf 66528306159701) (lf 66528306159701)) (lf 963865988708352046))) (node (node (node (lf 11074117765) (lf 684626316519211024) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416811) (lf 1062947375842844722) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510330785989) (lf 909808493555744788) (lf 121510330785989) (lf 121510330785989)) (node (lf 3424553) (lf 945864778902454332) (lf 3424553) (lf 3424553))) (node (node (lf 5301723143) (lf 927825093638864920) (lf 5301723143) (lf 5301723143)) (node (lf 33538661834773) (lf 9002677715489687502856) (lf 33538661834773) (lf 33538661834773)) (node (lf 843877) (lf 891802890870849572) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 9003002014245277368400) (lf 3318163) (lf 3318163))) (node (node (lf 3691192343) (lf 95665834033198) (lf 3691192343) (lf 3691192343)) (node (lf 1026937276495052932) (lf 9002893888271801679880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181262891) (lf 7674728331454972461094) (lf 7181262891) (lf 7181262891)) (lf 107212048400400)) (node (node (lf 6509830169) (lf 117656066457686) (lf 6509830169) (lf 6509830169)) (node (lf 12249124504285802430476) (lf 7305712370893166362636) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1103514964915290292) (lf 1098986069003108400) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 963877534721294388))) (node (node (node (lf 13355901063) (lf 7895990169053459496976) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723149) (lf 909835982755938374) (lf 59927477723149) (lf 59927477723149)) (node (lf 12618104422856248672278) (lf 909808493555843092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3408183) (lf 1098999263142838332) (lf 3408183) (lf 3408183))) (node (node (lf 82209907356971112272592904) (lf 783720899605282860) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443154581) (lf 7453232278088559411208) (lf 16443154581) (lf 16443154581)) (node (lf 1990851) (lf 1062939679261163556) (lf 1990851) (lf 1990851)) (lf 3244397)) (node (node (lf 1261025489527685140) (lf 963869284357554228) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1630345) (lf 9003056017858387312648) (lf 1630345) (lf 1630345)) (node (lf 130307833233580) (lf 9003056034351061729318) (lf 130307833233580) (lf 130307833233580)) (lf 107212585238552)) (node (node (lf 125906229502117) (lf 1098953083654234120) (lf 125906229502117) (lf 125906229502117)) (node (lf 7583965263) (lf 8707745985290935238668) (lf 7583965263) (lf 7583965263)) (node (lf 68727732084797) (lf 1062964968028782640) (lf 68727732084797) (lf 68727732084797)) (lf 100066497790006)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981901280086278228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653833) (lf 1044916484390510612) (lf 3288653833) (lf 3288653833)) (node (lf 102158438020456222141603906) (lf 738671706776043540) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 3227907) (lf 9002893911361545863218) (lf 3227907) (lf 3227907))) (node (node (lf 9597722763) (lf 981863890047156240) (lf 9597722763) (lf 9597722763)) (node (lf 11745444006) (lf 1099005860212703327) (lf 11745444006) (lf 11745444006)) (node (lf 121510733373595) (lf 8707800032884510294036) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260743) (lf 8560235113882099269700) (lf 3260743) (lf 3260743))) (node (node (lf 14161191059) (lf 954857687056285740) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 936823494652854280) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906676933) (lf 8707854084876131860516) (lf 15906676933) (lf 15906676933)) (lf 3187075)) (node (node (lf 14698111123) (lf 954865382027067450) (lf 14698111123) (lf 14698111123)) (node (lf 99740291233317385788735498) (lf 7453223273088327909388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577312605488242360368) (lf 8117504234619358806058) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 107213927415852))) (node (node (node (lf 4630585349) (lf 13087244384) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 945849386612178986) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132995624981) (lf 6567806583544469602324) (lf 51132995624981) (lf 51132995624981)) (node (lf 3375385) (lf 8707854092572713254962) (lf 3375385) (lf 3375385))) (node (node (lf 11610988683) (lf 7822203197156533583896) (lf 11610988683) (lf 11610988683)) (node (lf 92487031301390908245950482) (lf 8707493781512778776584) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389369941) (lf 8117315080136474017828) (lf 8389369941) (lf 8389369941)) (node (lf 3195219) (lf 9002956974950468698186) (lf 3195219) (lf 3195219))) (node (node (lf 12147925139) (lf 819750797209681966) (lf 12147925139) (lf 12147925139)) (node (lf 516143) (lf 909801896486076424) (lf 516143) (lf 516143)) (node (lf 66528037642343) (lf 1062940778772693030) (lf 66528037642343) (lf 66528037642343)) (lf 119859854393379)) (node (node (lf 221199) (lf 113258020143182) (lf 221199) (lf 221199)) (node (lf 6241787973) (lf 801717702841729036) (lf 6241787973) (lf 6241787973)) (node (lf 68727597867061) (lf 115454224334896) (lf 68727597867061) (lf 68727597867061)) (lf 107214061436974))) (node (node (node (lf 13221798021) (lf 6862963493724590800912) (lf 13221798021) (lf 13221798021)) (node (lf 33538124898317) (lf 115455096930364) (lf 33538124898317) (lf 33538124898317)) (node (lf 134704470319253) (lf 1044916484390125588) (lf 134704470319253) (lf 134704470319253)) (node (lf 3260715) (lf 1044946171204288572) (lf 3260715) (lf 3260715))) (node (node (lf 11745239183) (lf 954846692208443416) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412501) (lf 738665109706276872) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892581) (lf 990882084149395492) (lf 1892581) (lf 1892581)) (node (lf 3473761) (lf 8707854110164899299410) (lf 3473761) (lf 3473761))) (node (node (lf 10268893319) (lf 7600896326860307644468) (lf 10268893319) (lf 10268893319)) (node (lf 12027736546106338197510) (lf 8707773004689676255240) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 9002893904764476096550) (lf 1941613) (lf 1941613)) (lf 878297595049787416)) (node (node (lf 352291) (lf 8322416736) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465358) (lf 882782497342455820) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147479) (lf 936859778536783920) (lf 8121147479) (lf 8121147479)) (lf 98964099989539))) (node (node (node (lf 13745036271623) (lf 783705508321542160) (lf 13745036271623) (lf 13745036271623)) (node (lf 95119232770189) (lf 1062958370959122502) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134423) (lf 1062930883168141332) (lf 14430134423) (lf 14430134423)) (node (lf 3359035) (lf 7453376426261984362564) (lf 3359035) (lf 3359035))) (node (node (lf 79724190736521) (lf 7822230229749414133804) (lf 79724190736521) (lf 79724190736521)) (node (lf 30239992635415) (lf 8560036922513145774088) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876069) (lf 7748515306650433257508) (lf 1876069) (lf 1876069)) (lf 3375473)) (node (node (lf 84122774184073) (lf 981883683135504436) (lf 84122774184073) (lf 84122774184073)) (node (lf 14027366537) (lf 6567707499954620760076) (lf 14027366537) (lf 14027366537)) (node (lf 15906668716) (lf 936842186350526506) (lf 15906668716) (lf 15906668716)) (lf 878300894926897196)) (node (node (lf 1026919682161262724) (lf 765688908842614796) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 62127843434513) (lf 8560199054298754662412) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727329235005) (lf 1098999263142838320) (lf 68727329235005) (lf 68727329235005)) (lf 954870335869190202)))) (node (node (node (node (lf 1597573) (lf 116561319788628) (lf 1597573) (lf 1597573)) (node (lf 7046832165) (lf 882795693293994020) (lf 7046832165) (lf 7046832165)) (node (lf 102158438020456222074355730) (lf 8117306064141126238228) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 3318163) (lf 8707755013380910923826) (lf 3318163) (lf 3318163))) (node (node (lf 11476787339) (lf 79173159485456) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688749) (lf 6124949611188743929864) (lf 62125695688749) (lf 62125695688749)) (node (lf 120960977617050) (lf 9002956945263654748180) (lf 120960977617050) (lf 120960977617050)) (node (lf 3195211) (lf 8707854102468317904964) (lf 3195211) (lf 3195211))) (node (node (lf 14161240211) (lf 963864886311043116) (lf 14161240211) (lf 14161240211)) (node (lf 12550815914) (lf 1062924286098276360) (lf 12550815914) (lf 12550815914)) (node (lf 15369543845) (lf 765703199339659302) (lf 15369543845) (lf 15369543845)) (lf 3441021)) (node (node (lf 14832328853) (lf 102262635233338) (lf 14832328853) (lf 14832328853)) (node (lf 1053962173196812426) (lf 6272640659568023879692) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679219) (lf 8707908131370195288106) (lf 7852679219) (lf 7852679219)) (lf 810743601377476654))) (node (node (node (lf 2483200005) (lf 13087244408) (lf 2483200005) (lf 2483200005)) (node (lf 8633913991695816810658) (lf 115455096930352) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327672045637) (lf 7674611227969055965204) (lf 64327672045637) (lf 64327672045637)) (node (lf 3244315) (lf 909834881834975292) (lf 3244315) (lf 3244315))) (node (node (lf 11610988677) (lf 7822230218754297856024) (lf 11610988677) (lf 11610988677)) (node (lf 102816619585683) (lf 666607514862911496) (lf 102816619585683) (lf 102816619585683)) (node (lf 778331) (lf 765702099828031524) (lf 778331) (lf 778331)) (node (lf 3408215) (lf 8707908148962381332554) (lf 3408215) (lf 3408215))) (node (node (lf 14295441557) (lf 927837188266770478) (lf 14295441557) (lf 14295441557)) (node (lf 614467) (lf 1062924286098374664) (lf 614467) (lf 614467)) (node (lf 8121098345) (lf 8560090982201348735014) (lf 8121098345) (lf 8121098345)) (lf 878301992559493136)) (node (node (lf 778263) (lf 981901275321548884) (lf 778263) (lf 778263)) (node (lf 6241787917) (lf 909804095509233676) (lf 6241787917) (lf 6241787917)) (node (lf 112434676557187077582389300) (lf 134148203708464) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 107214061633582))) (node (node (node (lf 4764803079) (lf 774698307187736592) (lf 4764803079) (lf 4764803079)) (node (lf 26941055082509) (lf 909834881834975295) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443416773) (lf 7231925398996240449556) (lf 16443416773) (lf 16443416773)) (node (lf 3359023) (lf 1044949469739221052) (lf 3359023) (lf 3359023))) (node (node (lf 11745222791) (lf 981868289972715544) (lf 11745222791) (lf 11745222791)) (node (lf 64324987297813) (lf 8117306057544056471560) (lf 64324987297813) (lf 64324987297813)) (node (lf 1876131) (lf 801730897652367396) (lf 1876131) (lf 1876131)) (node (lf 3162467) (lf 9003056064037875679324) (lf 3162467) (lf 3162467))) (node (node (lf 14429642899) (lf 837768494790950964) (lf 14429642899) (lf 14429642899)) (node (lf 14430036103) (lf 8707800026287440527368) (lf 14430036103) (lf 14430036103)) (node (lf 7315742765) (lf 8707773021182350671910) (lf 7315742765) (lf 7315742765)) (lf 927848735823216664)) (node (node (lf 1400995) (lf 666607518017028104) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 1062926485121630220) (lf 113813078204559) (lf 113813078204559)) (node (lf 206716307161204) (lf 1098989367538040880) (lf 206716307161204) (lf 206716307161204)) (lf 98966986260532))) (node (node (node (lf 9739988966106397196292) (lf 810727105817378832) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119165653132) (lf 1044946171204288575) (lf 95119165653132) (lf 95119165653132)) (node (lf 1745049) (lf 7674728321559367811092) (lf 1745049) (lf 1745049)) (node (lf 3309885) (lf 8707755023276515573828) (lf 3309885) (lf 3309885))) (node (node (lf 936828446616682632) (lf 7822239236948668891180) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12282388631) (lf 765686707470549000) (lf 12282388631) (lf 12282388631)) (node (lf 7047258149) (lf 9002893903664964468772) (lf 7047258149) (lf 7047258149)) (lf 3539313)) (node (node (lf 10268876937) (lf 98964100481076) (lf 10268876937) (lf 10268876937)) (node (lf 1908945) (lf 7453151215494289850380) (lf 1908945) (lf 1908945)) (node (lf 7584210991) (lf 882798990016872490) (lf 7584210991) (lf 7584210991)) (lf 878304193461829676)) (node (node (lf 3691307015) (lf 909804096918732812) (lf 3691307015) (lf 3691307015)) (node (lf 62128917192721) (lf 8560226075896518934540) (lf 62128917192721) (lf 62128917192721)) (node (lf 14020088513050675216444) (lf 882803388063383602) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 107214866874426))))) (node (node (node (node (node (lf 90117) (lf 963883583041880142) (lf 90117) (lf 90117)) (node (lf 1035927981531652258) (lf 1098955282677751820) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033618231379) (lf 8707854071681992327180) (lf 50033618231379) (lf 50033618231379)) (node (lf 974959) (lf 1062947375842558002) (lf 974959) (lf 974959))) (node (node (lf 10268844169) (lf 927820694518611984) (lf 10268844169) (lf 10268844169)) (node (lf 1433647) (lf 1044950569250971730) (lf 1433647) (lf 1433647)) (node (lf 67626072694859) (lf 9002893894868871446548) (lf 67626072694859) (lf 67626072694859)) (node (lf 3227973) (lf 8707773037675025088580) (lf 3227973) (lf 3227973))) (node (node (lf 1812111379) (lf 819749698503360556) (lf 1812111379) (lf 1812111379)) (node (lf 1499289) (lf 8707628889501600137224) (lf 1499289) (lf 1499289)) (node (lf 7852564517) (lf 8707773020082839044132) (lf 7852564517) (lf 7852564517)) (lf 3252619)) (node (node (lf 6107389979) (lf 954863183003811894) (lf 6107389979) (lf 6107389979)) (node (lf 1663051) (lf 8707529812508821061644) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 7305793452179133595690) (lf 62129722695761) (lf 62129722695761)) (lf 981891932693938220))) (node (node (node (lf 1597579) (lf 117660831416406) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1044925280483532836) (lf 1400875) (lf 1400875)) (node (lf 8929206034056162730178) (lf 7231871355800711905300) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 3293453) (lf 8560226096787239862322) (lf 3293453) (lf 3293453))) (node (node (lf 1155085) (lf 7600833261072361553944) (lf 1155085) (lf 1155085)) (node (lf 7583703085) (lf 7231754255613330292744) (lf 7583703085) (lf 7583703085)) (node (lf 6510321755) (lf 9003056024455457079316) (lf 6510321755) (lf 6510321755)) (node (lf 3408207) (lf 8560199086184591867974) (lf 3408207) (lf 3408207))) (node (node (lf 46732801155093) (lf 94566322405420) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723570860077) (lf 7674647250169005228040) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449927751) (lf 91263492030502) (lf 7449927751) (lf 7449927751)) (lf 3473791)) (node (node (lf 14765211788) (lf 963883576398102606) (lf 14765211788) (lf 14765211788)) (node (lf 5436432397) (lf 8560036924712169029644) (lf 5436432397) (lf 5436432397)) (node (lf 16309182643) (lf 945853783786012720) (lf 16309182643) (lf 16309182643)) (lf 927848737299611694))) (node (node (node (lf 11074084997) (lf 684626314640162832) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 882803389875388466) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916741) (lf 81367887380500) (lf 14295916741) (lf 14295916741)) (node (lf 3260709) (lf 1062957271447273532) (lf 3260709) (lf 3260709))) (node (node (lf 3154255887) (lf 7822257240352062128152) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 8117233999950018412552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1585320401457348640) (lf 801730896981262372) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3440987) (lf 9002956978249003581520) (lf 3440987) (lf 3440987))) (node (node (lf 1237015) (lf 963865984212058158) (lf 1237015) (lf 1237015)) (node (lf 1728707) (lf 8117450172732132589576) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 1062940778772791334) (lf 8255283307) (lf 8255283307)) (lf 107212048171024)) (node (node (lf 1237135) (lf 116556554960980) (lf 1237135) (lf 1237135)) (node (lf 7315628045) (lf 1062926485121531916) (lf 7315628045) (lf 7315628045)) (node (lf 134706416615604) (lf 990899676335603760) (lf 134706416615604) (lf 134706416615604)) (lf 878304193998700596))) (node (node (node (lf 11208351879) (lf 6715398548333900709904) (lf 11208351879) (lf 11208351879)) (node (lf 33538124849165) (lf 1044942872669577284) (lf 33538124849165) (lf 33538124849165)) (node (lf 134704470204565) (lf 8560090972305744085012) (lf 134704470204565) (lf 134704470204565)) (node (lf 3309875) (lf 1098993765584617532) (lf 3309875) (lf 3309875))) (node (node (lf 44531361882121) (lf 6641611587432091074604) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 747672308155727880) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990891) (lf 909817289648865316) (lf 1990891) (lf 1990891)) (lf 3342691)) (node (node (lf 1253401) (lf 954862083492184116) (lf 1253401) (lf 1253401)) (node (lf 15637995717) (lf 8707854069482969071624) (lf 15637995717) (lf 15637995717)) (node (lf 8389500973) (lf 9002956955159259398182) (lf 8389500973) (lf 8389500973)) (lf 981891931351760920)) (node (node (lf 6778363941) (lf 945830694914506760) (lf 6778363941) (lf 6778363941)) (node (lf 113813011087502) (lf 7748515293456293724172) (lf 113813011087502) (lf 113813011087502)) (node (lf 8255332411) (lf 1098992666072973360) (lf 8255332411) (lf 8255332411)) (lf 963877534855512118)))) (node (node (node (node (lf 155659) (lf 113262784806990) (lf 155659) (lf 155659)) (node (lf 3288653861) (lf 909808494965243924) (lf 3288653861) (lf 3288653861)) (node (lf 50033483997203) (lf 6125057704176870785044) (lf 50033483997203) (lf 50033483997203)) (node (lf 3187075) (lf 8117450195821876772914) (lf 3187075) (lf 3187075))) (node (node (lf 5033271307) (lf 954842293356625936) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122137102) (lf 1062970465587028060) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357961242) (lf 8707773011286746021908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162439) (lf 8707800059272789360708) (lf 3162439) (lf 3162439))) (node (node (lf 10134659219) (lf 927836088755142700) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 882780298319101960) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638241477) (lf 9002947946860493013028) (lf 15638241477) (lf 15638241477)) (lf 3449251)) (node (node (lf 1532059) (lf 100063880413238) (lf 1532059) (lf 1532059)) (node (lf 6107521035) (lf 738667307924226060) (lf 6107521035) (lf 6107521035)) (node (lf 13577312605488510992464) (lf 8117450191423830261802) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 107213927350316))) (node (node (node (lf 872488965) (lf 119859854671962) (lf 872488965) (lf 872488965)) (node (lf 90068884532266470469812234) (lf 1044926379995160614) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1744981) (lf 8707610881700160389140) (lf 1744981) (lf 1744981)) (node (lf 3277077) (lf 8707809056576439468082) (lf 3277077) (lf 3277077))) (node (node (lf 9887652990688889487364) (lf 774702706307989528) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 32439284441139) (lf 7748263089678137262088) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510321749) (lf 7231871364596804927524) (lf 6510321749) (lf 6510321749)) (node (lf 3178833) (lf 8560226109981379395658) (lf 3178833) (lf 3178833))) (node (node (lf 10182981059645083369476) (lf 810743598491795502) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1423205656064065580) (lf 8707664918298619166728) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 15638257831) (lf 945847186716229670) (lf 15638257831) (lf 15638257831)) (lf 107214463729699)) (node (node (lf 516129) (lf 113258019946574) (lf 516129) (lf 516129)) (node (lf 7315628107) (lf 7231889365801174908940) (lf 7315628107) (lf 7315628107)) (node (lf 66528306159669) (lf 1098976173398310960) (lf 66528306159669) (lf 66528306159669)) (lf 963877534318641198))) (node (node (node (lf 13221601413) (lf 6420241635954756255760) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898341) (lf 107758515421244) (lf 33538124898341) (lf 33538124898341)) (node (lf 134705007206611) (lf 936830091722620948) (lf 134705007206611) (lf 134705007206611)) (node (lf 3522857) (lf 990900775847247932) (lf 3522857) (lf 3522857))) (node (node (lf 5301985295) (lf 954846690329395224) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299827) (lf 6125057697579801018376) (lf 64325524299827) (lf 64325524299827)) (node (lf 942181) (lf 909817289648767012) (lf 942181) (lf 942181)) (node (lf 3375457) (lf 8707908152260916215888) (lf 3375457) (lf 3375457))) (node (node (lf 5838675991) (lf 95665834098734) (lf 5838675991) (lf 5838675991)) (node (lf 1630279) (lf 9002902895471056437256) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 7748515307749944885286) (lf 15906726091) (lf 15906726091)) (lf 774702701744513048)) (node (node (lf 6509830161) (lf 119854821277786) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 8560090967907697573900) (lf 1695823) (lf 1695823)) (node (lf 134705476960436) (lf 945864778902454320) (lf 134705476960436) (lf 134705476960436)) (lf 981891933230809140))) (node (node (node (lf 13356032135) (lf 783705506442493968) (lf 13356032135) (lf 13356032135)) (node (lf 90673421184014633310388236) (lf 945864779774967878) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12618104422856248573974) (lf 936830091722719252) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3424567) (lf 1062977062656868412) (lf 3424567) (lf 3424567))) (node (node (lf 82209907429036952849072140) (lf 783720900679024684) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134702322458773) (lf 7674593206973476683784) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990819) (lf 1098968476816998436) (lf 1990819) (lf 1990819)) (lf 3260781)) (node (node (lf 1261021641035644936) (lf 981883681256456244) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 15637995657) (lf 9003074032256896827400) (lf 15637995657) (lf 15637995657)) (node (lf 130307833233580) (lf 9003074048749571244070) (lf 130307833233580) (lf 130307833233580)) (lf 107212585271320)) (node (node (lf 810742502000967812) (lf 1098953083654496264) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436465169) (lf 9002893890470824935436) (lf 5436465169) (lf 5436465169)) (node (lf 68727732019261) (lf 1098993765584617520) (lf 68727732019261) (lf 68727732019261)) (lf 107214598438966)))) (node (node (node (node (lf 1106053) (lf 116561319559252) (lf 1106053) (lf 1106053)) (node (lf 7046832167) (lf 1062930883168428052) (lf 7046832167) (lf 7046832167)) (node (lf 102157552558725185994768402) (lf 7231862348601457147924) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3260675) (lf 7453376416366379712562) (lf 3260675) (lf 3260675))) (node (node (lf 10403029131) (lf 981863891926204432) (lf 10403029131) (lf 10403029131)) (node (lf 11745443982) (lf 1099008059235991647) (lf 11745443982) (lf 11745443982)) (node (lf 120410684874907) (lf 9002947938064399990804) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293511) (lf 8707809066472044118084) (lf 3293511) (lf 3293511))) (node (node (lf 12013723795) (lf 954857687324721196) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 945830694041813000) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906676901) (lf 8707908128071660404772) (lf 15906676901) (lf 15906676901)) (lf 3375485)) (node (node (lf 14698111115) (lf 954865383100809274) (lf 14698111115) (lf 14698111115)) (node (lf 129207314800843) (lf 7674584201973245181964) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577312604388730732592) (lf 8560226092389193351210) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 94568939749420))) (node (node (node (lf 1409392645) (lf 13087211632) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431499) (lf 990885382885965866) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135158341) (lf 7231889370199221420052) (lf 64327135158341) (lf 64327135158341)) (node (lf 3424537) (lf 8707908135768241799218) (lf 3424537) (lf 3424537))) (node (node (lf 9731940485) (lf 783709904489005080) (lf 9731940485) (lf 9731940485)) (node (lf 92487031319405306755432466) (lf 9002641686692668473352) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832853205) (lf 8560036937906308562980) (lf 14832853205) (lf 14832853205)) (node (lf 3277139) (lf 8560280153176907939914) (lf 3277139) (lf 3277139))) (node (node (lf 14295408787) (lf 837765195719196718) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 936823494652952584) (lf 1597507) (lf 1597507)) (node (lf 7584161895) (lf 1098969576328527910) (lf 7584161895) (lf 7584161895)) (lf 878285499884830736)) (node (node (lf 516123) (lf 963886874932985940) (lf 516123) (lf 516123)) (node (lf 7315529797) (lf 76969840869388) (lf 7315529797) (lf 7315529797)) (node (lf 66528305913909) (lf 120952453562416) (lf 66528305913909) (lf 66528305913909)) (lf 95668451278894))) (node (node (node (lf 7231862348606289805445) (lf 7600833256674315042832) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59927477723179) (lf 120952655151164) (lf 59927477723179) (lf 59927477723179)) (node (lf 14832804037) (lf 1062930883168043028) (lf 14832804037) (lf 14832804037)) (node (lf 3309867) (lf 1062960569982206012) (lf 3309867) (lf 3309867))) (node (node (lf 13892722831) (lf 963853889584152600) (lf 13892722831) (lf 13892722831)) (node (lf 33538661720085) (lf 7231862342004387381256) (lf 33538661720085) (lf 33538661720085)) (node (lf 1925349) (lf 1044925280483147812) (lf 1925349) (lf 1925349)) (node (lf 3490145) (lf 9003002015344788996178) (lf 3490145) (lf 3490145))) (node (node (lf 12282175639) (lf 8043618184630142189620) (lf 12282175639) (lf 12282175639)) (node (lf 12027736550504384708614) (lf 9002920909869565952008) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930667) (lf 7674737338654227218470) (lf 68727060930667) (lf 68727060930667)) (lf 878300893584719896)) (node (node (lf 417827) (lf 8322482272) (lf 417827) (lf 417827)) (node (lf 100949364644900102929432590) (lf 909804095509331980) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147447) (lf 990902974870536240) (lf 8121147447) (lf 8121147447)) (lf 98966986227764))) (node (node (node (lf 1140924423) (lf 7822230214356251344912) (lf 1140924423) (lf 1140924423)) (node (lf 130303739125925) (lf 1098987168514957382) (lf 130303739125925) (lf 130303739125925)) (node (lf 118211594469526) (lf 1098959680723976212) (lf 118211594469526) (lf 118211594469526)) (node (lf 3178813) (lf 7674737355146901635140) (lf 3178813) (lf 3178813))) (node (node (lf 114908697059469) (lf 810742498443296812) (lf 114908697059469) (lf 114908697059469)) (node (lf 11437512784544503578646) (lf 8707610875103090622472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7315726437) (lf 8117450188125295378468) (lf 7315726437) (lf 7315726437)) (lf 3457393)) (node (node (lf 10268893333) (lf 98963563479092) (lf 10268893333) (lf 10268893333)) (node (lf 1908933) (lf 666609714691473420) (lf 1908933) (lf 1908933)) (node (lf 7584211051) (lf 1044928579018031146) (lf 7584211051) (lf 7584211051)) (lf 819749701120606252)) (node (node (lf 8412526040113556504708) (lf 76972189777932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7584096337) (lf 8707773006888699510796) (lf 7584096337) (lf 7584096337)) (node (lf 68726792364093) (lf 1062977062656868400) (lf 68726792364093) (lf 68726792364093)) (lf 963877535123947578)))) (node (node (node (node (lf 1138823) (lf 981902379597906006) (lf 1138823) (lf 1138823)) (node (lf 7046733833) (lf 891802892548751396) (lf 7046733833) (lf 7046733833)) (node (lf 133605361361107) (lf 8560027921910960783380) (lf 133605361361107) (lf 133605361361107)) (node (lf 3326211) (lf 8560199075189475590194) (lf 3326211) (lf 3326211))) (node (node (lf 13624270987) (lf 79172891181072) (lf 13624270987) (lf 13624270987)) (node (lf 3288719377) (lf 6272523563778688778248) (lf 3288719377) (lf 3288719377)) (node (lf 120960977551514) (lf 8560280123490093989908) (lf 120960977551514) (lf 120960977551514)) (node (lf 3293515) (lf 9003002007648207601732) (lf 3293515) (lf 3293515))) (node (node (lf 14161436819) (lf 94565516967980) (lf 14161436819) (lf 14161436819)) (node (lf 12550815898) (lf 1098953083654111240) (lf 12550815898) (lf 12550815898)) (node (lf 1892455) (lf 765703200144965670) (lf 1892455) (lf 1892455)) (lf 3359103)) (node (node (lf 14832328845) (lf 102262903668794) (lf 14832328845) (lf 14832328845)) (node (lf 8634058124478159274122) (lf 747674507178983436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896979) (lf 97860561813552) (lf 7986896979) (lf 7986896979)) (lf 878300895061114926))) (node (node (node (lf 4630683653) (lf 6346364587667236257808) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 120952655151152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995510293) (lf 7748398204264028389396) (lf 51132995510293) (lf 51132995510293)) (node (lf 3359007) (lf 936856480001851452) (lf 3359007) (lf 3359007))) (node (node (lf 774698310208405636) (lf 810731503327019032) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6863008549520194945170) (lf 6567707497755597504520) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778327) (lf 765702100633337892) (lf 778327) (lf 778327)) (node (lf 3424599) (lf 9003056054142271029322) (lf 3424599) (lf 3424599))) (node (node (lf 12147925125) (lf 954858784957300782) (lf 12147925125) (lf 12147925125)) (node (lf 680003) (lf 1098953083654209544) (lf 680003) (lf 680003)) (node (lf 13282196226605860044900) (lf 8707664934791293583398) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 927848735286345744)) (node (node (lf 516111) (lf 116555749523540) (lf 516111) (lf 516111)) (node (lf 7315529741) (lf 936825693676109836) (lf 7315529741) (lf 7315529741)) (node (lf 112434528969722038816768052) (lf 891820483057057840) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 95668451377198))) (node (node (node (lf 9597689991) (lf 774698308261478416) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416805) (lf 909834883244310596) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295802005) (lf 7453286327881157722132) (lf 14295802005) (lf 14295802005)) (node (lf 3522863) (lf 1062963868517138492) (lf 3522863) (lf 3522863))) (node (node (lf 13892706439) (lf 83570400690200) (lf 13892706439) (lf 13892706439)) (node (lf 12148170917) (lf 8560027915313891016712) (lf 12148170917) (lf 12148170917)) (node (lf 1925351) (lf 7674647265562168016932) (lf 1925351) (lf 1925351)) (node (lf 3195235) (lf 9003074078436385194076) (lf 3195235) (lf 3195235))) (node (node (lf 12282159239) (lf 927840485727911988) (lf 12282159239) (lf 12282159239)) (node (lf 118211393151111) (lf 9002947931467330224136) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930661) (lf 8117504232420335550502) (lf 68727060930661) (lf 68727060930661)) (lf 954852741401444376)) (node (node (lf 1466531) (lf 738665112055087112) (lf 1466531) (lf 1466531)) (node (lf 114363102478534) (lf 1098955282677465100) (lf 114363102478534) (lf 114363102478534)) (node (lf 206716307161192) (lf 945870276460675120) (lf 206716307161192) (lf 206716307161192)) (lf 107214464319540))) (node (node (node (lf 9731907719) (lf 810727106085814288) (lf 9731907719) (lf 9731907719)) (node (lf 129753983303844) (lf 1044946171204460618) (lf 129753983303844) (lf 129753983303844)) (node (lf 14363033752) (lf 7748515297854340235284) (lf 14363033752) (lf 14363033752)) (node (lf 3326269) (lf 7674755369545411149892) (lf 3326269) (lf 3326269))) (node (node (lf 114358941237388) (lf 7896026213243641315372) (lf 114358941237388) (lf 114358941237388)) (node (lf 12282290327) (lf 7231889363602151653384) (lf 12282290327) (lf 12282290327)) (node (lf 7852630117) (lf 8707755005684329529380) (lf 7852630117) (lf 7852630117)) (lf 3178869)) (node (node (lf 1253525) (lf 98964368916532) (lf 1253525) (lf 1253525)) (node (lf 1712265) (lf 7674512144379207122956) (lf 1712265) (lf 1712265)) (node (lf 7449960527) (lf 990885382684377130) (lf 7449960527) (lf 7449960527)) (lf 927848737165393964)) (node (node (lf 6912663591) (lf 945832893937762316) (lf 6912663591) (lf 6912663591)) (node (lf 12396716473473078771728) (lf 8707800028486463782924) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 14020088513050138345532) (lf 891810587452342322) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 107214866939962))))) (node (node (node (node (node (lf 155653) (lf 981897981551394894) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 738671709124853780) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 63227757764691) (lf 8707908114877520871436) (lf 63227757764691) (lf 63227757764691)) (node (lf 974943) (lf 1098976173398392882) (lf 974943) (lf 974943))) (node (node (lf 684626317392527492) (lf 927820695592353808) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941189349415) (lf 1062964968028889170) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033349713947) (lf 7748524305053594992660) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260741) (lf 9002920942854914785348) (lf 3260741) (lf 3260741))) (node (node (lf 3422724115) (lf 7822257251347178405932) (lf 3422724115) (lf 3422724115)) (node (lf 1482905) (lf 9002776794681489833992) (lf 1482905) (lf 1482905)) (node (lf 6778560549) (lf 8117504231320823922724) (lf 6778560549) (lf 6778560549)) (lf 3375481)) (node (node (lf 10404369013426299748362) (lf 954863184077553718) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 6107553867) (lf 9002677717688710758412) (lf 6107553867) (lf 6107553867)) (node (lf 62129722695729) (lf 7453367404769078444074) (lf 62129722695729) (lf 62129722695729)) (lf 94568939520044))) (node (node (node (lf 1597587) (lf 119859854442586) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 1062939679261450276) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043744303020015894674) (lf 7674593213570546450452) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3457297) (lf 8707800049377184710706) (lf 3457297) (lf 3457297))) (node (node (lf 1140957195) (lf 7822194189957278826520) (lf 1140957195) (lf 1140957195)) (node (lf 62125695672337) (lf 7305541231908302716936) (lf 62125695672337) (lf 62125695672337)) (node (lf 68725987057755) (lf 9003074038853966594068) (lf 68725987057755) (lf 68725987057755)) (node (lf 3457359) (lf 9003002008747719229510) (lf 3457359) (lf 3457359))) (node (node (lf 10182836929063844724740) (lf 94566322470956) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570810925) (lf 7748434226463977652232) (lf 68723570810925) (lf 68723570810925)) (node (lf 7986798663) (lf 882796790993518630) (lf 7986798663) (lf 7986798663)) (lf 3506559)) (node (node (lf 14765162636) (lf 981897974907617358) (lf 14765162636) (lf 14765162636)) (node (lf 6241738821) (lf 8707610877302113878028) (lf 6241738821) (lf 6241738821)) (node (lf 2007157) (lf 990889780730806320) (lf 2007157) (lf 2007157)) (lf 954858789453594670))) (node (node (node (lf 13221568645) (lf 684626315713904656) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350187) (lf 909824987639660594) (lf 33538393350187) (lf 33538393350187)) (node (lf 16443416787) (lf 882786895388868628) (lf 16443416787) (lf 16443416787)) (node (lf 3309861) (lf 1098986069003108412) (lf 3309861) (lf 3309861))) (node (node (lf 5301739535) (lf 837753101091291160) (lf 5301739535) (lf 5301739535)) (node (lf 1482805) (lf 8559955857719852957704) (lf 1482805) (lf 1482805)) (node (lf 12986944728738600452128) (lf 90163980402724) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3473755) (lf 8560280156475442823248) (lf 3473755) (lf 3473755))) (node (node (lf 1677910035) (lf 95665028595758) (lf 1677910035) (lf 1677910035)) (node (lf 1613893) (lf 8560172030501967134728) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 1098969576328626214) (lf 7315742795) (lf 7315742795)) (lf 107212048302096)) (node (node (lf 10335993998) (lf 981902372954128470) (lf 10335993998) (lf 10335993998)) (node (lf 12249124504285802479684) (lf 1098955282677366796) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 134706416484532) (lf 1044942872669356080) (lf 134706416484532) (lf 134706416484532)) (lf 927848737702264884))) (node (node (node (lf 13355835527) (lf 7600842263873569800208) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723173) (lf 1062957271447494724) (lf 59927477723173) (lf 59927477723173)) (node (lf 9003002017000365523092) (lf 9002812830075578630164) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326259) (lf 1044956066809086012) (lf 3326259) (lf 3326259))) (node (node (lf 44533509398541) (lf 6715398563727063498796) (lf 44533509398541) (lf 44533509398541)) (node (lf 12148056213) (lf 747672308961034248) (lf 12148056213) (lf 12148056213)) (node (lf 1925315) (lf 936838887815741476) (lf 1925315) (lf 1925315)) (lf 3178857)) (node (node (lf 13745439023113) (lf 954862084565925940) (lf 13745439023113) (lf 13745439023113)) (node (lf 1712327) (lf 9003001974662858768392) (lf 1712327) (lf 1712327)) (node (lf 110016824881924623630630956) (lf 8560280133385698639910) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 107212585041944)) (node (node (lf 88255274414894044026257412) (lf 1044909887320743944) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1712209) (lf 8117450174931155845132) (lf 1712209) (lf 1712209)) (node (lf 8255135803) (lf 990907372917112880) (lf 8255135803) (lf 8255135803)) (lf 981891933365026870)))) (node (node (node (node (lf 548875) (lf 113262784872526) (lf 548875) (lf 548875)) (node (lf 2617548809) (lf 945837291984273428) (lf 2617548809) (lf 2617548809)) (node (lf 63227623530515) (lf 738671705970737172) (lf 63227623530515) (lf 63227623530515)) (node (lf 3195139) (lf 8560172053591711318066) (lf 3195139) (lf 3195139))) (node (node (lf 5033385995) (lf 954842294161932304) (lf 5033385995) (lf 5033385995)) (node (lf 96218744414351) (lf 1098999263142862940) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357895706) (lf 7748569341049868779540) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211591) (lf 9002947964452679057476) (lf 3211591) (lf 3211591))) (node (node (lf 10403094675) (lf 954857685445673004) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487963) (lf 891787497708060680) (lf 33539064487963) (lf 33539064487963)) (node (lf 15638241445) (lf 9002956954059747770404) (lf 15638241445) (lf 15638241445)) (lf 3506553)) (node (node (lf 1794203) (lf 100063880544310) (lf 1794203) (lf 1794203)) (node (lf 50033081278475) (lf 738667308729532428) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577312605488510992432) (lf 8560172049193664806954) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 94566053412899))) (node (node (node (lf 1409359877) (lf 13087146080) (lf 1409359877) (lf 1409359877)) (node (lf 102816082665643) (lf 882798991828877354) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132995625029) (lf 9002758786880050085908) (lf 51132995625029) (lf 51132995625029)) (node (lf 3293461) (lf 9002956961756329164850) (lf 3293461) (lf 3293461))) (node (node (lf 9731940491) (lf 774702706844860440) (lf 9731940491) (lf 9731940491)) (node (lf 32439284424723) (lf 8117197971152999383048) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725987057749) (lf 7453232293481722200100) (lf 68725987057749) (lf 68725987057749)) (node (lf 3244369) (lf 8707800062571324244042) (lf 3244369) (lf 3244369))) (node (node (lf 10182981059645284720644) (lf 810743598760230958) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 516155) (lf 9002812823478508863496) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 990883183661023270) (lf 15503777959) (lf 15503777959)) (lf 107214597963811)) (node (node (lf 778273) (lf 113257751642190) (lf 778273) (lf 778273)) (node (lf 6241738765) (lf 8560054939110678544396) (lf 6241738765) (lf 6241738765)) (node (lf 68727597867109) (lf 107756703416368) (lf 68727597867109) (lf 68727597867109)) (lf 981891932828155950))) (node (node (node (lf 11074183301) (lf 6641602564839673528336) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 108858027065404) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330785941) (lf 945837291111579668) (lf 121510330785941) (lf 121510330785941)) (node (lf 3162411) (lf 936859778536783932) (lf 3162411) (lf 3162411))) (node (node (lf 9731956875) (lf 954846691403137048) (lf 9731956875) (lf 9731956875)) (node (lf 29140480991253) (lf 738665108900970504) (lf 29140480991253) (lf 29140480991253)) (node (lf 942183) (lf 936838887815643172) (lf 942183) (lf 942183)) (node (lf 3408225) (lf 9003056057440805912656) (lf 3408225) (lf 3408225))) (node (node (lf 5838921751) (lf 819754096281436212) (lf 5838921751) (lf 5838921751)) (node (lf 12027736550504854511682) (lf 7674755336560062316552) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726059) (lf 8560172046994641551398) (lf 15906726059) (lf 15906726059)) (lf 774708756306296856)) (node (node (lf 303139) (lf 119855089909850) (lf 303139) (lf 303139)) (node (lf 44535523139655) (lf 8707664920497642422284) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147507) (lf 1062958370958917680) (lf 8121147507) (lf 8121147507)) (lf 107214464090164))) (node (node (node (lf 7305658333200028598407) (lf 783705507516235792) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90673421238059478307651596) (lf 990900776048754758) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 103367511432038389123694614) (lf 990873288056471572) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3506487) (lf 1099005860212703292) (lf 3506487) (lf 3506487))) (node (node (lf 82209907429036952849072136) (lf 783720901215895596) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1098977826827436180) (lf 7748380183268449107976) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1597603) (lf 7453367401470543560740) (lf 1597603) (lf 1597603)) (lf 3309933)) (node (node (lf 1261025489527685128) (lf 981883682330198068) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1712325) (lf 6272559594774731063308) (lf 1712325) (lf 1712325)) (node (lf 15906717868) (lf 93462515286058) (lf 15906717868) (lf 15906717868)) (lf 783720904101576748)) (node (node (lf 1026919682631049378) (lf 666609717040283660) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 62128917192783) (lf 7674755338759085572108) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727329366109) (lf 1044956066809086000) (lf 68727329366109) (lf 68727329366109)) (lf 107214598504502)))) (node (node (node (node (lf 1138821) (lf 116561319690324) (lf 1138821) (lf 1138821)) (node (lf 7046750217) (lf 1098959680724262932) (lf 7046750217) (lf 7046750217)) (node (lf 102158438002440724053245970) (lf 7674584206371291693076) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 3285391) (lf 7748524321546269409330) (lf 3285391) (lf 3285391))) (node (node (lf 11476770955) (lf 79172354179088) (lf 11476770955) (lf 11476770955)) (node (lf 11745411214) (lf 5460866824533992112136) (lf 11745411214) (lf 11745411214)) (node (lf 120960977617098) (lf 8117513229723985657876) (lf 120960977617098) (lf 120960977617098)) (node (lf 3342663) (lf 9002956971651933814852) (lf 3342663) (lf 3342663))) (node (node (lf 14161207443) (lf 963864884700430380) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124557991190806554) (lf 990866690986606600) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16443547845) (lf 9003056033251550101540) (lf 16443547845) (lf 16443547845)) (lf 3391869)) (node (node (lf 14698373275) (lf 963872581281824826) (lf 14698373275) (lf 14698373275)) (node (lf 981897982089117834) (lf 8560027917512914272268) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990771) (lf 8707809052178392956970) (lf 1990771) (lf 1990771)) (lf 94566322036780))) (node (node (node (lf 2483134469) (lf 8322416675) (lf 2483134469) (lf 2483134469)) (node (lf 102816082649227) (lf 107758515421232) (lf 102816082649227) (lf 102816082649227)) (node (lf 46734814781461) (lf 7305676346494193844244) (lf 46734814781461) (lf 46734814781461)) (node (lf 3473689) (lf 9003056040948131495986) (lf 3473689) (lf 3473689))) (node (node (lf 95117487743109) (lf 783709905562746904) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816619602099) (lf 6051198663690790535176) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832845012) (lf 8707610890496253411364) (lf 14832845012) (lf 14832845012)) (node (lf 3342675) (lf 8707854105766852788298) (lf 3342675) (lf 3342675))) (node (node (lf 10268876933) (lf 7822347324439237607470) (lf 10268876933) (lf 10268876933)) (node (lf 565315) (lf 990866690986704904) (lf 565315) (lf 565315)) (node (lf 8121032807) (lf 801731997163995174) (lf 8121032807) (lf 8121032807)) (lf 878297594512916496)) (node (node (lf 188431) (lf 963886876006727764) (lf 188431) (lf 188431)) (node (lf 5436383245) (lf 882782497342357516) (lf 5436383245) (lf 5436383245)) (node (lf 68727329169461) (lf 127550328635440) (lf 68727329169461) (lf 68727329169461)) (lf 107214061568046))) (node (node (node (lf 1105927) (lf 7822194185559232315408) (lf 1105927) (lf 1105927)) (node (lf 59926403964941) (lf 127550328922172) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443482325) (lf 1098959680723877908) (lf 16443482325) (lf 16443482325)) (node (lf 3326251) (lf 1098989367538040892) (lf 3326251) (lf 3326251))) (node (node (lf 11745222795) (lf 981868288093667352) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299813) (lf 7453223270889304653832) (lf 64325524299813) (lf 64325524299813)) (node (lf 1990885) (lf 1062939679261065252) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 9003056058540317540434) (lf 3514795) (lf 3514795))) (node (node (lf 14429659287) (lf 837768493180338228) (lf 14429659287) (lf 14429659287)) (node (lf 14430101703) (lf 8117504215927661133832) (lf 14430101703) (lf 14430101703)) (node (lf 7584194667) (lf 7674755353052736733222) (lf 7584194667) (lf 7584194667)) (lf 878301993096364056)) (node (node (lf 1351843) (lf 8322482288) (lf 1351843) (lf 1351843)) (node (lf 114912858300615) (lf 990868890009960460) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986667575) (lf 1044946171204288560) (lf 7986667575) (lf 7986667575)) (lf 98964100112436))) (node (node (node (lf 1140924421) (lf 810727104206766096) (lf 1140924421) (lf 1140924421)) (node (lf 130303739125901) (lf 945866978798223434) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761493) (lf 7305793440084505690132) (lf 1761493) (lf 1761493)) (node (lf 3244349) (lf 7748524331441874059332) (lf 3244349) (lf 3244349))) (node (node (lf 114908697043081) (lf 810742498980167724) (lf 114908697043081) (lf 114908697043081)) (node (lf 11437512784544503480342) (lf 9002758780282980319240) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7852597349) (lf 8560172045895129923620) (lf 7852597349) (lf 7852597349)) (lf 3482023)) (node (node (lf 1253527) (lf 98964100350004) (lf 1253527) (lf 1253527)) (node (lf 1613961) (lf 7231790286609372577804) (lf 1613961) (lf 1613961)) (node (lf 7584211047) (lf 1062942977795948586) (lf 7584211047) (lf 7584211047)) (lf 878301994438541356)) (node (node (lf 1368103) (lf 882782499154460684) (lf 1368103) (lf 1368103)) (node (lf 6510223377) (lf 9002920912068589207564) (lf 6510223377) (lf 6510223377)) (node (lf 14020088513050675347548) (lf 1099005860212703280) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 981891933633462330)))) (node (node (node (node (lf 1204359) (lf 117660831187030) (lf 1204359) (lf 1204359)) (node (lf 7046832137) (lf 909817291058266148) (lf 7046832137) (lf 7046832137)) (node (lf 120410819158163) (lf 9002749779680795328532) (lf 120410819158163) (lf 120410819158163)) (node (lf 3482023) (lf 9002920932959310135346) (lf 3482023) (lf 3482023))) (node (node (lf 11476885643) (lf 79173159616528) (lf 11476885643) (lf 11476885643)) (node (lf 7583703087) (lf 630578717843881992) (lf 7583703087) (lf 7583703087)) (node (lf 120410617757850) (lf 8707854076080038838292) (lf 120410617757850) (lf 120410617757850)) (node (lf 3342667) (lf 8707908145663846449220) (lf 3342667) (lf 3342667))) (node (node (lf 7748434236364146507923) (lf 94566053838892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550750362) (lf 801715504489578504) (lf 12550750362) (lf 12550750362)) (node (lf 7449944167) (lf 8560054953404329705510) (lf 7449944167) (lf 7449944167)) (lf 3383707)) (node (node (lf 14832279693) (lf 102262903799866) (lf 14832279693) (lf 14832279693)) (node (lf 5436432453) (lf 747674507984289804) (lf 5436432453) (lf 5436432453)) (node (lf 7718199347) (lf 882803388063301680) (lf 7718199347) (lf 7718199347)) (lf 819750800632234030))) (node (node (node (lf 4630814725) (lf 6420151563962208682000) (lf 4630814725) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 134148203995184) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045589) (lf 8117333085738890510356) (lf 64327672045589) (lf 64327672045589)) (node (lf 3490079) (lf 945863679390810172) (lf 3490079) (lf 3490079))) (node (node (lf 1171471) (lf 810731503863889944) (lf 1171471) (lf 1171471)) (node (lf 8929061901273753084066) (lf 666607515668217864) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 778319) (lf 8560054952304818077732) (lf 778319) (lf 778319)) (node (lf 3490135) (lf 9003074068540780544074) (lf 3490135) (lf 3490135))) (node (node (lf 14295408773) (lf 954858786031042606) (lf 14295408773) (lf 14295408773)) (node (lf 1614019) (lf 7453367386077380771848) (lf 1614019) (lf 1614019)) (node (lf 15638249700) (lf 882796790993616934) (lf 15638249700) (lf 15638249700)) (lf 954870333050617872)) (node (node (lf 86441664369572614215221262) (lf 116556286394452) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315628101) (lf 945832893065068556) (lf 7315628101) (lf 7315628101)) (node (lf 112434676543674628493180980) (lf 909834881834975280) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 107214061666350))) (node (node (node (lf 10134560903) (lf 774698308798349328) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350157) (lf 936856481008582724) (lf 33538393350157) (lf 33538393350157)) (node (lf 16443416725) (lf 7674647256766074994708) (lf 16443416725) (lf 16443416725)) (node (lf 3162419) (lf 1098992666072973372) (lf 3162419) (lf 3162419))) (node (node (lf 13892968591) (lf 83570937692184) (lf 13892968591) (lf 13892968591)) (node (lf 12148170901) (lf 8707601867903835865096) (lf 12148170901) (lf 12148170901)) (node (lf 1990887) (lf 8560090981101837107236) (lf 1990887) (lf 1990887)) (node (lf 3228003) (lf 9003074085033454960744) (lf 3228003) (lf 3228003))) (node (node (lf 14429642887) (lf 927840486801653812) (lf 14429642887) (lf 14429642887)) (node (lf 8486466157489704943750) (lf 8117513223126915891208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389533805) (lf 8560226090190170095654) (lf 8389533805) (lf 8389533805)) (lf 954870333587488792)) (node (node (lf 1351717) (lf 74773166424072) (lf 1351717) (lf 1351717)) (node (lf 936862535504150670) (lf 7305793435686459179020) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 206716307144808) (lf 990906273405468720) (lf 206716307144808) (lf 206716307144808)) (lf 878304194132918326))) (node (node (node (lf 10268778631) (lf 819734304535265296) (lf 10268778631) (lf 10268778631)) (node (lf 1062944631225090188) (lf 1062960569982378058) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1794139) (lf 8117450179329202356244) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 7748542345840383574084) (lf 3350935) (lf 3350935))) (node (node (lf 114358941237384) (lf 819749696624312364) (lf 114358941237384) (lf 114358941237384)) (node (lf 100617260679318) (lf 7674611221371986198536) (lf 100617260679318) (lf 100617260679318)) (node (lf 7315693637) (lf 7674755351953225105444) (lf 7315693637) (lf 7315693637)) (lf 3277173)) (node (node (lf 1253513) (lf 98964368982068) (lf 1253513) (lf 1253513)) (node (lf 15638077577) (lf 7748299120674179547148) (lf 15638077577) (lf 15638077577)) (node (lf 7449927759) (lf 1044928579018129450) (lf 7449927759) (lf 7449927759)) (lf 954870334929666092)) (node (node (lf 100617059360903) (lf 990868890211549196) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027448465) (lf 8560235083095773691916) (lf 14027448465) (lf 14027448465)) (node (lf 1007735) (lf 936846584397135922) (lf 1007735) (lf 1007735)) (lf 102265521143866))))) (node (node (node (node (node (lf 286725) (lf 113260637192270) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 882786897200971796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 47834460741651) (lf 9003056020057410568204) (lf 47834460741651) (lf 47834460741651)) (node (lf 14093861976347205419070) (lf 7453367409167124955186) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 1138699) (lf 927820696129224720) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 1098993765584724050) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 67626072694811) (lf 8117477200926966628372) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293509) (lf 8117504248913009967172) (lf 3293509) (lf 3293509))) (node (node (lf 5570207763) (lf 837764096207568940) (lf 5570207763) (lf 5570207763)) (node (lf 12215287960) (lf 801715503818473480) (lf 12215287960) (lf 12215287960)) (node (lf 15906709733) (lf 8560226089090658467876) (lf 15906709733) (lf 15906709733)) (lf 3408249)) (node (node (lf 1269907) (lf 981884781841825846) (lf 1269907) (lf 1269907)) (node (lf 7181295691) (lf 6125057699778824273932) (lf 7181295691) (lf 7181295691)) (node (lf 62129722499121) (lf 7674728333653995716650) (lf 62129722499121) (lf 62129722499121)) (lf 107213927219244))) (node (node (node (lf 7158066364012550996100) (lf 119859854573658) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438613270539) (lf 1098968476817285156) (lf 32438613270539) (lf 32438613270539)) (node (lf 8929188018558074372242) (lf 7748380189865518874644) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3522833) (lf 9002947954557074407474) (lf 3522833) (lf 3522833))) (node (node (lf 1140957189) (lf 7895981166252251250712) (lf 1140957189) (lf 1140957189)) (node (lf 7583703057) (lf 7453115184498247565320) (lf 7583703057) (lf 7583703057)) (node (lf 6241869909) (lf 747687701318516772) (lf 6241869909) (lf 6241869909)) (node (lf 3490127) (lf 7748569370736682729546) (lf 3490127) (lf 3490127))) (node (node (lf 10182981044251920580612) (lf 7822230230848925761582) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11658900734477227950124) (lf 8117369107938839773192) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 6912794663) (lf 909818389160394790) (lf 6912794663) (lf 6912794663)) (lf 3539327)) (node (node (lf 270359) (lf 113257214640206) (lf 270359) (lf 270359)) (node (lf 7315480645) (lf 765688905688498188) (lf 7315480645) (lf 7315480645)) (node (lf 68727597867123) (lf 1044932977064558640) (lf 68727597867123) (lf 68727597867123)) (lf 954870335063883822))) (node (node (node (lf 10000375941) (lf 684626316250775568) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 1062947375842582578) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916693) (lf 891794094777827348) (lf 14295916693) (lf 14295916693)) (node (lf 3326245) (lf 909835981346619452) (lf 3326245) (lf 3326245))) (node (node (lf 5301723147) (lf 837753101628162072) (lf 5301723147) (lf 5301723147)) (node (lf 33538661834789) (lf 8707529810309797806088) (lf 33538661834789) (lf 33538661834789)) (node (lf 1585320401457250336) (lf 882795691481890852) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490139) (lf 8707854109065387671632) (lf 3490139) (lf 3490139))) (node (node (lf 1677910023) (lf 95665565597742) (lf 1677910023) (lf 1677910023)) (node (lf 11953940565910645915652) (lf 8707745983091911983112) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 7453367402570055188518) (lf 7315742763) (lf 7315742763)) (lf 107212048367632)) (node (node (lf 2214797329) (lf 117655798022230) (lf 2214797329) (lf 2214797329)) (node (lf 12249124504285802479628) (lf 801717703512834060) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1103514964915290292) (lf 1062957271447273520) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 954870335466537012))) (node (node (node (lf 11208417415) (lf 7822203192758487072784) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 1098986069003329604) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 882786895388966932) (lf 1761367) (lf 1761367)) (node (lf 3359031) (lf 1062970465587003452) (lf 3359031) (lf 3359031))) (node (node (lf 44533509398537) (lf 7600842279266732589100) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443154597) (lf 7231871349203642138632) (lf 16443154597) (lf 16443154597)) (node (lf 1925283) (lf 1044925280483246116) (lf 1925283) (lf 1925283)) (lf 3178861)) (node (node (lf 18143619751945) (lf 954862085371232308) (lf 18143619751945) (lf 18143619751945)) (node (lf 1908935) (lf 8707908112678497615880) (lf 1908935) (lf 1908935)) (node (lf 15906717924) (lf 8707908129171172032550) (lf 15906717924) (lf 15906717924)) (lf 107212585173016)) (node (node (lf 99517413499013) (lf 1062924286098661384) (lf 99517413499013) (lf 99517413499013)) (node (lf 6510223439) (lf 8560172032700990390284) (lf 6510223439) (lf 6510223439)) (node (lf 68727732084845) (lf 1044950569250865200) (lf 68727732084845) (lf 68727732084845)) (lf 107214598307894)))) (node (node (node (node (lf 286739) (lf 113262784905294) (lf 286739) (lf 286739)) (node (lf 7046750245) (lf 990873288258060308) (lf 7046750245) (lf 7046750245)) (node (lf 63228026183699) (lf 6567779561946705330196) (lf 63228026183699) (lf 63228026183699)) (node (lf 3219847) (lf 8707746006181656166450) (lf 3219847) (lf 3219847))) (node (node (lf 5033517067) (lf 963849491537641488) (lf 5033517067) (lf 5033517067)) (node (lf 96218677297294) (lf 1062977062656868447) (lf 96218677297294) (lf 96218677297294)) (node (lf 121510733439179) (lf 8117504222524730900500) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227975) (lf 8117513256112264724548) (lf 3227975) (lf 3227975))) (node (node (lf 12013707411) (lf 954857686519414828) (lf 12013707411) (lf 12013707411)) (node (lf 67624059232307) (lf 909801896485978120) (lf 67624059232307) (lf 67624059232307)) (node (lf 16443613413) (lf 8560280132286187012132) (lf 16443613413) (lf 16443613413)) (lf 3539321)) (node (node (lf 12550627475) (lf 927843784262795322) (lf 12550627475) (lf 12550627475)) (node (lf 58829174300683) (lf 7231862344203410636812) (lf 58829174300683) (lf 58829174300683)) (node (lf 13577312605488510795824) (lf 8707746001783609655338) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 94568939716652))) (node (node (node (lf 2483101701) (lf 13087211616) (lf 2483101701) (lf 2483101701)) (node (lf 96218878664843) (lf 909820589593149482) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327672045651) (lf 765693303735009300) (lf 64327672045651) (lf 64327672045651)) (node (lf 3326229) (lf 8560280139982768406578) (lf 3326229) (lf 3326229))) (node (node (lf 95117487743115) (lf 774702707113295896) (lf 95117487743115) (lf 95117487743115)) (node (lf 63225878470707) (lf 8559919828922833928200) (lf 63225878470707) (lf 63225878470707)) (node (lf 8389402717) (lf 7674593222366639472676) (lf 8389402717) (lf 8389402717)) (node (lf 3162451) (lf 8560235117180634153034) (lf 3162451) (lf 3162451))) (node (node (lf 10268876947) (lf 819750796135940142) (lf 10268876947) (lf 10268876947)) (node (lf 516151) (lf 882780298319200264) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 1044926379994775590) (lf 1908841) (lf 1908841)) (lf 117660831105059)) (node (node (lf 221207) (lf 113258020077646) (lf 221207) (lf 221207)) (node (lf 7315480589) (lf 8707628891700623392780) (lf 7315480589) (lf 7315480589)) (node (lf 68727597867093) (lf 114354578489392) (lf 68727597867093) (lf 68727597867093)) (lf 95668451147822))) (node (node (node (lf 13221666949) (lf 6715389541134645952528) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 111057050353724) (lf 59926403964965) (lf 59926403964965)) (node (lf 117112149942421) (lf 990873288056373268) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244331) (lf 990902974870536252) (lf 3244331) (lf 3244331))) (node (node (lf 9731956871) (lf 954846691940007960) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412517) (lf 6567779555349635563528) (lf 64324987412517) (lf 64324987412517)) (node (lf 106994141370981130044981282) (lf 945846087204601892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440993) (lf 8560280157574954451026) (lf 3440993) (lf 3440993))) (node (node (lf 10268893331) (lf 819754096549871668) (lf 10268893331) (lf 10268893331)) (node (lf 12027664488512300269574) (lf 8560199052099731406856) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772246187) (lf 8707745999584586399782) (lf 15772246187) (lf 15772246187)) (lf 878296495538143256)) (node (node (lf 319523) (lf 8053981280) (lf 319523) (lf 319523)) (node (lf 61028197556295) (lf 9002812825677532119052) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147495) (lf 1098987168514752560) (lf 8121147495) (lf 8121147495)) (lf 107214464221236))) (node (node (node (lf 1122313) (lf 783705508053106704) (lf 1122313) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 1044943972181205062) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134471) (lf 1044916484390223892) (lf 14430134471) (lf 14430134471)) (node (lf 3522871) (lf 1099008059235991612) (lf 3522871) (lf 3522871))) (node (node (lf 82209907429036952849055752) (lf 783720901484331052) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1499191) (lf 8117315064743311228936) (lf 1499191) (lf 1499191)) (node (lf 8929278100447367282850) (lf 7674728330355460833316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3285391)) (node (node (lf 1261025489527668744) (lf 981883682867068980) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 15638077637) (lf 666609713886167052) (lf 15638077637) (lf 15638077637)) (node (lf 130307833233580) (lf 882798990016774186) (lf 130307833233580) (lf 130307833233580)) (lf 810742501865848876)) (node (node (lf 1026915284114751620) (lf 738667311078342668) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750412305) (lf 8117477196528920117260) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329366077) (lf 1062970465587003440) (lf 68727329366077) (lf 68727329366077)) (lf 107214598537270)))) (node (node (node (node (lf 1204357) (lf 116561319755860) (lf 1204357) (lf 1204357)) (node (lf 3288637449) (lf 90166329212964) (lf 3288637449) (lf 3288637449)) (node (lf 102158438020455122562727954) (lf 7748371182666264117268) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 3293443) (lf 8117459203021131530290) (lf 3293443) (lf 3293443))) (node (node (lf 13624254603) (lf 79172891050000) (lf 13624254603) (lf 13624254603)) (node (lf 3288719405) (lf 6051162634893771505672) (lf 3288719405) (lf 3288719405)) (node (lf 990912328639266970) (lf 8560235087493820203028) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162443) (lf 8560280149878373056580) (lf 3162443) (lf 3162443))) (node (node (lf 12013756563) (lf 963864885774172204) (lf 12013756563) (lf 12013756563)) (node (lf 102816283967642) (lf 1044909887320358920) (lf 102816283967642) (lf 102816283967642)) (node (lf 16443547813) (lf 9003074047650059616292) (lf 16443547813) (lf 16443547813)) (lf 3416479)) (node (node (lf 10403094669) (lf 102262098362426) (lf 10403094669) (lf 10403094669)) (node (lf 1053955576127045770) (lf 8707601870102859120652) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679251) (lf 8707854088174666743850) (lf 7852679251) (lf 7852679251)) (lf 107213927448620))) (node (node (node (lf 4630618117) (lf 13087244400) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 111057050353712) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327135158293) (lf 7453250299084138692628) (lf 64327135158293) (lf 64327135158293)) (node (lf 3490073) (lf 9003074055346641010738) (lf 3490073) (lf 3490073))) (node (node (lf 11611021453) (lf 783709906368053272) (lf 11611021453) (lf 11611021453)) (node (lf 102816485367955) (lf 6124985639985762959368) (lf 102816485367955) (lf 102816485367955)) (node (lf 794719) (lf 9002758795676143108132) (lf 794719) (lf 794719)) (node (lf 3359063) (lf 9003002010946742485066) (lf 3359063) (lf 3359063))) (node (node (lf 12147957909) (lf 927837187193028654) (lf 12147957909) (lf 12147957909)) (node (lf 581699) (lf 1044909887320457224) (lf 581699) (lf 581699)) (node (lf 7584161893) (lf 7231925408891845099558) (lf 7584161893) (lf 7584161893)) (lf 810727101253836816)) (node (node (lf 516119) (lf 981901273442500692) (lf 516119) (lf 516119)) (node (lf 7315628113) (lf 891789696731316236) (lf 7315628113) (lf 7315628113)) (node (lf 112434676557187077582389332) (lf 129749620326448) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 95668451344430))) (node (node (node (lf 2617319431) (lf 8043555114444149587984) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350181) (lf 891820484734795844) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832803989) (lf 801722101559345172) (lf 14832803989) (lf 14832803989)) (node (lf 3391789) (lf 990906273405468732) (lf 3391789) (lf 3391789))) (node (node (lf 13892706443) (lf 981868289167409176) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299797) (lf 7674584199774221926408) (lf 64325524299797) (lf 64325524299797)) (node (lf 1876163) (lf 1098968476816900132) (lf 1876163) (lf 1876163)) (node (lf 3539297) (lf 8707908158857985982556) (lf 3539297) (lf 3539297))) (node (node (lf 12282159251) (lf 837768494254080052) (lf 12282159251) (lf 12282159251)) (node (lf 13893165191) (lf 8560226073697495678984) (lf 13893165191) (lf 13893165191)) (node (lf 8389501035) (lf 8560199068592405823526) (lf 8389501035) (lf 8389501035)) (lf 878304192119652376)) (node (node (lf 1368227) (lf 630578720997998600) (lf 1368227) (lf 1368227)) (node (lf 114912858300559) (lf 1044912086343712780) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528440393833) (lf 1062960569982206000) (lf 66528440393833) (lf 66528440393833)) (lf 107214464286772))) (node (node (node (lf 1677860873) (lf 810727105280507920) (lf 1677860873) (lf 1677860873)) (node (lf 130303739076749) (lf 990902975072010314) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761433) (lf 7453367392674450538516) (lf 1761433) (lf 1761433)) (node (lf 3277117) (lf 8117459212916736180292) (lf 3277117) (lf 3277117))) (node (node (lf 79724123619464) (lf 810742499248603180) (lf 79724123619464) (lf 79724123619464)) (node (lf 12282388647) (lf 765686706665242632) (lf 12282388647) (lf 12282388647)) (node (lf 7047258181) (lf 8707745998485074772004) (lf 7047258181) (lf 7047258181)) (lf 3506545)) (node (node (lf 10268876937) (lf 98964368785460) (lf 10268876937) (lf 10268876937)) (node (lf 15637979273) (lf 7305577262904345001996) (lf 15637979273) (lf 15637979273)) (node (lf 7584211023) (lf 1098971775351783466) (lf 7584211023) (lf 7584211023)) (lf 837764099630121004)) (node (node (lf 3691372583) (lf 891789698409218060) (lf 3691372583) (lf 3691372583)) (node (lf 7583965201) (lf 8117504218126684389388) (lf 7583965201) (lf 7583965201)) (node (lf 14020088513050675347516) (lf 1099008059235991600) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 107214866743354)))) (node (node (node (node (lf 1597575) (lf 117660831318102) (lf 1597575) (lf 1597575)) (node (lf 1333091880531165192) (lf 945846088077295652) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 120410953375891) (lf 747678905225494548) (lf 120410953375891) (lf 120410953375891)) (node (lf 3383707) (lf 7748569357542543196210) (lf 3383707) (lf 3383707))) (node (node (lf 13624369291) (lf 6420241640352802766872) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688721) (lf 6567671468958578475016) (lf 62125695688721) (lf 62125695688721)) (node (lf 1810525) (lf 9003001981259928535060) (lf 1810525) (lf 1810525)) (node (lf 3391821) (lf 9003056050843736145988) (lf 3391821) (lf 3391821))) (node (node (lf 1220629) (lf 94566322274348) (lf 1220629) (lf 1220629)) (node (lf 33539064504365) (lf 7231925392399170682888) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047274567) (lf 8707628905994274553894) (lf 7047274567) (lf 7047274567)) (lf 3408255)) (node (node (lf 10335977612) (lf 954876377143345230) (lf 10335977612) (lf 10335977612)) (node (lf 6241787979) (lf 7231871351402665394188) (lf 6241787979) (lf 6241787979)) (node (lf 16443662547) (lf 891810587452260400) (lf 16443662547) (lf 16443662547)) (lf 878301994572759086))) (node (node (node (lf 9463472261) (lf 6641512492847125954576) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 97860763222066) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135043605) (lf 8560054943508725055508) (lf 64327135043605) (lf 64327135043605)) (node (lf 3522847) (lf 990899676335603772) (lf 3522847) (lf 3522847))) (node (node (lf 1140973579) (lf 810731504132325400) (lf 1140973579) (lf 1140973579)) (node (lf 8929043885775664726162) (lf 7231790284410349322248) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1585320401457348688) (lf 8707628904894762926116) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359067) (lf 8117513262709334491216) (lf 3359067) (lf 3359067))) (node (node (lf 14295670933) (lf 954858786567913518) (lf 14295670933) (lf 14295670933)) (node (lf 1630403) (lf 7674728314962298044424) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 936839987327369254) (lf 1925227) (lf 1925227)) (lf 963877532305375248)) (node (node (lf 1269911) (lf 116556554829908) (lf 1269911) (lf 1269911)) (node (lf 6241689613) (lf 990868890009862156) (lf 6241689613) (lf 6241689613)) (node (lf 112434676557187076642734132) (lf 936856480001851440) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 878301994975412276))) (node (node (node (lf 11208302727) (lf 774698309066784784) (lf 11208302727) (lf 11208302727)) (node (lf 59927477755949) (lf 945863680263340100) (lf 59927477755949) (lf 59927477755949)) (node (lf 134705007206597) (lf 7748434233061047418900) (lf 134705007206597) (lf 134705007206597)) (node (lf 3227955) (lf 1044950569250865212) (lf 3227955) (lf 3227955))) (node (node (lf 7600842263877932630150) (lf 83571206127640) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443154611) (lf 9002749773083725561864) (lf 16443154611) (lf 16443154611)) (node (lf 1892547) (lf 9002812838871671652388) (lf 1892547) (lf 1892547)) (lf 3260771)) (node (node (lf 14429905047) (lf 927840487338524724) (lf 14429905047) (lf 14429905047)) (node (lf 14027382981) (lf 9002956938666584981512) (lf 14027382981) (lf 14027382981)) (node (lf 68727060930605) (lf 8707800042780114944038) (lf 68727060930605) (lf 68727060930605)) (lf 963859940656201752)) (node (node (lf 3557138469) (lf 882780300131205128) (lf 3557138469) (lf 3557138469)) (node (lf 114363102478478) (lf 7453367388276404027404) (lf 114363102478478) (lf 114363102478478)) (node (lf 8389615707) (lf 1044949469739221040) (lf 8389615707) (lf 8389615707)) (lf 927848737836482614))) (node (node (node (lf 84122371432581) (lf 837748703044780048) (lf 84122371432581) (lf 84122371432581)) (node (lf 129753983303820) (lf 1098989367538212938) (lf 129753983303820) (lf 129753983303820)) (node (lf 51133398278219) (lf 8560172037099036901396) (lf 51133398278219) (lf 51133398278219)) (node (lf 3547567) (lf 8117477227315245695044) (lf 3547567) (lf 3547567))) (node (node (lf 114358941221000) (lf 819749697698054188) (lf 114358941221000) (lf 114358941221000)) (node (lf 1499317) (lf 8117333079141820743688) (lf 1499317) (lf 1499317)) (node (lf 7315693605) (lf 8117477209723059650596) (lf 7315693605) (lf 7315693605)) (lf 3309941)) (node (node (lf 1269787) (lf 927841586313281590) (lf 1269787) (lf 1269787)) (node (lf 1908873) (lf 8117234002149041668108) (lf 1908873) (lf 1908873)) (node (lf 7449731119) (lf 1062942977796046890) (lf 7449731119) (lf 7449731119)) (lf 963864889196724268)) (node (node (lf 127005875364007) (lf 1044912086343999500) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027440272) (lf 9002956940865608237068) (lf 14027440272) (lf 14027440272)) (node (lf 1007727) (lf 990889780730888242) (lf 1007727) (lf 1007727)) (lf 107214866972730))))))
set_option maxRecDepth 524288 in
private def p25428 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cea01ac4ff00693c2e0ea8f0a9e9b0d047a64f07809a3c1a0f8c1d503e107ae0ea81ea83db07540f6423783b208da11dc1d9047508e60ec8238a0030d047714fbf867a0d221cdc34107350e561a0839488470d0c211420783ae081a101c1d7040508260eb8208847b076411e42bb83b60aea15fc1db057d10961a184248403075c10042c383b60b0a15ec1db05790b060ed82c0847f076411f435d867e0d721cbc341072d0e661a0839888530d0c2144ef386823bca6a5c33f1a953ef62898fbe9f4f07647d344ed89da3ef27bac5171ee93e2e0ea8f8a9e5f076c7974f0983ae3c22231c04f08c53ffe28485c29ffb335c21f8cc69ff70db407f4ff9820a0ac47bc812a9fef03f403182049feb05a44b4c6cf0c671c2c31941558286054c0aa896912993fce149820092d325a42ea82f49fe30a3c06c80d101093fbe01d83469fdb04ac7f5cf85068d3fa6284853d09ba170a324c70b0c911af636a86bc8cd71c2c3354fe78316067a7f2c2010406004c26881f08b7716ec616c3470d0e1bfa611cc2318593f8e0cf8fe1831a12d27efc62d0dfd3f760318c2704093f6e28883489a9701ac296835c984f036406a8026868f0cd41a344278686109a611cc23184e10fc6a54c23886e10cc6114fd983aa010c7d884d103dd3f5e0ea852b1ed6004c1034fd5886e3a3a7e9c43f086e3a4235cc4bb1fa2100c35f86c10e3a1c5c36586b90986069c2344fd183061794201848a898f12dc2634fcf8d9e1c2638587089f9b02dc0d24fcb8a5614f27e4c05f008202125fac3a707822fd27c1c5191f053f1e32e86809da7327c74d84351da5109e2d184269ac70624058819e985b30b46b184351aa13f166398e63086a39127e1cdc918aa10d46f544278236109a7e0c76900ee1d1a7dfc04904ee07ba7dec4df003e081a7ddc04300be021232ac67d0ca93ee602883489f6f04442144fb58032007c0424fb3803a02127d8c05f040d0ac60e982b09f5f097c1348b8a9f5b0d0c213469783ae14ac10146598d2e19627d5c0c305153ea60c581a29f4f153c050823c9f4b16c42fc4fa3816e03ea7cfcf9f1f422ea41248bd89f433b841228bae9f3f2e9c5d9825317853bd612e8ef49f370744044822a9f333e647cd8be5074e300a7cdcf991f360e945f44f9d89ee0d1a7cdc3ab1f332fcc5f783bd17bd3e5e1dc83b5074639fa7cac21d04222e8a7c9caf31632084c5b34f919a4a08546e24f8f875a0ea474c4f8d83a2023c11546878d921a1a7c5c51900a207c2316c6c90c593e2602481ea82a3076c0a88113040e137415f41f3809207ca7c3c4550b893e16344862f8cfa18ba7c1c05103dd2d765ae8b6508662d0a7c0c3bd077e2ac2189c52d06253dfe2bc8331053e030c1444f7d81a203ea7bdc5790abe163a262c4b707f21312772c0b11dca018c0134f7583aa0bac7ba4f798c521976388865c923f15842ae891e9eef07541728f75809a07c27b9c0d301f13dc67b8850309fe3a827b8ccf709f633e27b7c217042232aa7b6ccc7041a3492179c32f05e53dae28681ee9ed30cfc03280dd06b93d9e17b83129ecb14347b1c2711ec301240f74f5f812e0e527aec18d03120e527adc1591eb3009c7abc18703893d5638e86589ea730341068c1e9ea3034407e4f4f999a34a41068b1083df07540f7420583ae08127a6c097072d0c4e0eb83129e9737841d38dd09e933d247458f431cf53d267a483a9074e2fea7a4cead07822fb27a3c20d1a112d3659f8b59074e2d327a2c5090a793d0e1d783a717c13d062bc829d0b213cfe2bc81f705153cf606e83de9e77025c1cc4f399e723a2c1df8bfa9e730ef41e18be09e6f2fdc76383c11d0d3cd62838f338a9615aa369c6d50da53cc6023810b004d3cbe2d1811b057d3cb606880f69e570b4421f810502553ca616a826503c93c9e35b871d0c613c9626786e70e221b62791c5ed087a16f201ac1cd006a099c0f24f21839a0b5412581e49e3f065c0e246e98e061ba278ec5ef0b79185630a86fd0b7905c60b881c49e3710dc083812a9e33140c16c81e49e2f190c315c6ef0c553c560a585d11e2705b42ed8f118c6e1b543864f0f865e05242e982f50bb63c36333871d0e093c2e28681ec821b0d040864f098a560bec0338206821b153c05083968217043408581c49e0f075417281ea9dcb065c05881c50216075c01381971dc91a4e36486928d2f1c74378468b8e221a5a305c60b0d151a36003800505961a32231c33d08c51936388864c9e0b0eac6e14f038a8e15146c246b38c2a1aca780c51f06a11a3618585990565198630a86608c1f183c346469b8a1a14642898e9c88c7145423183488c33186434d4eff8cbe193e381864e9dfb07540f940ef81de189636885718dea18920acc15902ba009a2b6c57109a615b230fc15b02ae009a0a7c151029e009a189c06b040d06ee0dd81b10bc20c4c2fd86710e3a1c4a30ec57907e612e406181cb098a1b2c368861f0c3a1afc31286f3091a03ac1d7858e8b9708bc14945c58b9613542e24efb9df22e9c1338d749df3096c12c8243175d3bde5c58cd504aa32e277ac261048e35fa779c189031a0e62778c33f06820f8a777c3c11c713bb60e081a29dd7062c18d4ee9998a0b3c6cd4ee780c63b9603381c49dc7012c1a44ee184d2097c1298ba69dbf094c12f82651971) (q (ReplayFast.packedGroup 6 0x7244b484c08fa33d2c6df42338a2e07b20a8c23302a11be636086cc8c270314075438ba06e0d1a152cde104ca3332053c879028e25f44bc80a711ea0a940aac55f0ada3782053c979054e09044bc897d12ea410c0a38f7b125640f44ac80a7014615746f086f904ea0a4a053c97d028e2eec7b684c50da21bcc2ae80a71bc2163c2bb895f1e7a152c0aa421f809a07c203fc07f004e061c097819e82a30ae4013414782a225d44bc821f028e072445e829d054624ac82888f4828f05444bc8147062b0a8c47a41ab81663d6a0a3c97912ea087c0a8897d095e130436686fd0d961afc33886cf0c6615743eb87d30faa1f4405b829d125603448148293052a3cb44ac8223045e01bc02f85e10bea414445e830705de0bec0e2817f031a061c18a896f004e16642468029071605b40a3814505621984309415192ea41240e488bd035606a44bc821f060625f44a6855d209e24ac068829520a223d42b68db7064625640c58eeb02a20712828c0b701063cb2827c5790e3e19642c7504992f241244ba504d830e0624013504b831e0712824c21f12fa12bc2ae84c10da21bcc2c7857707fa257a823c18d03451a8e36086a2a08b061c09981a092d325a40b747138e06131210fc21f10f20a9c4bc46f9817a037438986f8a0830ea46e35027870a15fc1e8426b8afe0a2210fc97510f2410c4bc9041043e409c47a83ff01ba0a4c1119045012a02ec023826b093e128c4b7818d034109ae2b084c501de1b3436886570de609ac10d8592a08b25e447a85610ada2f0a813c97d0482087c4ba897910f2410c82083ff095e157406e84c501de409c14986cd12b208c434f815500620f2210fc879043e02a447a4649809a3bf210fc879208641044bc89750482029c1ff80dd0526409c118895912fa055619680dd052a07d4149822320861f543e884af0aba178426286cf0d961b3436886490cd619c437e85710de617d42c785930ae615d427a8155117a01dc076821f0362079418a86410b3218fa0aac1f50606055418981c51de60f8a821c1cb12e94106495897910f225d47bdc97d1ef6028c7bfc55d20813dee4be8f6d098a1b447bf86f31ef623d27b6c49f094a3db40d14f7f8af21b2c3688f550de63dfc2c782230aa209fa820c0c30af21be281fc5710da2130281ec22d063a070481347038da21bcc2b886cb1eaa0a9c06185791e821c0c10a80eca07704d40978026a073131c4b4816ca06f191c34450358c4a131a819c5e5070a1232818c0cb07a540be05a80af004d40b62ea814d08d540ae06780fca0530344813c22d0525409606980fca047060c246502180be081280fc36b01f93ebe7d784c0a03b14ac102501b8a2607b280cc18d0935405e2ef848c8e2715dc4af41bb8bc217ec0dd87131eaa0a2280ac0d10525404e02181f0a02315c4076500f9b860ed45df500d87662ed2805c0431edd402636986f6851715fc14550078c5e18f27f9c43f1571189e07686270b213f7635986848917177c2454fd1875233ba7d7c5fb1f571bf43664fa1842a334a7cec6870c75195632a863c9f1f01347b7c50d03e13db60c6896e9e87016c02e81c49e7f185c31d4f398a0e14f2077c3f901de131237cc0eb0b1e189e31386f89e6f006c04245bb8a0216ea795c5071f953c8e02181ea9e4310cc6224f198236168c1604ee5808e3b9230ec4a30c393c060eb8ff28d73174435c472783ae3f72392c25d1f411c8e7b78f6c8e4313ec791471f853a3cfa38ecf391e6d1c5e25c8fd08e2b0ebc7c7471180623e721a4c34106911c2e1328fae8e070cc47d5415182a6054237ac3371e011b5601c8f188d93140c79046c787423d0a33fc03b1e550a26198828884570744115439186720e421a6c33706990d4e19b835285eb0cbc17a428b86620a2a143c331050d07960e681e48567074c1594415867610521a7c337069d0d4619b835088230cec208441986761062209c33b0825123625c848c87a312f41e844898972122231cc67f0c7119be33f866e8cb719fc32d464b8cfe192a313c67f0c4d06f636a81bc8d4f1b54353467d8daa1b1a31bc6d50c6d004633e80108cf719f433d46478cfa191a310c67d0c41199633e86648c2f1b2430b46238d92188a379c6f50de51a9637a86a48d771c2c35d46fd8e2e1c52360c7170d811a7e38b869e8caf1c5c32b46dd8e3a1b7230dc71d0c351afe38e86be8d6f1c7435b46a18e3a1a82338c71d0ce1199e38e86668ddf1bbc37e46778dde19da0c2c70303091ab638186ac8ceb1c0c33a463f8e2218fa304c7110c111abe38886ae8c0f1c8c303471b8e4e181a371c71f0c0d1b8639286068dbf1c8430346dd8e36181a267c6df099d1b6e36e84ce8db31b6c267463f8db2133a31ec6e3099d18ee37084ce837b18f40de46398c7e06f230dc63b0379061631c81848023186c00846178c2e0042309c6130021184630880108c1b183400846098c120042794c1cd09f63ca2802c04f08c23efa18ac32d06290c461968310891712e42454469897611a2236c4bb08d911ae25d846a87a712f41e944178676105a801c4b7098512fe25b84be898312dc2604fdb867a3f6a7d8c1d71f613b8e19e8ee29f730cf47dc4fb786863eda7b3c52d1ecd07ce0ea81f29f1307547c444c5839613127c6c5491f193d761a08f5c9ebf0d047af4f3b8682) (ReplayFast.packedGroup 6 0x87466b50cb82ea0712624c5851891432625a90c7831a1272862c51f00b20d42861c2d71e3a1bfc860c62d1e3542fe17b8206a17b0bdc15f50bb807a07920fdc109058e0acc0fd81e4a173123c7db45e78bce42de36e90b58e0a176a0fdc65d0c8107e60e781f903f63cfa859c1090b3a105a005c00b056542c637786ea8c7b0acc332863ca15f197433950ad8c1218a2855c01b01753c7621b85971e39196e185865aa1530a0413c854d047d429e349863a8cab185434845498a9219547c650a588ee3eb2851c51705d63bf2850c4db0add427e00981eea13b136c2b3509b8a1e17042718566a133052c83290979e2205a284ac54b1e99424e2478422a123138c2e1508f802600740a0508d8aae18fa845c095047d422613d80baa10f136c28d8f4d07960d42842c3cb0de9420e2a780a1047d42062a3863ea0ff1acc348461d8306179430e460d8c1e183283ec54b1e7541ee1c581e4a0f3147c1a65077891e3cea83ac51f0c7d41ce21f8346a0e3114c7ed50618b3e170282dc11b0b460b0a7d5c54b0acd3e6e2858ee28e371ba42b2465b800600141158eff05650a1e2bc82870cb61c6a0f9c51304ee07ca7bdc30b0a8e3e6a798c5090b8d274e04a8236939f147c4e6c05906a526662ce81090829265e0888140931b01147df49898086145c0f8498180be08024bcc5791f55247e19685e10db9237e0ec81d7052117ee2f085fa8b97009c61385ca8c3b0a7c30e48dd8d66133a235c5d1029611aa46dc1cb018a3dec26348c5832a1262456c0cd019e009a334c4a3070a0f9c75446579dce0a52309c1cb07de184a276c5d5029a0bd20a3c0d1028e0a4a136c14b0ba211a20a3d05b016e051c2768234828f0c1482d84ed115a02dc0688095052a07d44e789d111b60bfc4c4906d0cd2195c0a3826c84df0864735426d9236025411180a3047a265c462832304da086413748ada0b602dc45648d799d22ce410b8db6915b0c1446e82ff09da034482d8095052a22b448e82a311ae051c4cc48ada0b602540688295115a0bfc29c88c5047a247c27681f50ada237a48fc0d11e12416246fc5391be60a8c78788fc918b136c269854d1189237645684ed01a20a540fa82ff13a614e448f48ad85fe034482d8095052a237411e854d11592376068905b012a0a540a3c0b30316051a46cc2a90b4a0bb2456c095047a22b426d84d30a7223167d88f631f96261a276c2ff060a13b4068905b052a025406888c511be02cc05b856d028e22bc0c6819b0ac20a8c46c84a31bdd235e184832312f208f2462c09501a202cc05b856d028e26040c6818b033608f445684d31ec63f2c462856311b923164c385391156231446b8323094a399a4c3cdf316ce085c689458d8a0a0d1a276d05b016e13b42c680d120b6025414a80b30ada0bfc0a389810316066c11e84d31f9612bc6f78ed7043a2d8a276c4ed0b1a15742b189208def1b3c36887090de6176c301858a89db16340e480d120b6025414a81f503b2028c05980b705fe13b418989811ea20f9426386cf0d9a19ac384869f20da1bdc0a381870316065c11e84d309c63d8c16182ed0b4a25fe29c85dc828f13b477381c5040e051c83046f791fe158c25783c707060f8c4bf8385130e063424e8ee7022a009a2c6c1c901a2416c04a829503ea02cc05b82ff0dee26047a8858d07ca26344d8c4c720da19be33786d6930313b40ec805f1f62009c26d8187047a051c0e2458d83923d441f284c70d9e1b441fe866b0de641b44818981054614e42b085770b191bde05b856d039224944ea88e107e60a8c6f083fd13623cc408686f71bae1b4c1c284c1139a127c80c506f856e0c6a798c92513aa26c415188e10aee163a4c5c09503b23cc248fcf0f131508d611a891f123541b60a485d305e941ae835826704c2334a835cbc104b62e5211ac91f0ac627420a3c1d9046a051c18d46bd8ba2419438686d30d7a131c0d38468a0d3057c2394faf8bbe3eba833c1c902d941962e885d891f705240a588faa0c7052481c506189b608f282fc187033d41767cc87151cfe0f0475a4115823204540e248e18ac2157449248dd8aba22aa463c13f033d22b646e88e1115a231c2af82a3064636da82dcf2d06f63df281cc1c9207141660c581c4a093062c18e49ad8abe177c25285fa912f41244e74887910e273c44d83ef1359221e44383f907e226a2443c89707da221a82bc0dd07c141566628bb3049a35b2495c14d125519261708648a0a70254828c54d0475413e2f29022a0930f9c4d65043a086225c1f9889aa0870fd41fb89cea06f16842e346258c4a03aa81ac1cb206a03b2814c36507c53eae14f858e9f4718dc3364f7b87a21a943684f6d895a07247a14f4b9b722f6c0708b3a9e87400c7d585f892fb19bc38d49798a9a36da0ddc225037525d614a81fd060d25be613829492d30d0c1a0849692bf037414a4959831606824a6c1b501d924ae2ea82f28d5318e435448f5893607041ef48bd80ae148479f46538c5a194a43cc0dd05251f5e0258fda8fab01047a180268fa73d0c0424315838203f2053cb391a860834674407f92ea01fc1f9897880ff029c03f831512f105560c681c4828f044c01340a780fe23d40a3897d02aa25e203fc0a7016e051c7d181c1033e1f5c3e980cf019a03fc03f88bd023e3bb424f806f12ea))) (q (ReplayFast.packedGroup 6 0x329277acef51f3d46160a485d32309468626385d121e5441e8d091aa995f0a8c8834aeb95d6085c65751d1897a40cc2f291d0a3b705242e99096a15f42bc194478186860cfc8348780a3b33d840f7804301fd475e0e180fca213074c88451d59f9e17728e9d1c12005474636086e2a39f11dc45551599ca645647214f59829e3d628d8c74d0e9e13ba3c3c78f0f2213ba3c2c7850f0e13ba567cacf0c2105be0e484c723621b3a091c12302dd4736091853902df16cc0b751cb8ba2176a8b6d16d124147260c68428a38f12bc25f51c5810603fa8e1c5b1097e470636786cd0e121bf42ec85fd1f4946fe04c823a9feb0724255843f1fe91a8e81986a3204d46f62d785b1117116d62da807ea37711d46a551b78432082c57850dda1ba46da8dcc4af03923d0c2fe90e0a36f341c1058d5c9fef40847fb50dd8432084c6574cb3843a084410b8cb29df33be486e4f6d8392130c2d785fd1ed9425e84b85d8926f0fd41f58936a07f40fc0744ff59fea13028dac15f05f946ce0fb8f0e9837085c60d519d810646728bdc2a322f511a60a68468a3630524319870902da087467f51af80ee418a429c3f910a522161f38884a35b2254150891a90a70fb442951a1854645b2567c21d042e2b3a66ed12f159f468466e8d148c232b3c30851ab8542226a8d4c06107b9337616882d919b943de2ef90f695b72b6c1678b289e4f3c9c0b64ea7870a3a9a8aec3ed039245728d3c149233633fa8d2ccf5042e2d125abcb57043a086456b51a3829244ea5abcd07042e2d5a4d8c1c9136146868978c1aa32f465c318519f821605828aed15d098d467606983fd01f9466e788816ca33305b478885d8a32f199c17a51959d7230141d48e9c959f07745678ac9059a2cb231bcac5059a2ca20b7c5dd0e1a18dc0b5c16f034e05aa425d18b1096216c14d88ea851f352c7b4828ea327257443b83ef12e546360338206a1bb43748c65191812e02ea5cbccf7172e0ea4681518b8546462a8c7c06b04092b2e565821315b545de0339176a31b32fc1238b96a2df03548b751078542222a86ec26104922e22308cacf15bd06f644283e7112906162d890dd098d04862d89064811b16c488340718b62031425e81c70bb21c3438286370d4e06f448f86dd02d205b41e88103011a177c0908071030a18428c5c2a1052e21b28c4c2fd060d461e0e485d30292131c36791858c6619ac384913b02d20b442ec518398fe44c46514f259e4a15928c0c5b10bb145fe02f805d05f945f60e484c690970a74153884aa2f70a7444f51798bbe1b728bbc2fb040d45d68bb858722e945de68985891a1145d62c28d06a2e700b456951718aba23da8b7c095051d45b6153885ca2d7043c15f5169838603da8b3c8f1122616c44884f93843a3e4a67fc5d30bb533ce67f8cf3075633b267fc3a7077a33fa875c6cf0ba643aa8b2c2dd033d458e1f7890aa2c33f3c2634d699ad208445b4515f8ba642da8aec6d10de6162a5e9cbd3074e2f428add15b19da0ebc5c7515b87820e9c5c8515987522f628abc095017542b6856812aa2ab16d42d989249d7b070407b4c099d423af41d48c08a2a700fc05d51518b320414159514fa29e097c12e8b96a29f2e341308ce8a29b0b6c18d514b820a447a8a4c4d509a20bdc85f801d05853b960eb8ee4a2130cec88450f5886e43d20fdc59d03f5152619c85488b97237c2e5497581b225d2887c431221d3c7616b8f1ca18713ec8614faf894a3eba46dc3ef11b544a60e59128a28f13dc7f750d78066435a7bdc2531ef5195e06c8656a04f032c8135033830640ca7f2c1d51fc91c7e198871e8e230cd438846d5839a1b528a2c0431ed5414e13a9052a287070407d5121886e44828a0c48f073144fe14a8236a27b01040bc8140a277174c1795139845a438a89bc09501220a4a89ac18d0931019603281c4a267033c0e25131887210fc64d512fa25e38d416c8c62a25f0b3c1668ca2a25b0b740d0476181a607123afc75f0ec213ba895d12b077a0e9c727512b9c7e0eac71c5129853e030c1fc862509890f4e06283f10aee0f4a893c5a10b81449604f84910731448e04a823ca24300e416c90f4870f0cdc305863f070e431288fc5990561447616f82bea23716842e151198a2e0b9c0f651178a2e0b9c0f85115934226ec1f7888aa227145c17385c6a21f0b5c88751118a2a3b8a839c03b20e5443e2f890f4a21b025411d510b809611647df40ef839603ba840c1d109e64202884c1090b3a18f2883c5b31385441617b82009f7314647dc510382120aca880c5330c7d43fe2a6823c881f1824207863e8d531aa41e850fd87de031481a50fb821e0b027edc04f1fb543e6804858ea177141485d50f78e121b7a87ac5971fbe3c6a879cfcf0bb543c60a590ef83923fd480146158c2a1a12850c4d1214143b628890049193041c093cfeb024d03261f988c8818f031c0648608a1d71c242ed4fdf9fbe16f2135c0cb04d5428e02690a2a1d30fe42628591a012164210fc513043d439e0888424a1cb144c80950e3832a0c72870c4af0bb2437e7e79002898712dc25685af098643767e785d89ef33de415950db8a5642fa567cacf059e0b4455a4acf95760b6456750d98256105c3578628a1af0b5c78d50d58a9a15aa869c54b072d434611d84db0409433e2a78398a19b) (q (ReplayFast.packedGroup 6 0x280c35786fb140d28660738a3493e7144c50c850713e6298a549c4f11526298c2838a651fbb0edc5304a9389e229841db8a650a26285650c89f3843228d2278ca1509e227ca51bc3b3151527ce4f983b307622a2a4f9c513076227b65108219147513c61da89ed082613c44f98a37147a00ec1d98a510a2606745094a51833a281251bc9ed13e6134c51b8513143e41dc1ce8a1c946f127c26983b3073a289a4f9c9ef0a260ecc50049ed942a104c1da89ec93e3293c83b8a5093db0e7410c84f1007a28f426a8a37152627ec4f9848f05aa29cc86789ed13e210fc125838a952713c401e8a3d09a641dc51c4a91887e0b640944a8d887e110453f4a87891e0e7453d4a15942a104a53fc4b9096e26da539c44d1f6d299e22690b8947b10cc5334a15942a10e421983b3076a0e7451e4a1589e20ed41d883b3073a285451e8a67868e3f742084a3d89a6289c28389ff151229ec83b8a82944f2a2c5008a7d20ee2a12208c4b90976165c2084a15807a2854283850d1449285601e8a230a260ecc5474a07833a281c78e8a4a9407165c25c84bb0832041c0ce8a0693d7025c0134413947a285425c84bb13d6299c01d83b507620ecc1ce8a03151a2a4c53f854b20ee2a1c083843508261acc34283470a0a3ef451349eb86e60dd44f58a91147a285492f8a8714e61a44359925708563ee410d8a26a4bf497c269851115260eec1db83a114062a3483b8a7ea4bf497c501804b2479497e1dd83a307722a4c53f8a8d0a9611248a080151f7d49762a59140a0f312f425d9078a4af12e425d8107082529ce25d837506c227ac4e78a72a1db182c4e74a3da4ae299c8768a03147a289c28c8fb9200a2a341db8a9324b704fc0f950eda4ae299c1dd83b9152643b4546525988b63f6a51ed25714ce49644f583771522086451e5259842e28f292bc3b514060ec40ce8a8c85631674158505184e6414292ac5ef09f61592929d01309a24082928c3f907e2256a927d08307bd433e05090cea49b3b9c104524b838e01dc78a5249a492206441c85b30fb549262da88170b621f1a2dac5af0b69035608680d5072d184603b861081ab035414952418a56081a145c0cb05151c7e02681ea8cb314e40618f410cb21c7a613c1cb07f2131a210c421093904d6280867f0b323f7a097c135025e309c0e28189207548ee46f8027184e017c14a4f179e2e0492913c5790db948966868e9ea24349046e18df1087e313a096c1c1016e067c8f8813b115904a60968005025106c60d883d0a0df0284841906f004d430e21f838a8a07140c8904f1d89f63c7277cc03321851ae625086b8849b3be412652218a0a489a90bc551242d40c62bf9030a31f14b48c7440f8676103a354c4bd0d510e1e28f83868c7b074c31e428786620a1a7bfc3f71efd3d262c884c697e73d245f983b307760e845ef4efb8086491277bc3b1073e36f2126cef724763bec1268bc28807207c4138403102943e6689922118092fce5f983a3076a3a0a5f9cbe9073a2fca83dd0dd21f13f0e666838b1b7d3b56283856a97db0e945f64be3886e2f8a5c8cb93073a2e42686ced5086a328a616c03d20f5305e60b8d0d1839305e219843f182d16fe280803b087e30b42df4f21a44a3c847e152479782083c5cd52458a2607ba921c3b9077e36fa920d24118aa10e46225241887a10ec6e450f9999a377c1078d28994f43e425f4acb9596329a91fc4491f7148f62218fbea4773bdc1278efaa473261c91bcb19043633527a3cd5f1e8e2d6291ac3e9135148be9178d671a2608345b3522fa45e2b741078af2a45f086c9175233887210b45af523182be11ea659c1d903aa09ea565ccb3236e2b2a1c5d0bb0a0a00f41c5522f996a0854689522d88a61f5a915c2f705d948a65a6839d07662d42913c4fd09ee344a27cc4f909fe141474e4d59873a3562911cdf7087e314a7d0c5970b322c92560cfa1157e2b042198ac89f433e8421f843516bd3e865a484371681343621a8d0c9a5f335466583a11999329e6538b1724462b32653cd2f1f42329a697c21b041a34ba912cfc3086e10fc6e052238436083c5714cf98b2e16f2678ccf1182610dc67c5221849a366290fc01d085116ee01d843f0b7547e62d191f8a43b00e455f521789fa3dc26a9c05900ae354a76fcedf242d486e1d083b31b793b7e76f8d750496335290ccd6d04aa36da770c2511dc235d290bcd6d1b6e093c6625215822a1092909cc95086631f2790cf21189940268048592a42343e426040f9838603e2907d20f07620e7c71c520f9c9e0e7471f422d845a09ea906c3f3112d45862298fb8830b174c0c2513b8b6241768b09064862344ec0d783109f33135416147159f32417438a83c3077e3a0a038c5d1029601c28cdc14b23364192905c13f034917ee2ae85faa4130d542395207812a09ea8e8c4a723a148161f589a6a40716242c38edca4030b4c64951ff8e0a46028fec1cb098d47ee37e85f4a3f3046c214435b86b601b28fbc35700d947d62c48f0ea207166488151f38346115c0cf51f18262067a8b2c18b22ca0c6a8f7c50f0acd47b60e49198a3d7157476d51e9875232027d7c55d1f5d479e06983dca3cb02dc07b51e3863608fa049c093012207121aec38108ee0d728f0c2c105f9477e634839f18d947762579002a3a716c48e951ab8b62) (ReplayFast.packedGroup 6 0x3e60ca849c801300141f280f9097a12e425b8475133e00244db40f9897612dc4d989c708f2234c25e89a3008a03e21fdca5b076229da1a6c39d073e2982004c3db07be11bc0e0849c800b0014022834d15120fec1a68009008a13c420889ff08ea4002208c005008a0d341dc8a88869b13c41a683b1076e0dcc7d58a64869b0dcc00284f1082629841d983b5151627f42a584110a96104c280800500120e0c27883e515020d34023856b141e10fc34744118866104435a856b0c8e09dc13a8a53144228cc01e86c8869b152c7a6907d068212dc237841f20ae1a6482981d70f5e28cc51482851475002600284f1097212ec25b8009138a0e4c1a6841906e6132453083b30ace2a2a264c4b7097626cc25889c8883301142788a8907620ee4531900113fd0fee1d88a62869b002425b84bb008a11e446989c701f312ec25b83e50c9201bc8128077111d01e606983e0800b03e40028009897a12ec25b89a2800b0f9420984f1008a0fec24786ab06fe0dcc3728383097a12ec1c99057000a297c4f18a6b006201641a786950c8e0ecc1da8a8513f63cd4829827713e228c43648a1e800b0f94209804507f6123c37284f10d560dfc1b980f9097212ec2cb84c9069a1a5434886210d66104420c842b0866001400489df143201e40b1847a8993295c35889e0869b12f425d834d069e13240008059147a277a355c6e5097a12ec5378a830d560dd45318501086628f4208800112291aae54186e514de12f425d838113ca1aac02c8411122b41fc1a746e586c20da41b389e514c62a0c358c0310a0228f21fdc0f9097212ec25b89c481f303e41fd46ad813e0e62324c605035a06e478940f9882603e42478649087e10cc506819d076a27ea07cc6490856123c07c848f0d191aae8028373150610dc508468d86aa0f942d4c47303860f8207cc5a9008a13c425e84b707ca0e5c7a689a7002a0fdc1a4888314c60dfc1b380f908e519262478475097a12dc4cf804507ca26f423b8355119641a482b8983236624ea2d4c3fb072614ec25e84b708ea267a29dc413097a12dc4d485af13550fee23a84b481cb11bc220848f2282138c211404587f6039402283b3131d0fee1b080e5808a0ecc0728fdd008a0394278853b076e0eec1fd8fbe8a77039402284f1082610ac1db83bb0d1a0fee02589fc81cb01141d984f107f6295c22983bb01c90fee02285830742104c1d984f509e20cdc28f90790d22182c30786ef0dca14ec1dd83fb0b52114c07245a994be281c4fa43fb89ea11040728a5b13ea123c83b91f914fe14fc52185a903a61b62072c98d1dc63ee4324404581ca01141fd469987b60f8404b80db004d19962a584ee808b13c4209804508563ee47ed898d0cca10dc21e8045085613c47df8015131a1f5c7dc86aa8ccb276410d8a04808b13c420986650d1a0054025804500a20d8434c84110d571aac10c821b13b91aae4f78a1f14420e8c92e8a1c8d331ac430790791526086c50d468d9f7e0d84229844314da2a0483c907f0821199620984f509e212f425c84bb096e0f9424f86651f7e0d841ba845b088611d44d189c520ae0ee446289950d1a1044358860f20f22a4c504802d221e2932346c4bb096e250c35589fb20a628c4112821b122a09dc50f46658096011402883b90c93280c4f743fb81ca13c420983fb1516199432486b10c1e41e45114665885610f47df804f14251926278841308222a142218fbf00960ee450043fb81ca114c7dc8a2481cb03941da80e507f6104c27a8649086628f420880310d62279c307907906d229c2324c649073a29f2324c3b107062a145458a27091e138c5398a8d14250fee20983fb076a0ec4332839d0c9209dc346854b13da41dc50f821914711a3e13b82410d3228843478a528d3309dc2a5824120ee27c450f868f85aa30b2346c4f5147a00f401d8a51144119961ce86490a9613d44fe868d13f610cc51e841100621994358468d891e4504010809b013e110421284710389199634c860f20f1192632483b513f119261d88241014609dc50e8a4f05aa0e2c21f868e87f7104c27883b507620e743568f3314ee15ac2a68a4f0c9210fc1fd464989ea28bc3328a750d1a19241a386810882182c213907908de29a2324c03d007628743248a0a8d1b28bc5228319061612dc22089908ccb10cc51e8411007a00ec35a8a1d14161994324868d14891ab679989f88d3327dc1b489d68d1f27e453b83fb833a282a072ca650d3227d44c78a5720f21a3c3568a35097a12dc2c480e507f5263e1b489df043a28d234cc69904ee285234cc4f10ad612f425c853f0a96153452d8a2d011e0e4434c860f20f2263c52b49db897a12e425d84b7138a0d544d2498f897a12dc525904913b60d5448489ab0646263a4edc4bb096e265448a832313911aae22189e289e313c428c89f314aa1aac4ed821b142d276e27889f30a322954355837513b91aae2c184bd096e0dd410c89db01ce1aac1fd4a9386c2278252ac5110a32289652a8a24951f043c0a04a5586ea086c4f34a2386c229c2355c6ab0c1641e41b08a1a9407086c4eb49f389e2142c4f989ff0a1614441dd8a8e93e713c428c850b1446144454784d308260edc1d08a8914f641dc0ce8a83142229542f7850289e3104c2788a9313e629941dd89f509a60e8452d907714be)))) (q (q (ReplayFast.packedGroup 6 0x1f82509c1370341172627482c509ae172440c8969102212a430088150aba492476d4a11830e04c40d04a0f87e615749084a0d8626257a505d15b172d28266388ce905b239ba503ca0505aa230a502ca05183a0b2c6074a0585920b5c66f4a0399ce28061098ca893ff27145f949fd93aa272c1d489c993fa082c4e449fd974608645c349fb8292419a4fcc1c3052927de268909c90e70a9c43949f5851a412c87f49f3a20e45b24f8d04d038a03ec056861e93df216c8b1891a93db086489749eb87660e8467649e392be278a4f3c4d32121279609882ec93c7043414844f989f2488467b84f319e927864b983f510ed277e4af810c93bb09c411d49db848202ea4c4c2e713111ace3598c050d66276c5fc49d78766275a4edc6b307662f9a4ecc9d90426086465a49d99a26082c6b349d787423a024d4c54d135127564ea8cab042633d24eac219041635324e5c9cb0432082c6ab49cb9a02084c65649c984262e524e3d1370175271606980cd072d26f62cc82b2936f481c14049b384e24432005c30b001608aa4d4d0ff0472026414a49a7a26e48ea4d2c14b1e4e11aa4d1c0d1052925e61fb8978932b054c8c649919fd604a2392cf9f0e4a3b82385c70b04ae453a385c70b19aa098c5e1498f9b560b3462a498d87fa01e2203c0590a3e0cec01584f303a202242a386d90c76183c30b8407139d233e46783c1077638241bc88cf0782367470683c10776233c704837b043a2c7a4c1c51703dd247e86788790729245604d83d7072923d60318292919f0db446748d589f6165c8468cf8919f233c1dd83c308a63882467c8cf1f720eec46a836d0436336a470c60b218923561b683731c45233e1dd8375119d234e2478428919f0db459148cb859e0b5416c8c569187230c16682d31c09230e63982c718c91b16734843f1c7d1a962838566891b138c21443d189aa159a0d4c3850bca060c819848d0d8a06a435283d0918314547df44cb8996436231cc32f029218e245cc3f31f5d03261f380c88df3128c1c2848d89821be424648b1874e3c12452c1df1599223e8148f3c908308542ed475b8aba201a1bec2d119ad0a8e8508f38850f0d548f34225919e1d6c112814711a20df445282a311860c8c4668caf0abe36dc29c90a11e7236d2112c8d10546230c2f0875b06fa2294458822505fe233446588c122f612dc2e981f7050d0a8e3ad818b06fa229446888cd0abe14e41518eeb119641248b2912d093e201c42081470ada44343388df2900f0fe480484c48eb70df445288d1117217148de8325119a157c2b68e6e86fb2334403884106fa22c42bc80b7119612dc468875b0eba14e414e888f05fe04b48b288c101f6230c2e983e5123e1bc47a0488f919a14e405b88d1117217148de83071bea36e419088c303163bac0cf82b902820134348828086fb02dc46688d1028e3df4796903d117217148de88c306420df429c8e6c900f232c46688d1100e40f446182a7111e230417f88b90b8a46f41908db8911f14e48758c2683730c840dc4807919a22c414f85791196234429c84af21d11ebe14f85790b23309c1fc85908e330ee41db8be88563042415846e58dca3f4467e46e587460ed467646b38d660ed41e08eca8d673a741dd8e888d63467c0e244c987661322355c4fd09ee140476e4699876a0f0468446918a0e19c42b3468f8ac2158c4e1468d91c224842b189d48ce3136c269853c8ccb137c26b853c8c43138426c853c8c0b139c26c85668c03139426b85668a7741340cf44c9868a1c741da83b1180510661f98908882f10ac0954411820e10dc1ecc597082d0e4e1c98c650866317a1c9c43f086a38b21a6c5111f5506e615585d30bc206e48ff431187ca03b20dcc6670ce20c420c9ca9f15660b3c54b404583260112004c03f13d500161ec84bd096e002425c89a5069a26ac259849f072600142d286050c0217044d484e30b3e431c7a681b90bea1c641fdc7090bb106e61dd81b887b3002425e84b9096e26941a684b3072600147df80150b82138c2cf8397218d0d361a68393000a442c002834d08c606921a6c009097a12e425b89a5031a068c0028009097a12e425b89a50a76063425e84b70012201c25c89a5000a10641a683d909b63d341fd43d98822126a1c9c3d9000a143c28a84d300123d341c980050a1e14543104393940206e61d989f4801300140dc83e5099211642228455001210641c991ee899300140dc866507ca13247c385c107b2123c18285a98b5211ea264c1b9000a0f9447a84c90832143c7d544c98cca001428a85c083731a3433280050c0a12e40d681b9097612dc1f289c506aa11d426485c08d1b12e425b89ca8ccb12dc33284b907ca00142cf84bb0b522712332c0050b3e44d40028455000a19947c3830508f500261ed800907bd1996002859f0d1916a61aa85a88c9313bc1c9849a8c430eec1da8a648a77167c89a44f1832a0c6a264c5a50a2a14241c0847700de466446a441988320ec41db8a64883328dc53044138a121702208c3410a1e19921ecc0050a1e14541ec8a7d073a29921ecc3a10766296a022c191004d00260e083d9093900161f28005097a12e425b8009134a276c1ed4009800a011420983e50822002437283da8013104400283e507b60024022841306ce0d845318439150e2a22208c53b0011) (q (ReplayFast.packedGroup 6 0x1e2e064833d06861d5e09f8464897b0cfc1a1814b029212f2064c5a501921dac41c81c908aa1c5441587570946400a3abc6cf0e1217e619f83430bb241942f5c5d30979157e23a87e282ff0cfc1a1879f20d21eaa064c7570b4a1154257811f067e0d040bf878b0abe12fc80183e50396072439991e70191157e38a86cd0dfa06840c587e70abe1f142fc83230ff105fe38a811f1f9a17ac3b187330bbe072c1fa8f4320061b3437e85f502fe06822f5c11f1f9a0cfc1a085eb07ca06840e083dd07e6284c3a245eb823e06840e490030d9a1bf438a818b0fce072419e8341225605fe2ae8715104e05fc2f581c10df23bc43c8478b8e2a13a426b84e509be46c43c181c90bbe400c36686fd0bea15743c547578856115409f8757095e31b23f2c33f068642648ed8775903641a43f247578e2a169401184e50eea0904191801f047606840c587f50eae177c25281c9187a400c12988cba3f61b323bac2df0e2a169416288cb034a0d041a184af192a321c4d28c6104e216743ba8c3c934b0cf463e838b1831232e27484d709ca0cf426f834123621e0c0e485df094a400c63e8c870d9a1bf41d385f49187007c3a847498e92009440748a587b61d623f6c59d0ee91f9e2fa87c58bc2177c3fa47bf8662007c3d847978aee15e440487c70f611e46407855d10151e06131838a8ef70cc400f879a8eeb042439fc30b05663bfc7c6431783160c5a34ec0110d3a0e42381c3f50d47072c81f466587f21c0a31ad0ed0d01189e2bc8577101a1f1c3dc44bd8fde41a441143eb89461a8a012c33f06820092188c23f04fd06ee19181ba839b072c1fc9210804b0ff48f3401f803e0092038c1df19a9007e0a384d7003207c400f80b70621007e068801f0046139426f8295202a08f485f8eea804b1f1c1f5849f097a01c40e680250f8a1f3c2bb82a70f9a43a41e7c53900fd009600f82ef09be081c26b801903e213a401282bf079e19941838acb02ee170c308c8cb11850f3e00f82ef09be081c2748025057e0f3c0ce84d7003207c43e384e906820ffc30086650b8634bc5028a02879f135c00c81f109ca0cf41a083110ad6282a188c601050107360e684bd02c60bbc3e3801f09be0cfc1a1820713f211cc50b8a13235d073625e849f0f8e0c143ac87670ed215dc3b282a7039901c61f584bd00e20c4417f81c70f8e1f7c3f680770fd603141f88577054e14e4313431187d601c417f83050ea9073629c90e880e312f424f807109d2135c00c83111dfa073430883030ed61d4c3b485c3064a0f3a308c4e909ae1fbc3df83250b861fb41e7c5b103be33aa188c7c7207a0c4431a81cb142618441e787ea8c6b1f9c18187648c23072c50984c50d9a1bf41e787ef0fba1fb42f083211f490f3e27484d709ca137c19f834320d20c0c3af876b22761da2188c75306061efa0e6c77506061d3a038c4bd0f8e13a426b80190c223bf4188873f0b8618d40b18fb5060e01dc2d884d700323bf419f834113d22d4c5a58adf039a01c41928b3a80e30ccc3bd8781079e0f340384635838e058c3e3833f06820d0c40787970fde031483488231f6a052c03b81df054205b44d28ad50c6a0f34808473f862218440b184bd1f6a01dc26b80191dfa1e4415088a4862318440b184bd0f8e0cfc1a187710f8a1efc83487c91f6a0a8403f8077029603140e3833d067e3c540b6852f0c6a0e042b883108c2312f424f87c7067e0d0c81e873f20d218443e287c9029601dc3e683ef2071184681e87c7093e12f439f833f068641a40e386110ffe1fcc3fd85b10296174403b91988c2313a426b8025207a0b042e1801903e2058c7da861110723f041908b3b163a0b3c568461189d2135c012903d058212f42e1801903e2058c7da8a190c2206740cc91f30281286619085b119d63d2c0ce88c28e7f1fbc3df87dd06421f9c50991c30fd918460b184e909ae00643ed8fb503e2170c308473d867e0d0c0a4814b0e771f9c834881c897b12f43a147398e7241a439f44bd8f8e1cec25e849f06820d0c39e8739065e1d1c2e987450aee0fb425f86cb0dba431c3a085df0e911cf63a3833f068641a439f85d10f8e1cec3a283ed0a7243cc25f43eb87d619943a387450a721d1c3a287c70e76286c3a1873d0e8e0cf41a183ed143212fc7678e970d9e10cc38485dc94371d143e3873b0e860fb423c84750e661cfc0e491a09433128438a8740942f20bc41687650fe220721f5c7c70e2a0d0430083ff142e0fac413880b0cd220b21f5c2a707d615746f04a178682203c4158669106128561d38ea894270fbc1fc880a92d32ab4555847f154d1fc629c924a87d70fd41f588088fc315c43688c268f8f0cfc1a089ac8efb06fc0d04715831a25a22e4c4b1094e20aa15ac2b5067a0d043008714856b0ad40e08813031a204419f83410b920f7433488008b930ad40e085c9067e0d043aec3e307fd172640982b5031a20440c584d70046139405b88150efa15ac11e85610946399c6cb82451bdd0ad640989691022206425285c90f8e284c3ae81c920061b3437e86cb0d7e0ad43f889691022206425281a3067e0d043f080b70e7a2054819861d10021e9c4d6c0dd07c51f8615a87f112d2204440c877d064626b440a42b592d2204440c84a50b921f1c509875d0392205c80186cf0cd63bac15482b52346) (ReplayFast.packedGroup 6 0xa7c00741b7905e189c1fa8007102e12ac0e584c10da215c40db87b90f8e203446d83af0c2506de1fa81cb0e2506be649843318f1060600384e909ae17044198007102e0cf41a188390c0212c42ae80c99da23a642198eda804713dc8a3851f1f39006627a86550de9001e00c8831000e13a426b85c3003220e423c8023093e1dac23a8823097605b400f87bd066212f40e490030d9e1b2c35d874904da06dc4158487244e20da011c7db0ed611d4411801f067a0d0c232811f036e20ac25e80230c6203240b440238f7a20dc2bc84b902da0cc401184e5067a0d0435b86dd04da179424184810ffe3adc7278fa920920b5430089dd19e634420b6c33f068617442f540c9839220c200cc479066606bc00c87690eca05b48c0870d0da61c14198833f068212dc0db87630bbe129436e84bf0afe0f944524019800e00640d7833309d2135c2e1842b067a0cfc1a183890b6206040e481b70192119408f87e5213212948018ea51d361b3c319870902d6177431a8710819307242d88283067e0d0c24f8457200618043678709230a41940d68143019241a433287ea835b008c27280b71fce0c420c0c1af00320ccc1c48331036e20b42bc8181035a06c441290f72301060600c81af06660e242d8800709d2135c2e1838d036e127c0d8818110490e3619e834308ca047c0d8873d212d0e26419882f036e20a40e484a520060e2419087fb031619948f980b70e8d0e260db88b910510cce0078479035e16c400f875108ea1ec43d581c90ba243820d7c479000e1d4c199807f0e561dec21587cd039211d43e481b70f96129480186cf0da618cc35d8709035d0cce1a083430bc2177c3e180f90f9506be25b83330ba2052c83290f104da472c37090670b5a169c0d7416d89d2135c27284df067e0d0c2e885d30ebe41a43aa4019800e0e241c681b70f96007c3cd802309ca08ec0b684d700323bf419e83410ade12a42b18ce91c86394c6bf87cf073a090c2bc8ca70f990e361c484d70032001c77e816d09ca06dc27485c3071a16c4414856f0d1a12a450484571ccd0e3601184e5003e08ec6c08ceb048636e21c4c1b7000e05b423c84e909ae170c27284df06820d0c3b8874f0f0e1e0c2d88e631caa11fc8e08785070f07248ee416d8046139400f823b02da1dc419190490f8505b601184e5003e08ec192832120921de2003c479000e05b441281b789661c520b6c00702da20b20d9c19f1d7a0dec8a1416d800e20bc0d8883102da127c0c041b1867e0d0c2e885d30e7506062ef84b90aba1e5c3df86dd0dc21bc40c088090f8e00943d889790e850606353867d07d20e140d8901682db001c09f882d0f2e20c441787bf067a0d0c38a846508ea20942d2881d02da177c2e883fb0dbd05b625d84b91035051619f83430fbe41a44014143867e0d0c39c40c9903e19940bf40078bf2032419e8343000e04fc232849f09661d8c2ef81430eb20f9c25f86cb0d42409c46141438ed212dc27484d709ca137c3e38751066211d4012875f0e6617440e590030d961b742bc8766800f17e4064833d0686001c09f8465093e12cc414814308ea20820a1c1c920061b2c35086cf0c66177c0a581430c06051440683e70df20e140d84145804a3f048334143a006177c36584b7028620343e387b906621b7431388328287400c36586a107ce409c007c01f0f71001e0e480c9067a0d0c00386330d9e400c24f8756800f07242fc80c9058a10ac199833d067e0d041a1814320d204fc232849f0966400c36786cb0e121afc00385cd0b9e1744397881b001e17742d6814520ce05a4016816d0c5218ac305863f0d0a0e241a389cd1ce105b60958f1b0302122a007c33f068641a42e885fd0392400c36686fd0bae17d42ae881e800f072480186cf0e121aec19f834320d20cf41a085db02da001c00781cf03a61cc4397814b21e211ac833812b0c5218ac3058685218a1c441c28e0705ee351a0b6c1c920061b3c38485d90b5a169c2ed86cb0d7e1aec199816d0bfe14740a2906702d200b40d7826d1036122c24481030712401c09541af805a14740838f1b0c52182c357863f082a15ec862846a828b0ccc0d7814b028a206c2459017082a0e2446e416d8392400c36787090bb6176436586bf0d761b4c25b81b3078a0e1c0b681b702960e321e2c1c920061b2c25b816921e206dc1c6d179103506ce136881b0bbe122c0d986e0870f00b42d386cf0d761b4c199833d0682041c78d86290c56182c357868507b2105438885df08d61b8402c90c514b20e34304414383920cf419f8343027e119424f90030d9e1c241c389fb02da050c0a584730fc50e1e33583870f2233fa1c3c78b0b361aec0e482c508560ccc19e83430e5a04fc232849f20061b3434f855f020e00b409586290c5618b430586af0d0a1bfc20a846b20ca472c28f91470b5a431446a838707ce0f122cdc59b0b4e17622afd0f10abd1e2e33586bb03920b14136878b02d205242af478b839210ac19e8343023e00b4232849f20061b2c3cf8103025618a432e84b30f16060c2af85d3234626f42ec479f8d7e127c24584b30f151e4610a906c8f1711d440d45f98ed620e40e4878b093e400c36786330d761c241628475104609b42fc82ff0fdd17e625e81c913f633fc2fc8169005a13d487a47498662186c06180cb0e91))) (q (q (ReplayFast.packedGroup 6 0x2044d380fa8687452c7e3914686830df4661433f87fa3dca19ec1050b3218f2199c3e5099106460c88420800b001452e43318392438214fc29f1efd0c8e1a29228863f15dc8ae431783a21522188c217236d0abe0c391f08557036c8fb428f90f20a3a14ccba704962e2a14bc17d010908a61fa8625098107ee2ce865b03f507660ed81d9062e0a5c19f82990f26077c15781f703b6075c3bb85e1062208a43b782ab1a690c460ef81f70af20cc40eb83050c421e3c3a685390ba641b4515897c855f076c0ec831709b2139c19f8569055e077c14b8579067e0cc40ed81d7236a0a643c987770efe178425d878f0ba21b7c384853923950a6614b84d909ce0cfc2b48298852f1364273833f0ad2077c0ea81d90f120a5c76f429983be07540ec8298855f077c0ea81d90fd21dcc14cc2991dbd0ab62d88db8845308a43b787c106461f62114c22906420c943bb42298f260c7c3fe42279b420c2c6b841df91be077a0fccb8d048e32ea0f1c24304b22ea20f0c07702d5077e1a1834106660d040eb81d903be346c1058d6c83bf07840f1872906221e841a081df0f3a08a41138243067a0e1415782ad03f10e160ed8d9a867b0d040eb8d2283bf0d0419e83110f4213ac0ed81d509b2075c0ec91b50f520bfc3db87990ba21eec2e185e123021c1c37e85f7070a1db40ef8cc10492335a1c2c3410f6e1eec19e83110f42178417f879903b6075c8da87a90ba2460438386fd0bee15446594343867e1db21a0c3110f420cfc3b683230f750cfe0ea81d90c0a09ea19ec33d0f321eec2d887b6867b16940ed81d50f6e0bb409f87a50b5e1eea199c7b703aa1ecc310853919cd0cb61688cd88623076c0ec8318856b3514675820d167506de18285c482d3174c0a486330cd61c240b491a30bb2047c46c41b18a563ec2093c03b024d06b601d88c8830707040d0416d82da3bdc6e9839d1b8505b66e88ddd074a36fa0a2cfa1165a16745af40c9977236f41e08dd6804b14041a3401f8ace09ea007c26503f5001e0c1801f001e001c19f8341068603243fc80f9104e12e4253882d028a100c83487eb035a0f9425f86d702da12141c2880b004a0f8c23b8745017a1d9c0e5863882db003c0c180c9105a0d0c1a0801f0ff203e400381450806209c0d683e5094e12fc367870902da0cf425a8e7e835b129c19e833f06820f6c40583e7070a39ec25f8fcf02d90516064882d06860d0400f87f901f2209c19f814507b6202c1f38ea6828b03241a18145103e20b40c18341003e1fe407c8827094e003c003833d07ca12fc3678709035a05b619f834320d21fac2e984770ece05247fa85d8828b03244168183001e05b40a283e50d7905160c180c9003e1fe41a1834101f2209c2538007067a05140d6c4b51d1d05160078183019205b400384e909ae17040a2416d8b5e20da0a2c34106863ac41ce8ec2819305140648183003e003c00384e909ae1704300816d0ffd051606481ad06860d0407c8144835b0d0c1a080f90306001c27484d70b82172419e83431be237942198dc2835337bc4588dd282db16bc2ae8df68193060c00f800f000e13a426b8341068603242e885d3035a03e42e485c10c0205b425a81a8835b0cfc1a187f320d21f720c0c5390bb503260078183000e13a426b834106861704300818101f2172425a81a910620fcc25f86cf0e1203242c285da81930cf41a180c8835316bc8f5418189d2135c00385c1001e060c00f87f70ffe12bc2d7855d03023b6a0c1c0070305007e003801f03070ad40c0c1b7096905fe6048bf51d0a0ebc5f5401f83020d0c00f84b1001e16bc27484d7000e1704272833d0682051475b8e9b074e0e7476d8ec90d4a0dec76c8df1043a2d720a2c0070969007e418800f000e20640c0882b028a203c012801e828b128435c8823028a05fc365418186820d0c863417f8d7e40ca0a2d003039211dc3b54143a256394c72183a51ccd007e0078007067e0d0c00f81450f8e050c40a882d104e1ed43a286b9096e060c06183f50396207c8fe90690dae1fac31c84770ecd050e00f81450f8e0cb40078007030212e42f281430362204c3d887970e86181c37184a701860a7c1fb85710de61b042c790230e2e0ebc40e80eb08ee071c3b241438306179425c87c7065a003c003833f0682128c1f984bf0dae1b4c0a186e10af20f8c3d38735017a1ae40e5817f0f5618e423b8750828717442e9817f0c3a050a0c0c32d001e001c19e833f06820d0c40888250f5a06a43a084ab096e0fcc25f80c3053e1ebc2bc81cb22521b2c36892111eaa1b742b883af07820a242f180ed1ce2101c73e401f800e0cf41e583ff003e06b42bb83e90302204441287ad0e8212ac14f81cb11b644a490880a30d8d06b641688270f6a0f9c1f541a9867e0d0c2e885d30ee906060c084a307ce06a20c0c32d001e001c0d891d110250516196800f000e2004404880b100a12dc35c83f3094217940a284bf0ba61b4c3708579003e1e8a007c007102e20bc255883307e612fc36686fd03021fec00785fb107106060038341068603e425a8180801f20e400784e909ae139426f83210646180403f801f0f0e06b405b82e50501003e3a3800f105e0fd400388170956072c26086d10de6007c3dc89791065003e3a3800f106506de1a08343093a3f8424a400f836e) (ReplayFast.packedGroup 6 0x153c7d38ef321b60c6a12bc1b10102090e12081e303f219f4674824919760a3404a86e31e124164338823c8103095c12f824503f200fc0d88241010203d42b686e08103078c04089a303f2078c040916f04dd020612b825f03f200fc0d881e303b2090402f824301a20da482b825b012a02040138d0919f6045412c8d03079a0a841bf91748543051c4ae8325135d096e0f19015048707e401f824122ae095c12f824503f200fc0d88241048632fa12bc1b104ae07e407a803f048215b436f425783c6096c4d181b103f2095c352426f807e276a12dc1f9007e07640d8825719d2092465d809500be009c0f1828d19ca090408a836920ae09641d08ce284b302542a78fa7092a0e6a12bc1b119ca07e40f1824104ae339c1bb836b19c2415c84a839d19c5095e50082570102405212bc03f0487017c04283030413428410341f9841206c48a781f90a9a09042b585070dae1b1c0d8914f048207e42a6856b0a0e1b5c12e8242841308247be81e2841306c48a7820904ae09740d88b950d4e0dec0d8825704ba1ae40d881e304ae09745ca836920ae2e4c1208589054222148d64257836207e48a7854d04823b540d88ce704871af40d8914f03f2153412082430abe3382121c1b1171a0ed434241b184ae096c33e871503c60df4068826f04b6095c121867d1afe09645ec81b11c860dbc1bb80fc8363235c28280d1012a00fc02f8481080604546388e61086a06c21bec25b04ae090c33e8d7f04b22f640f1837d0e2b082c6a1437d83b20a3446b803f00be0df4042426f84b6095c33e826e8e273c7c03384028e0f483c38346318c623972383ce57074a3932360c219042e2cda040c09501a2076401f808113ea0e24850918c8413141c12090d503f1078e10481e3048219f48a78707048a097c3608cbe8e0f078c33e914f0412090467482490d8232ea378c04b22ad1a961208ce904921a9465d42098412078c33e86f10dfb097c37ccadd0deb087468946f18412078c371cce70d7b0874568420983c619f48a782410412091412f86bd197d08260f1867d229e090467482491976082450146e1a2ae32fa36fcce90492455c65d46dd805a443a0fcc1f9048a09745c446d799ce09745ca46c786f61a9a35ccb950d4f087454b41e38d4e078c12086b90d8319c488646b98d4e096c121825704820a8c6bf41e384b2096c12b824103c62f6428390d48d4f096c12b86a70d721b0482988d68d83096c1218257048215b46bf46b984b6090435c90530d7b08244ec46b98486095c10c8d7c8d4f096412b821917ad1a9601f9156841300fc02f910d012a136c10482368d0b0dec672467f812602ea33ec2410ad908260ec80270412063c15c831a8ccb043c01346498bda17cc6dc43418c920d0232ac05b23511266022849882c3044c0b0464985b2263a31ec8c5210518e619b833b1b9518d629f86d88c630b64635462b9abe34fc2f98d5a8c4f0b4c16a8c548c4b0b6c1404621976a36fc1d18dbc8c3f1f4490d8dd7073a371a308c0d103890cb6308832d1821177e0ee85df042e08645b4461d83820f847ae46098c120b6c30e8e028c1301bc304900b1cd518764c48e6f05ca31c41ba86139c8617de01d85f68c132ce46db8213043218246a18ce91f6213448094609842608646a1817719d1181e08d85a32179113622690e68c0b165c20a41b199d218141668e0305ee06c2302c03b068e1a0432e81b105de0bdc1588e028bf7010c4c1441987d210620d8c1b11cd617ec67482191b6d17ee0be8fb109a2017c1009013028e3eea0bbc05f0086076417d860524a617ec6388177010a03442eb45fb8c0a402c73582f71c060bbc4c48e6f05a2452c33186870bf5181617b8e0305de262473782c505ca31c48a586630d0e17ec1bf8e6a8c0314047f745fb89ea0dd48398e428bf30b448a545f7887e19fc7c280248beb00840a045eb8bd617d464c843918f517d6216842f190517ae9098c9e8bcb33fc78889fa8bc702740e245e185b2430a2efccd71bea086c58d45d989320e522ebc47f0389173e22d8fb88b9b483491a45cb89aa14f22e4c2711f11170e2cb90808b5b014483845a79156461c47f459b802608122c7c457227907ee18581fa8af70b7417b83068af300ec4c8413585a204d22b7c13f034115a60e4905c8abf14442b54549802642aa29dc0d307fa407c1f044698baa11a2295c03f0fa514762868f7689df166427d85ef0a8e16f437d864d0cba002a20ac107086a1052275c509223503e679780f889d312bc254896a89cf0f0c6e344e59b42378c1678ccc81d7072c07544e189660e62034cc5518820b3c606406580d2019226fc0a10a9e08ea26bc0dd111d0cb61968cea8993036c01344bd8166067a25dc0b901620562228c50908a2167c17485c68973144479944b7a14e0d42250c4e10a5614a40368026892b3d3407c448b895e283a003c00720dd122600389f0890f001c4b74009800e0022242c0070c91011600380448907001c29d4481800e48ea0d5c007035511fe003904c825b001c096412f800e04ba0a8c00702a111ae00385ca8843001c4564407800e40ea201c00713150fee00387d487d7001c81743d9800e1c9a1e2c0071dc90e360038f5a8713001c30f414f800e053a0acc00702b1009e0038026870b001c277437d800e44dc7ac4081800e)) (q (ReplayFast.packedGroup 6 0x163601e858c8ef7123c22484d30732008426a84288d3b0ce434e418f831e0c6a0a8c1db02a1111622290608ef33cf48c747779a92351c1d18b9e8eeb066c29547739aaa084c7554707853624da310c7070c4237441d48bba8e2b005479b46e3998e371c1338bb48d5b00fc8558084800f153c35680068d831c5436086e28ee336447638e871c42323c764843f09dd1dbe1de8ddc8ed337745aa82171a09101e0ec8407033d1cf61d28e888e671ae47548bf707523a1a35cc73d0d711cc685885648abf0b8487d84d503e110c6218855f1d291cbe39787690e660844398472f969a3d1c108872e8ed71dac5e1900d17751dae3b58dbf0edb0f046f0476b87760ed46e3476993d60e8410b820b15d11d9e0ec8420825b04b48f24765821a09e23b1d07b13960e744ea446588ca0bb23afc75f154e0e9c558475f87820ea45a8409d813a08fa36fc6df162a34b41068cd0892b3b4c24a8fd50bd51d6610b8d0e8e8b232c26046b98e8a3e5c35c4341823e0d02308c3150c211c9e69f8ce5041a2cca1cac2030e4e080204fc09f07291d5e77382048eab02b405980268ea70e8459e46df8dbe2bbc1058ad88ea317941068f0e8e9f12bc457474d826204ec0134749887e10dc71e4747a36a463c83447459d0e3e5c5f24743965e085469e473b831a41f2334c95312aa19a44a846ad808a1ab2372c6e50e762e3a3a0c2ed1fce0b0a39ec3b9073e0ec45ef449d893612742208fac8e771b945c84739a48e2e2a2cdc7231615093e1278267175907b60f681eb09a2166a2e0c4d109ba170239acd5f0e6735646a7473186462d1a308c6111fed1cbe6a483a71aa91cb66668daf04ca3782395c25317551ca63948bd284ab2e5412a8cbc8e530ebc777472789a2427a392cdb51612085469147178e4a020490c8f9e8e2b33146da821b16110a660408bc104d237ca131cc4305b236e2128c0810e2a0a64131825119710a6604082988e2b020482a470b81021c2c6628bb304ce36da383c621076a0e745dc46fd89ee13cc6e346f99762233c6d446f583863c2414a46e1813a08f236fc217042232c236bc07b20551b1e1088c228d7b14347b045058a02141490b8d168d730e745f746a7815a06aa232d05b08c91a960ac81c48d0b3b9c100467d88863ee2304c0f3038917ee26d8fb083c7006c0f1456b8166090a12dc1eb03da004c12d455f887617aa24ac5eb087e3b4a0f1c01303c5121e1478380880701248ab43cd888a444a1bec435087e2ffa1bbc1151f590a865ba8b8508662df2137d1e9191509865ba8b83074e2de212fc3f307ea06f212ec4d32245095e21f843d1d3109261f98874848f47d44d842459366134c7b042398132037a0bbcfdf02550206040824102ee3e240f68f231e16144c130417781020904124825f04723dac00a81771dea19c411d41778102097c11c82411ed600548a2824902ee41441228257042209ba122c24504ba2e641088a9a8473097c12480810482091c77a8261008607bc2698239047602748a6424784be09240408241248a3bec00a824684bf09240bb808104820a8412f8ef51ed6005416d8671052a08f40e0831a8543090404081770492268c12f826100860a540e083050fa5097e16d82950522070418d89a8849302041208fbd00923dac7b084d302ee0ddc4d9840304be0a8404082130c1209246be425f848a097c68f82131b310dde26981d922de121c148823d056e3baa123d051048d0dae75e819e848f0ddc12b837d048e08746be426186d60f341be8261043a39aa201c495080608746be82491cd51256122825f1b32087458144039672092457c43cd96720984550439b821a2fca1bec21d17ad0dde122825d175a087454d436b84be0974558821d18090a8668d82491a8508de04a831b046d09be68d82471739095e57c82471541082619b83391c8d05de040824102ee3f5c17f8f0a82ef05dc8c58257010209041048ef504de07ac0f68015009a134c7f3823c84df095c1048ef5051a02041208f8302ee3c1c1378fe705fe3e9c189875d070109be7dd83011fb1082604082410411096e26882068413144c92281ed00260bfc104425782ee02041208f611f12134426982db10960bfc7758207224623d20bbc08104820a84137824104ae096c0bb80f70ada033406790d11de90d0e90787071c7505de04082411fb20bbc79182c5008649147c185fb1e0e0b6c0bb826117ae2f6c5e88b73178e10fc1a1426f8102090413782a18a1a0de48ec426f84ba097c12280810482095c12d867d175e09bc03d8ebd1dcd09be10290d10402134400a82ff1df9096e12b808104823d847c484d105fe080a12bc25706f609040408f2d03b201240688f6109a2134c89b9015047a090c033905884b3115423d42578102090412b825924a60bfc7ec4259810209047c18257231e0e0212bc0d101f6034404081d9048201247a88fd923b2134c89b8481202a0e2482591228487081c23f81f9871207120f1c01d090106c60cd81c48103078c04081b103f22b441088ca883f3078c33e80810362097c56e82111969078e04081b1048619f404081b104be2b740f1837904be1bd20f1c08103c63d440fc83790cfa02040d886fd0dc507e60fc81e30482095c02589c684af09040fc867d010206c412b824504be342465f8cf722ae004c37c839d1a06) (ReplayFast.packedGroup 6 0xfb41fc888887470fa44cf432d87e60fa44ad420f96e60e8c63441ab940e0cb2057c3bf17d902160df819e80f73cf46a5405d8a964492003c37f000d00fe04081aa803f0b4c85d400988763342003c37500120c1c02e8007007e007c03d80f1015e076410783ea803f002402e8007007e02140ec871507121e1c00f4343913a27441f789ae83c7310c6dc82d11b35077e6d782d31999016e3e48c0c803f016c01f905922fe120416084e309aa08fc809801e8357077c14e878880bb0764003849501e201ec07a803f09110026004800700ba03c403d81d902161d52004c00700ba02dc004406180763fb2004c061000e017407a800906d203c403d806f00f2076417f81471302078c8ec898905b617ac2698f4d010202b40d5834311f608d42c490388bd702048bd88aa8b1302042c3838d87ce242a1a1c7350426328434d8e330bee3b720f1d0dd13aa0ecc4ec4061800e017407a800906d23ef42b6827500f2425417f878f0ec50026003805d016e017400380f500f615b400491d909a6187c2c48f4c8013076400380f1007e00240108117071a284412c82ec8013076400380f50012187a02ec0070bd60dec34c80070e2a1e1c01f808500be016c356808100ba01841628775038a18740f183e10bf60d0c3b187a30ee626247de82db04e218ac3b882130e791ab601f87b28d330dec003803f010a016c02e80610eea071430e816c8bd700fc0cb87d28b1f310c6d68db90bee366a24ac6ad000d10c6085814084df12542f5843d08610986130826f075e0f0463b44e7a282138c469427d988e1f2c6e7420f87123d5a08bc11702260712003c37b000d03ee07d8bb509ce370a07dc0fb077a0efc5e140fb9bde0f045df40c98f6e0322003c375041e001c07d827d0b1e3df43cb84db09a64084809867121b9163e13e80fb06d2163c00387150d32402c3cc90570ce20e5a34cc3690e2a163c00386990086404c04284d300b60f841cb469981f609f410786b304321a623ccc28110951a666778699172509f62c7854b0f7e0dfc07d800721ca083c2c7827d0fa2437213ec3690e2a415c86940fb8ed61e6407d80cd0f3a09f23ccc76b041e0dfc1b4800721ca163c2a58715072e415c3e8907a83df460c0f787988b130da403c427da1a6163a107c37506fe09f43ce837f04fa0da482b820f109616241408043010a016c1f0473987ea26ea2c4c00706fe09f41b49057041e43943e887c6841f0dfc13e836920ae001c3b590e50fa2083a13ec58f000e09f47be80fb019a271486984db09a61dac81090130f8909f62c7810d000e1c541cb90d309a61dac35990130102162413e89ee841f1ce41da820e8f3b034c07d478ba242123c7904425891e109201bc79d007600dc5b7458f86ea001c3c5837f0f9a163c1ba8bf30ec63df43e8c9f720411f3e4f391ee8dcb21cc4b2458f86ea001c3c5858f06ea0dfc3e686e504321c1a3decbe1075a39ea2c7c375000e163c3c5d0e517e5163e1ba8787000e1ae42c787cd0f7a0dfc3e68007060e3e1c3c547bd86823cf43de47cd86ea18823e5c2d919911f2616b8cd68f7b464c92882488e0f3a243838eaa8f3f25cc1f3895c8f1727f437282f713d9120e6df8ccd1bc61784625426384c633121a0c34105360a9c494434190ee0a744304069868201a21cdc4830f160e6c5e1478b87760e845dc4483977637441d78de087370e8c6eb400786ea001a0f7d183226210ec76c40d5a0ae0e6a003c7bd01aa075402184830f1601ec0a381ef04fe001c1bd8bf283df010c0f784d306f61e5e4ff80fa8f170b6c02183690e2a1e1c7dd87b3010a09fc02d86550eba2fca32ac9e30f51120e06a82e500861ef432a807b0905195677d879706f6010c0428fbb0a260dfc7d586550bf61ddc3b982131d121c1e1d48bf88bf71e7c38381bc81ab1ef417f837f06f61e2c1408bf30f92212c3dd89e30bf603523c5c37b06fe1ef417f878b0f93051c3e4478b86f60dfc3de836905fe1c543c590d320ae1f264c087c793aa27241da907a8f170bfc3de837b06fe1e2c4c087628f171ef41bd837f0f163f243b1478b85fe15b481e82790a9a1e1c3c585671f320bb23e2c9d913aa0f044e447bd8f7a0dec3b586210f87144c7d547c189e2433a3dec37b0ed618842a587bf0ed618842a582ff0e2a0e5c3dd856d0f7a42a416e8fe68f6f1edc8208bc28f7f271407d47bd84f2188408680a1219e1eec27890a88f6f0e9c3db47bb941a415a3bbc77717420ea46aa47b986f61daa3dbc3af17691ed643c8fa713591e6e01e879a8f67120442547b1a1061ebe82b810c8f5b10ac7dc47ab831602723d4d0cf09e2420a3d3c53912211e966dc8c43087e36b22e5c4dd0b951e5e02182730f2d083e1078dc48f471e8c14e82a710e11e8e44e829b12911e863d0829d054e21ba3d0c9470536226a3cfc29d054e21941f6886a8f3b2ed40198c448f3700dc5c547999d3e10f474b47979f763fc23c9cdbf1b42378c2fb8c4a841f34941078cc68f2346d423d478f80be26040688f008f1726242b691ef0a9a09e21e8c4e307a11e1e00b8fb2851f463c296828e8f0b314466982cd1b4d13be16584ee835b10d40d6448383b2120a3c1c56122e11ae61f286b8826b10fc09a477f81023b7a2afc04d0abd100e1388402848b09c412245a18b424472275c2df09d5))))) (q (q (q (ReplayFast.packedGroup 6 0x214c42c83f1121113c623f81a2894f04f4099802687bf201427887b4844f089c2b643d1894e1f344b1434d869a0fcc1fa885a869b21641fb891a82a743ec8b5815320b109d61658cc2844f089c04c880f05fe0d347de82750fae0bb41e890490586114c508434d901e02640d285ad101e089c17f83d1055d089e04c880f044e09dc149cfb908a60692113c0990a22159c2a69049101e0d3413c87d7104a06ac1248453034240643ae81c107be19a411382930681089e1138dae904b026428885670a9a09e43eb9049101e0f4431881c108a60682103cee7040d208e470868090433f2c148417982f2001a3e8c7d116b9207e08b82ba8a07140c6ed429383060a4a3aec1830eb9207610a8c1e9037008408e841d07310f8e18989ad07c520666f185f11bb9205e16e87f6902b0a34100475d86be1d72408c13307891fb66d58deb1aee1fb46ec480fa4b20262406c0170ffb42f426e90be857f0afc0d544c989920fcc1fa889c8ff3035c1f047e5886a333a3e7c4351b7d026604c877782fa001a3b2c083000d1cee5b082111ac91c1e22590608d8f2d241678b1e8c43335c699820d163517fe3de91b4857b2d6c1088d6081f303e415e45df8422082c56b40998d220262287c61d034111ae6d78de305aa3332232c9df21050c6656582f70631101e2ef8d15219a2b7a18ccacf00d10a3e2ff921084e73c843638ac084bf0874651422f9a52377c10a8b1082db097c6358e5d05a237f20aac213043a2bd208dc21d04322b6204cc11b13ee0264181815504ee09d480a881282ab046c04c815181ee3af406780cd080d026608d83d113ee05b404c82770a2609cc79680f722d23af4067831d060e07c4102801723c102660b6822f060e046c05b827900a63cb407b81550a9a02640678151047d08be08d80b7023605542bd8aca82ab3cb40aa416d823605b413b87e506d505b617f811b13ee051c409415584f203dc75e854d0132478a08dc11b060611e40bd816d07020c4c0aa416d88f227dc1ff8365102e055640685fa8237046c28791ef0f9e3eac2a682e705fe05541ff887907c62b2a08dc16d04ee1f9408d84750bf5046e0b687e50a26046c7d5827304ee0e0414787eb07be06f43bb862104261c1a0b6c11b070208bc23a835508de06f40b690950ec905b686384b516ae05b2117c11b070227dc0ec847b1596463c147806b1ed211ac13a822f00a6090a0aac38106262b2a08dc11b05fe055428982730fca3eac18c87f906390c664fb83ff04e621e428981f10026081400b827707a20b0404282fc82ab046c1ff83d113ee055481e831906aa11d48348acb05ee0814278921e8633055408d83ff03b23bac0c582f90572071482480d704ea11ec09e805282ab046c17f83ff13ee0c640af835520d23c6417e8155040a20643fe880f1dcd055606e815510090c6618c8aca86b70c848e9431987fe27dc23d831904ea21e410287fd0e763b9a18cc36507fe206423291f2823727dc18c811b04ee144c3f2881082370c1c40a836507fe076440b895f06b6206405880b90976009c239811b13c9206613c90a9210602643fa48178406081c7738465831a201218cc30708ca205c13982db0631205e4fb8465102b40f4409c2031595119623d83ff07a227dc09f846504ee144c408c7eb1f561fd2232c13f055e119413a819b10f2493456547598eb22d82407c49320f9203613b8aca90170a9c14d89449013087410c8ad2885f37046e4842f1b8501ee03d8380900b21e486789ac900700c401d8ab490031efc26347ff998e371410d8b0a8ffb27dc1ff87f501b60812235c13d08d51fee05880b9004d1fe60e087f48fef05ec547425f84be317416b8e2684bf0b241658c92837b097c0de47f5a0520ffa3f9c7f3201e37723f9d243176a0ec45dd47ef95722c2c58385f716351fae0e0819e8fd32d5c3b947e799a237b410d8b148fcb144c7bb44958bea05041c4810f05f90f8e8c7820100c60f8a0dec49511060fa40de4741868616c444344c991320fdc4e842af855e1d0206bc0d709911f8e7f087df82f6067a3eece1d07522f3a0ccc199038917d600a85f48fb73a2476084331d991f661c482fc8fab007485f47d1a4662d042178b488f9b128c4b047cba1c647e418c46c58d8a31b23e4c5390b251f1e75f8ec908663a1a3e2c4e912ed1efe29c86f6894f12ac253896a8f7b47e48718f188f6f2b7c68a8215196d1ece8fc91391e311e765b983a918d116261808006891316242444249849227822c4c5891a160b5c60a479987520f0475c47979f022d1c1e18aa286fb48947e98c97086631fa150c2a106fa2f8c5f5478f8ac616f22f1c0990bc51e261bc876a8f0f232c80147799b7236dc2f68db286b705741ad477587822d0a3b9cb11199a086c6ef435b81b60d6a3b8c09b07311d8e2598f3a8e7b04c41e2473580923dba235c13308d51cce2858fbe8e3b0e946eb4719822e0afa1acc35900d91c560408dc71b5a09a45da426796322b341338a9c8d73145c7b046b3822e0b0a356c7791a951a6e773901c8d3303448df4631822e0b02315c8c51e5e13c2124c3f7049117ee7f181a48b130b5490044898c623392199c71d0666122224ac3f72409122638c8e9907762f92240cc1719e102be35c8733015e1ef21f5c3e907ee22021a1c34307d622641f889aa87d7) (q (ReplayFast.packedGroup 6 0x2dc4d1853b0d220ae41c6427383b606f45658671056e0f6c3b18272856f0d9c5654273959619c41ed90770b5105860ab81c101b6068456585cb1ffe19c40b1808306060de41b9836703b6166c4168505037a0f6c0b0824902020afa0b0d07720860924139812709920ecc8d540db82ae0764023804101b605ec24a830681b702440ec84a701b60ffc15b41579596172c7ff81d9052a05840df815702e6011c020819d060e089c27583890dbe0be421580970162025424d884b0efe12a44418077107113ae918830682af058456585cb1ffe07640ba830705f2055c0ad81ab0eaa09241abc37903b5058656585cb1ffe071482c81b1031a065c31886df0356128a089cacb06f2044c0b080dd01a20ade0de81db8bbe3d3a0b0c113159619c40b082a3221a1dfc0ed853b138a0e347a783730e5d0586565867103b202dc27480b904f6422c77584eb056e035c3934113860a2b2c33881d9052a235c07e87470d4a358c27480b904f6422c82c8eeb02b213ac089816106ae1c9e0de87271e9e3d1c3d185ef05791a9607e8295159619c4151910d0d491d1e565867105d20b741138eeb211609ec352c77f03b7212c1a68f4e80f711d403d4177836a40d2099c599020a05da020c1d90082020c00381330d4a033406780d10842076c09881110e8d1a9607b80ad032e1a92099c13311b11d1e3a3830691b7020c00380fc91b3020c23d48d58106001c07f45ff888e265a099c13f03b2020c0038133060d07e683484750bfd0106023804d009e07e42b6804d008e013c02080ff11aa235e1bc8aca91ab3af407b8f2d0eae136c4e2875f0192085c50541f981320a02099c133027a108407b8197015a07e2115c5470455234e7458e7b07563a1a465c3bd142922e629885b8912f1d948124713851a1c4a417c2d122a1208e7d191a29027369c583821b19851fbe6068c5104362ae22f5cb8b153a086c5e0439586d60bfc0a3839503161a148a68aca872b051c079889707ca274c40982db1f060e542f587ef1122163c45c882304a6085468c4823846a20bc34645eb810602042f58805106208d4346882f1045204e176811705861374409482f810614e447f88ab105e23aa411c8231ad21a342f7816f120523269118dc690633e4c4114805900a08741098ae4836f2f141e08dc88347068c098813b036d120e1c684828a23144404c47678c620bf21bbc47106ed1b5e04c856c8c9317c43248df68d5737bc2f78df087a308546a742bb953e233c59541518872323a041c1510ce20aec05b82a30d7a05ec23c8f9b06f2020c07e8f510dae46744e291bf203a1dfc1c68305067a1cbc24142bb857647121aec9650aba259a19ec5cb1e610aee1bc8151810605420dbc767033105460db815101fa02cc23b847905760d747df84d1067a2b2a1aec0d310610aee06980cf016e11e47dc835d23b106de0bd836d06d603cc05b80b308ee11e40ba90cb20b206c40c3818d242a0c140f58303057606dc1e880810d551ca60bf872905ae098244bc0b706d5177e2ef8aea87cf26841f389ba90a70704927475f8ebe214a3ffc8090ffd17362e688969187433c1f1481d98a2207455c48b99ae637d46d38dc51be6314421f84ee915b310c6d884351b591f963f28cc6857307643bf8421046e0ae44e948338b6a455447b46ab84de20ca282c5051ee101ae0eb806b004d0d76268835c89e71aac27984fb1d3d22961688e6c91372d9c1098af29107220c58c48998d56226474f84fb1d39226627984f51d41224e5b582d7158d1e7e3cf8c80904737cc5b382111acd1e7e16b8ea089233b346c98ecb1c4613bc72c409f8922027a3ccc799075e3a023acc8230e211ca639491588c2b140430a441988322f9c60283bd1801106620c8e9d077e3b5a20cc3c307823a5a180d0590342061c31883010585046e08d8758859f2cac56e82cf16d50cb6196879e83f7151c0fd425595b62da2127d0f904aa093c87c438d88320e3448d48919b8e37dc6d485f718a504760e1811d01ad223e7228df905a2319a444c04903e1221e10a8df4910b0ec46e3472b8e562fa23a9c753168d166e2cd872315a6082c573488395ee2c2458d84ef160d22066c7808917d121ce72b8ec91d8e38842778d90901320248d2473b8e7608741098aee90df087474f486596560ef45934861877a0e9c6434853968e2cf41d78aa290731d3c4544837808e19fa2d6c0f9096910b621c842d1bd50f460d583d10b5920c64188380906723e4488891311e206e448248319a962b2a2d6c5ad1be120be0fb89b0905b13a42b6482b842a34aa414ca9d042a2e6a3e2c013003a0d5a1f5c3430b5e0faa251c4a30f89209e22c8fb8904b11e42e248159b5a310c21d8db2901f071c07440af9f5602ba274c2270132116484d44a389d2128c4b84805966e08446a044a9900a22442548898900b12bc25188928f9b37942198df08f6b086410e8ab48f3b1e744b184b112ed1e7625584af12cd08e614682388ebb1e7463346e3894612bc4dc466581021b8a125d1330a9107ee12581fa8c23043482444ef84a613ba25bc0631029076e0ed86648487075c121449d866e12da19ec9950c210b1e168833c83f70b1c0fd4023866e008a0ddc081037506560ca849c8cd315cc2ba863e87d70fac88a45ad9b86313c2fb8da486af0d5c3fc43f193de) (ReplayFast.packedGroup 6 0xd26229834888930874621424585ca020462182411f060b94134844901022dbc62282450d7a3d8462884d108c21ddc55c4461810208541de8c1f189e0a348bb81b0889302041728c4304a630ba208cb2f04a62bea200cac716562dac2fb8b4684b30bec342424f926207ee8be86cf0e1226c42e9884120c5059611190e2828313bc617413785ee1682007c00f172a3ee42298c01076e0db45fc400f803e0db45fc83b71802003c5fe80f58ef611247df8015002e139a007c0f517020db45fc83b71802007c0a08c070a2a117c200803909fe07741b08bd7224e2f2c007813706121ec45d6414181ea2e0401c81dd003e154416c841108fa433c12786d52182191207ac36d17f20edc600801f009e1184802877b17fa03d45e58bd7026e2eb43d4810d06c2415a09bc4ff03f503d626c84d5003e0b7407a409b8136035c1cb40f5821e050487d861101ae04da00fc01f074e03d405e83a102ca07743ff416586f63a2207ac0bd03ba007c1d0836d06ea1fa205ec01f07420e9c1d580bd1d8a0db474b40bd803e0ebc1d380bd19ea2f9c056819d18fd02b600f83a7075e2f9c056804901ea2d140cd817d0fa503d60249117005a39042018d8d04a63a7c27985ef01ea383416d8e411d3e0b5c20190f51d2211043de40f585ae04142cc873e815b0e9c1d78be707423a2405b80f5168a00b40418e41009207540cd8609015a056435c8e9f09e617bc16b90f51d2204a6220847a817b007c1d0836d22c2341a059c2c51f15007e00f8bf10aa2157c3cc401f8166058c2af8e81077a3acc0ce8c89007639440b28d0104ca007c16986450c5a2a4409481251d7610ac21a8101017905960b18e81033a322427e81651d76115428b81ad20c23aba0b2ce51033a322427e843f05ae15e205eceaf0b3e4292059c55f1d020ef47598e51016615340ce8c8909fa02f475d845504b210d4757856b1a02099400f86410c1611ec755837b169e119c2378ea300b205922b5c4550acf167c88942599d563acc1bd8b4f08aa11ec759803b04b21154864425988ce3aac2378ea300b20d1c340860b02cb0d3c081c3cb07fd02f62af8e81077a3acc2a68e5101660674644803b09fa028c53c8a7b087e0b5c2f790f5026a3abc70d84410b460ddc05e888d11a226fc0e384c10e061b2c0b280610206186a059c55f1d02153475583bd1d660674644803b09fa03cc05680b303620764728815904b23aec16b85ef21ea04d47578e1b0882168c1bb455f8a9a0db4755437786ee06c22a6c9d7076e3acc22983751f722d3c68082171ba9104616c84fb0b2e10dc20886b50d5e191c37d878f0da914b62c48ff682a70ecc4654137826e054a217c05f085d13ce2a884f28473018c11c4511868a187a0ebc1d70ad513c60ec84f084f30a04288827887cf11e447843a387ce0fcc1d1452b87660ec41ce8eb48a2315b42a685110acd12c626e84d10b8d097e4af852d20ad045683b848f09c6245408a84288387070c64984b1194a097c1d98c8283870dec5648379038512c636b825f86e6070c1ba8ac88387097c62a413980b218344e7406780c6019c0d8409d827211d42a48197106e070c358816105f614ac04e44998ef219243554491877a1c720b0c2e51f120b940a1c17b060e07640a18271008e02c41c482fd2092157a0a1c27102f622242688f8b1f1e3dd413b81d9008e15ec0ce8197016220447738757132e126443c891f037a0584248814282c30ffc003816110e61b8c4df416182c21f4410e87da89230ffc0038819092212c43e3449187fe124410e8b4c8b53369c6f98d7309de37d205ac7d905fa02d48b441a386d63af48b481a2801f2e545e58bd7001e2ff22c4c0d111b513ae89186e1033d12f60259190829f07647f38d630172053a254ce931d4210dc64044a78bde10b2250c43f0c01120e1b688d480bb017466f8dab0906086471a44839b560dfc596805d042e337a131c08309d1017625082e509063ef413181a51c22067c02e87dc84c7120c7de82631f063fec27444a19f16120c24dc0992035125624790ce8907120c71a849506f2389a24ace370766384424183731c69120e6d58777043a2cb2217c2010b12494a131c765105905560aa8d6880b7098c313805a885b3dec18586510cee0ca215fcdf316321d646e642b983b212ec042412d83b204b215bd1d522f90abe5a382111a9d0a8e5608481041a308a139c86118fa0eac63b425198b60e9c62c418986ee07120b0c42f085a1f320abcb2b163a17bc596413b8276014a089c4d509a21f5485e40db8676170a04ecacb0b9619c406d8157013a070c3f5804102c20a8c3858189060e0bf487d9049237e0374089418983821f7a0b0c4e90501027656585cb02ae3ffc06d8671052a03dc0b083070e323bac13981c503120274854825110960de41b9836702f60f84241427382e602120b0c16102ae2b2c2e5830309d609ca0b0c0db1596172c0ab816102720c1c13981bf23e509ce82c876682c302147f384790c6246220abc0db1596172c17f815701ee058409f88c72416021482f82af03123d1422f80530941058656585cb0826089c140870b06f20d9c0ed83e107e1055e06d8acb03b21fac09d813105d2010406b822705021c2c089c3f106ad036e06d82ff0225036e0b08acb02ae235c0ed81c101b606841838273097a))) (q (ReplayFast.packedGroup 6 0x19f41de8e0c86fb0b9c16d80190eee0df408e805d07420ec46fe83b71bfd0ec617382db00321ddc1be811d00ba0e841d8841b0cfa13ec2418e2f16521b74714448385ce0b6c00c877706fa047402e83a10762106c33e8483164e121610e8da489070b6c173805d003204743bb837d074213ec1db8b230dba387a20dce0b076e38221d8c3bd076638821d0ce331c062cac7128e3109ea00b48878e2b0cfa0ec4707437d87420b6c3bb916106fa38321d0c2db05ce017400c811d00760d143bb82c507021284344862f1e360e8423780e5083638cc595841d843a36a220dc345015a106c1d98b2288370d1410e861e874338a46d1821d164903962208425004203921c2c46708de273c70c437d963e0dc610e8d9c869342bc417431784823e0a158c21d1b6509ce59a8b1d161217b42cc80810abd09be10e8dac84c308746dc425f9cca3b642f78ed684bb16647fc42518e923f12127c24f04a20a74435816f10c5094643e816f1129093e405829b054e093a122ce791b06129c5ee420f830e124c2468ef2835f00cc082859906163de40954151820a00cc7bd86530255015659d8b2f0bee2c72012c61500490066172801900aa04746508777158e08746294141841e31aa08ec82d0dae3ef4241406b84e2097202ac01905ca0b6c0ea836700aa01ac1bc8c91073a0ed41d88c8b1706327402486711e9a449483b811d07c101ae1b9850d0a7a0264850405586f20dcc640882d0a1a02648ec40518422314a00cc01907820b9416d805516e20b9c0e184e70bde0914162805116da151c18582b080a30b9416d805516e200641a28141035e0b9c0e184e70bde433c02882a10872123c5bf405188fa070c27d82c50b7a1bec35790b316fa123c1de8b7e803305040d7805505ce0b940e184e70bde0b6c162805116ea2dc40a88b6d00d60d7c1b8810d1f722ddc54a83cb06de10ac02c8019170101ae02882e500aa2dd417381c309ce0b6c5b8815100d62db2050c5ef065501460d780a100a214641a4805505ca0692050c2e5014231fc3bb8abf043a3112050c2e507760de463c406b835e01162a78fb900a20b6c17281d50142043486787a90caa097c3e29057008a01ac8bb881a8283015417382e503860b6c2cc8140835f0154172855104c2015417281af07420ebc1b68b7a835f0b9402a8b7907863ee42298c8682a31eb42774141919e2dc202ac2e705ca070c27385ef048a0b6c1628055035e094428c923f1dc63d8c215814102a2316c62f85450b2e157a128c05505ce0b940e184e7048a0b6c162826f1eca09441398547061617bc158c00b0ce60c9a139cc37074e30ca137c05505ce0b940e184e70bde091427d82db058a007c12881d30b3209bc1388f6309a6448c18483290f2a248c3398555220109be2cc85ef09f60b141378c7718663c0c185800b062e1b9c37d88b924a909be16283a7186e151c00586e718924952005c64d0cba166400541af85ce015417281c309ce091416d82c504e614647dc842b1ec605040a88c5b075631820a8c5ef0b3213bc2af8545186d05060a085850b0e05442778c5d06de318a0a8cc3906de30fa02ac2e705ca070c27385ef05b601547dc854d070a0ac40d7841d04de1f2c89081510b0e0df20a8c15118f10df64ce830b083506be02a81af091e12d20d7c2db0a9a0ac41c280551f720b9c17281c309ce17bc12282c506fa151c277830b1e4206bc64683b318f506be0e184fb035e440c2c3871b0cbd0df67dc8c33076630e2158c2e705ca070c1c2859903a60b6c2a680551f720e0c27385ef09f60b14242849f06fa13bc2de8c330df60cd432e86af022a30ec88182b12166266423e904f1ebe3cec36183d50a7e19ac61a863f0a4e13b21bec2e505ce139c02a82db0a9a0e1424281c309e610cc1be811518750df617382e5038613cc2198335012e139c02a82db0a9a0e14242859903a63ee402481d50a8e0df483b848f09c62454849842902b204640e2437d85ce0b940e184e70bde091427d8c4d06ca32141bc837d0a3e161479244f385ca0b9c273805505b615341c284851f72070c27d82c51866151c1858365022a31d463d91090a3e0de41be44859f72070c2f7841d04de44843e5848518fa30cc18584ab1335121621c837906f6326c10e8ac2883b13bc20dcc3d077a30ca1c2c0551f720b9416d8c59070a0ef4630438585ca0b9c16d80551f72316420d841d18821534618854703a20cd41c2811518bd0e1616d82e505ce070c27385ef048a13ec16281d50b2e33e42af86fb0b0a18fc631851b0a1a19c42e58384883b070c1c98439022a318220dcfb918b20ecc62e40558856139c12282e705ca070c16d82c50a9a106c0a0841d09de015461f858706f230e220ec2e505b6106c631837918ba0dcc20e441b85b6153421584e705ce0b940e1841b02830504620441d8766316220dc2db0a9a10ac17382e50386139c2f78245058a161402a8c310a8e49542af86ed0b2e1a1c62f877708862aec3888c5880ab10ac04b80490bde13ec0ea859909de16f42af86fb0a7e182c3578f3b1e9a11f48598c3b091e124c20d841d187a009c1de83b700aa30cc61c851906be12148438c3489cf0b943bb84e709e631ba2afc4fb0e6216f22a6c2710a9e1f0489144f388922af2273c2e506e6319c26cc3b306f231aa230c21d18dd) (q (ReplayFast.packedGroup 6 0xc000877705ce0b94022916106da054418a81a082a3087476c8ecd0be61322022c045003200040568105023a0b9c17282c51132087474f801f077a0ecc76c8ecd06e23434030404580020b9c1728293008a0f044374045843a301a001c00305ce011473682610001011608e82e7000639bc0228e4507660de472e404580020b9c001837304c239b2001c001000601140ab83c1047605420abc045015a047412f404580060474022916106da399c1dc8e5a808b0db48b0800300020f0c1b982b102ad000e000811d000601146db821d06e639aa12fc6130031011608e8003008a390a104c8791e99055e72c83b71cc905461378e40800708ec0ab80030a8e011427d80ad0b320064000802d020a074c3bb811d05ce0b14104825f21ea04cc215843d1f7239040a88e3e84bf0b141738019023a1ddc0568001005a000c2a381570476082402284fb0b3204140e985ed06c2390471f825f086e054671e846f01ca38e435681511a79097e00c8001005a02b43bb82c51ff20bbc1898742841313ec2cc810503a60e047dc9161085604cc09585ed04be18a410490751c9508ee1b9823a84130cdc19d82091c9603d4724423b8a1a01140008dad04223f2c69e415786f20db40228e4104de00020a8c339011e22f202ac3d51e99011605680338bee0062001c0ad003217dc27d8019000200b40568105058a000c099812b0bda18a432e882f061200cc022806b22c22f52022d1611af500ce5e8806b1af1000e00c82e705ca10ac21e84371f721b145e88d791c7a3d8c201827109a6135434c8376800304743bb800105b60b9c172840122c204743bb800116720b9c5b580ad00320b6c17282c516c610f42f884010a32000c7b18ab1020613d41dc8b6706de2d62001c11d0eee2ce41738b6b015a00641628b0306160c5c1a44001815a1ddc00c82db05ce0b140008b3b0b3213ec0018fb9085600cc59a85ed0e421bec32e882f061201140358af91612151c13985870b0a2ccc1b78b36808b040c5504033a2c2000e17387770002006416d8054800302b43bb811d00320b1401980030b3213ec2f78025008a00045518269020610b421e8afb168612543af40018bde13ec2cc8fb9247e10ac27785bd020604cc37d8a9b155a00041db83ab0c162aa4553836f06be043455790851549009601d843f0049011600185ef015a1ddc00c82c50bee01140948afb08220516185834882533d8c13880950806134c0a3823a808b19f401940038066006405681050eee0b9c162804502ae04a428c8fb9247e3d8c2158b1b16ca2c1404085f3065219cc33c864d0c5a08ac001812a82532d2427e8105058a0184215843b16ca0ecc1d38b5b022a2d4a022cab3008a48fc1e08b48808b2acc1e18b648067006405681050eee0b6c17382e5058a0514094804516be09b4559803302a204ac58286290d5e42cc1e0847d1692433c8b08b53075a2d92136c77705ce006405682db058a055c1368b051ec6153428c8b53074e2d22136c1050566198c31682530a8e196c0954157815a1ddc1738309061601ac582404585ca0b9c3bb8129015a006416284fb0bde040c022412988563ee456040458bde13ec173877705b605140568019058a13bc2de86fb0dfe19743578687105e1284184812915462aac54d916106da42cc022896882531ddc0358afb22c20db457f83b715f9040e019813280d701ac7b140ad8eee047400c82db05ce0b1405681030252055c1b9805d163e00ec21f82bb004a05141d3841b06562c82094c0ad06e604a416d8d9d02520b6c056850d04223f2c69b412980320b6c173805d020602b4162812904da0d9c51f8a41087e00b427d83470d02182c2978dfb00b20d3c4e6857d099a14942dd85e7004909b600c82db05ce017421f802d020613ec1a386810d5e04a4302860b015a0b142f78025099a09b44e68e1507822f241d383bd1c26385c195c67120ed09b61b380ac825300640168103015a14bc16d82e700ba0b1409482db020602b41d983791bf904a627d843f0af20d1c344862f1e3617bc2df85d104da1adc85a4103815a14bc16d82e700ba1ddc08e8019058a380c5958a47149200b41b983671c1e3864280843f068e0164340860b06560d4c233810300922f3409483bf1c610cae21f84cd0a4a148c2dd80250bd242da081c11d05b60b1400c82e700ba02b47018777165600b41b98e0f1ed609040818e31025310fc0168501068e1a243178f1b0af238ac0b18128820710fc28083470d1219ec2f8832a815b0b6c1738777023a006416283a1015a38cc59591611c1e017427a843f0e221a04344862f020638ac3058441070a11ec0b18578820700b478d40ad8742458416d82e707620e841be877700320b140818b291c1a00b405683c1179502b602e85ef09f602b41b890f51c51040e16d82e707620e841be8777023a0064162810305762c7c01d805d0bde13ec1d38b2106e243d4592437188820452081c2db06e2040c1be8777023a0b9c172839482070b6c173805d09f608741be82db05ce017400c843f005a0d1c340860b06ca367c08190c487630b6c3bb8e01163a08746cd43a186fa0b6c08e83a11c0637fc1b683bd1bf10e861be82db003204743bb82e700ba0e841b683b10837219458f43b1883a0db424283bd06e10e867178e33165213ec016910f1c52) (ReplayFast.packedGroup 6 0x35c1ee40259786038c6f0402180860a5a00cc0b70285003622a91268017000439a851d034a003400580011f16390c39a8be920162d1c00c8f0b04823dbc01480130a3a3a843cf8dc701c208446a7924121b60bbc70785f904ba198c2548623011602aa005c0012016002c58c87350032147459c802116d6224c21f802506d61fac14a8340804b00640008f6f0052004c805924121b60bbc12e8b2a8043000439a800b20162ac42e28455077e2d8a005c0010e6a3dbc009801700421ff401283b500660844005403386f2357a012cba504222f0a010c02100021cd47c58379067a115419940218a1a3f2c00087351e1600647c5851d04fe2244010865502fd00862fb82111a75006628e850d00323f2c61540198002402c28e8051158d00360008fe880170de46f0400581c2039c5fd40038a1a3f2a000c06b023a00cc00080210a1a1ddc6e38fcb055d000605680450b32000c00c82c50bde01ac01280ad0006006402280050df61974417830d0bf20cbc37f862d0c160b14010850d00160034000802d020a074c02b836706f214f47e5851b010e040c5f08d531ce635241d7812506a20cdc1788167018e1aa2081c58701cb0eec5da40879eca361c2c38d6e80af001437d82c5003202b4001804500421434005800d000213ec01681330b32074c334833b06ce0392002c2c5003202b4001804500421434005800d000213ec2f7802d026614bc2cc810503a63c742de85b9085610fc7dc853d0ce23f2c28d852901ca00141bc808700ae15042c085771aa61274739408789f60c3c2a182c680af039427d859903a6040c88f8661099e15140438056800b0de4002408780b2074c081911f0cc61a4c30b8351139a021c1e585d1072e296485b4103865e457a072c3370672015e0728d82801b13ec129830b0a8e20bc32f864f0456003429e851b058d002e0228003015a0b1402b82530a8e002c12f4057858a00640568045000617bc2cc806b004a015a035c3730041015e035805681cb39dc73884951ce901ae0108f65023a0b6c1b3837917e603543d44057858a00640568003008a17bc27d805717563be41d781031b12361421582e502a1015e0008003008a17bc01086bd016e015c1bc8d8680af35bc073889c804302b4022800300320b1402b806b004217bc27d859904a60c2c2a3882f0016197c37386fb0c9e15942dc822b0a62003416340218042039400c8045058a000405685990006015c2f7806b004a08746b7402182520082035c13500d504ce2f784fb087a04ca09ac003008a015c2f780ad0b320064162802480d70394001804500ae02b400c82c500d63714417865f0cea17bc040832680d703940108003015a0c24185806b1b190396001804500ae17bc27d80ad0032000401682c51f7210ac09940578042012402280030032000401680ad023a015c28c8f63026a0c2c6cc84f5247a03948878d94826b015c7dc842b015a011409a801881cb458410e8dee80af015c019c0ad0066011202bc11d05ce226401080ad008a16640e9801905ca3a740a2882f0cc619840ab8257095204e402b809701ca450473c853f0a3e0cdc26740578032000401680ad020a074c08e8e830672185c02b80591a9e08ec73c413985ca0b9c08e84a9008a006412b80ad028a20bc3318693000200340cd81391cf2147c86282c70a7e0e3c83b8e828273047416d80e51d06023c18d813882af006402280ad0042051409ac82f0cba00041628134828b000c056811d06120c2c09cc06b1b1d04d601681050c5204aa010c0ad008a16640018019000200b408281d3023a0b9c1628157113200840a281351d3a04e40d7812b1b1e18a430581ef1cf20cdc02c851f218a42b431f83cb071e043474141ef8032000401682c5015a011412e82ef023a0c4c1e84139823a00841628019015a0004022815705ce226409a82e5095204e473c846f03dd04e61628899028a04d412b84a901163a74016810503a60cdc09c846703dd022e440808b092a3a0a0f7c42b04ae1f8c23d4135820a04d20a2c10517d204d621f80608043000c02285ef023a0b9c0ab8899015a006417282c5004205141348103085a0ebc09a8fd303de363424a8e80828b17bc2cc802517cd008600180450bde04741738157113202b42cc800100320b141078021004a2eac3958144804317bc016810504d23be4081842d026a10ac21e8d891b1600841d78d84804316640e9848f01ca09141308467084a108c01084e30731098628f83370272273c043860f0c6a0e62072c46f01c9083e00180450bde0474173815711320004056801905ca0b14107810304c2433c10e878a84c3055c08e8001043a032212fc6e724a9083e0018045023a0b9c0ab8899015a166400c800103a60b94162820f087a10fc1508be5092a2f7c19c854504be1b6c3748261023a1c52130d2550b0a2ed212fc51f0a422f745cf823b88de0d94356420f8bde00b4099415785ca0a4a0a8c20f033d011608e82e7008a00046fb81510a1a08447e58d6a82a304741738045000237dc10e8edc808b055c0228019015a041417382e5058a372427e83bd1be20544030842b1e420e9c1e08dd9022a2f120a8c04502ae0b9c0a88dc882af0114173916106da37c41db8de282a30ecc6f14045808a0b9c3bb800106e614341bc8fcb04220af41d98d50808b)))) (q (q (ReplayFast.packedGroup 6 0x22c46de424588f2001a121cf5d0bb1073e04881cf0be908ee04b865521110436086827b2321014e017921c804b02e40294005800a0092117c0db11a508ae0408266841f376c625820f0f9e3f0a112c2a707f205de03b81772071087e10b8211181505ce6068c5304ca017a097c173025d084e629843b1bdd083e04082a480d73bb40358182841308246f088851bdd08261048dbf076e370a104c3b30edd07fe064836d073505c60b8800683fb0a3412141ef87f21f220f5cccd1896140c6f1406b80d605820ebc83b0392075c367885f2006127c2e982ef0986129442a8857031a15bc426862b037221420ebc5d3029218cc335870920ce210417a41d581020e3444b834c839f05cc78f41af8092445a05dc04702220f1405d417f88b223020b3c18d033d055e1f98f4882ab034c3538f7282a71e0c479856312f503f6041800701f902f605e919482a3007c76541458f56067a0a1c0391e2e079209cc93d027224ea0a0c6030bb504e609c8941095e24fc29c81290eb6219a09cc129054e219a09ac52f001903f607f856d00a3014407e413383fa0d62094c041026604e40068083025204d418382f7127e24f429c89270b8a337209cc083000e04cc09a893d06f203f418a80d30d3624d41f481da826b04a409c81350e6a0de446a4139826624fc29c893c826b04a409989270106089449f893d1f1600340f685c5128216c46fa809924060adc49d41338252020c3b2812b860e268c06880f705f607f40ff809303ad02364b2808d138104a60948083044a051c099812b127504ce0a389410aba24f2095c1c9127a14e418f893501a6236c1f288008253051c49f411d9046419a032c19700ca1d32087c2a90b4a047c05a41038bc608fa06fd18f00f1033e6db8bb3078236b202ad08f01be10c2022c2c90596070a011c08119a609946f9401998362b12006c777008a00640118345001a2b2c00083c10936226a022c00d043a08445658023003200041a283c10936359a00cc023001a2b2c00c8055019e084c0228a99087e012488b8154819f01540118019085600345658aaf0092000488b8155019e10fc562405580460064215800d15963e5410e82110092000488b8155019e10fc6144023801a2b2c011821d042203346a64023801a2b2c0118213019a2b9a011cacb019a2d1200cc00d159600644028023008a2abc00a8ac4808b003456582131532005455b4023803200340408acb0046084c54c80011f7a01242e488891062445c57084d30b0a0e9c1de81550a8e4954574873b0bde011404b914115d9008e00c800d15962bc45578fbd009220c488b8001003e05542e485ef05ae2c044f18285125900660068acb1f2a08741088fbd009235040008d6703e2445c2e484d309aa055468e84ef1a720ecc6ae801f1e9a015479d400d9596008c0008f8b1f2204740068019178207cc2e48049111237cc392911709a613542d4801f07663d3479d822f00ab0f5c87186308033003456580011f16006424d8df28033008c56580011f160f047c8400d80462b2c0008f8b1f220854006881d043e34c40878acb001a207400ac001003100360118acb00023e2c7c8811d0e221a0c3748215001a040c00a8b9b03e617247c48d310e4a346412085ef05ae151c2df853924a90056006810300462b2c0008f8b1f22047438886890c5e08541e083a9077e34c46938d2d0a26152c0f88725002a435c8a08054801b008c56580011f163e4408e87110d1218bc10a80310a2e222441481291a56041c392812b059234841df800d1a5904a656581258b3e0f3208ec42b00462b2c08e881d087e10d4081856700a904765658023000201347ba81030866042c02ac82b1bcd008e5658023163600041198f8b00aa026458c4055962e2b2c0118b1b00aa445a011c11d00462c6208ec11d1595008e58b8acb024a20740118055809220a4000812880472b2c5718b1700023e2c585843f039e07c40f584d30a262c640998a9d04e22bdc2a383b3074e0ef45888b0f162a41dc02a8b13161a165c0114133959600040f88513163204a67c583c1161504965658b1700023e2c585821f16320064087c3c11051006600c871e821705ec2ff41039636221c69940f1a106119414680e782160f12071c001022607c206dc1531d5a0e9476340cf808e0584041806b086102d600082ec8157415c26f83da80bf017c63380cf1886038c02f837518cd017e0558c6f00be304410c8c4280bf036c55e80e700be02d401040e798863084055821318dd036e62180ab08c1031e44484d109a6082410240ab8156136463840b59886020c05a8007157902d605a80db018e31ba071c21d1579036e3b28abd0a1a3f2c61082111885033e1b98c6e818f11243b28abc815702ac0638279013203360008f8a818f02ac2748765157a310c13b80b5842e3042055c0ab015b0db436b40ab815631ac0568c6923be0e749168c66815b12e436b40ab96e602ac056836d0eb902b62a580ad157a310c76a8460815b0dec5b980ab98d605041da84b918cd022e446855d1115021e00080b71f1101ae00081d50092108408780f101e6033438f81f109a214b404180b5060d0146120805100af00047c4405184821dfc34c867104821dfc06880cf01e203348688aca808b1bac37786e709ea165c06d85350b6d010e0008f0a8067) (q (ReplayFast.packedGroup 6 0xc0c10142598b6a12b426185fd0f0d06fe12e8ee881e303c47d3415d82ba0d6206dc52b01b5014e0df8258807b00f402941eb84ee07aa10fc21f1ea5098635980b484bf21e4461895e847702dc3b2804106d5014602880fe844f0db40164033806603fa057c0af0665083e8628dc483ef0bec14681c483e700fc026804704f107b602388171dd507ae2898f3283bf246c49085a711e502f63af821d017907568e3855d0ded06b64199166832b0b3455c410ba31e0f82011c081004636d2049c3e5012503f601f802d81fa042c1b98dbf032a00b46ee8439030e378a016c195033a00b43bb80ff105900b601685cb021500b6085802d06e606546df8a670a21065608583731b7e03f4215802d189610fc6f1859f082503f60ca80fd019a06540f540fd9bbe1ddc07e41958eee2c440ca8c4b06e636fc018802d08a214746f18ccd0b1a1a2432381ad1b5e11ac3c086c9177635c40ed871320a506b63bb8b111b7e00c46f08f291b5d06563bb810b032a000406680430a1a22246df8bbb01fe13a43b641958eee042c1b98dbf03be076c7958ccd0e5a0e2a085c7771622377c085821b1999042e066810a81fb042c3b9402d805a06b46f1402d8eee00b407e83730fd103f601685a501fa1ddc0ea8c4b032a1dca0eac7770ee6115c0ea8ddc8227044c7e541d58eee36fc1de81db1e563782016c5a501fa1ddc0168dbf0216377c0ca8c4b08ae37741de81d51bc1075e28682c503e1075692d87f2805b0dcc3bb8b1101fa116c625802d08a637746ed8ddf09ea443c6d740fd81fa312c0ea81ad0eee075c3f440fd83aa03f40f5c7770fd103f63bb81d503b6376c0d68de303aa0dcc0f58f091b7e10cc27281ed199a0e2c12080fd106d07b61b9877701fe20b43b541eb83aa07ac0bd857a83d71ddc0ed41d583aa312c3bb81eb021614746ef41eb83aa173c62541d5835a07540ebc373032907563bb8ddf1f72042a0d6c777030e312c0d687e906e607520d6c1871896000428b888903ad061e22e82e90b89042e6df8b110a5e0e0408587110d021abc0c38c4b035a16943c9852f1ece00320d6cdbf1bc606b422a800103ae07cc10441ad9bc604946ed84f72226165420a8467024a376c23d81630359061e0f58187041107ae6df819d177603fc1e0882d1bc1042e6df81eb189601347ba8de30866376c000810a83d736fc21f84351bc604946ed41d783ae047c0d241d780023e1a0eac37f032a14240ea41959bb6047c6f18195199a0b640eb8507041e36ba0ebcde31bb60dfc0ca81d59f96076a0cacdbf0a1a00044448bbb09421a2431790d71b5d061e416876511aa00cc36b417f8b8a16d40e1416f850200fa08cc2c5060d03d601e880281b300ec01c9172801f0eec007409388a6110c1b08093037a415c06c816f219e0f6a06cc0d906c2024c03c81bd013609fa06cc361012606f404d807901561c5c1a6409b89d212e41ed409380f20dd407f407986ea00ca025c3b7073e375a019c36d006603341b9836100f21fa405b80fd071900ce066804b02fe0dcc1b0836d03ae07ac77187d709a2134c26a80f502f611dc33f827b006606c425a809b003a024c006409b83b20f64013809b032900ce0ec81a1030618740c38301006606ac05a81bd0f3a1da2049c28d0409009e0ec80930cfe009c13d806d01b2422a07ac1eb1dc613543eb80cd03ae0db4025837306c211ec33f8473023203d40ce8817132e3edc39e823b203103d60d080f503aa1fa208cc119239107ae066836d03b2012c0bf837306c2110c22d8453044e41143fc81bd16ae12640f541d783ae116c229877c83af0dcc77184d122ee00320eac3db037906e6264808b0aba1ce20a1c1c302861eda0d3c0b5022e0be4161418b85a60b540e1416f918a420c4298496825f00047b7412b9176157445f403f823a04ac4f98081054e216401f82a701020bfc427830503ad00fe0958081023a0a9c42c89f30a72212c01f884d02de20ec42f85b10bba1c3438286d30cce04bc181884e825f02042e981b910a23bac0c582a90cae0bcc09781a70342127c801416f823a04ac04082a710be04ac040811d054e21644f98539029316c41f982b68257020c0038149028e04aa0a4c14903ea020c08e917b01020a7447488ed11de14e412388e505fe07b4471816f0b620f9415b416f823a0a748c78083000e020418a80790d36239c1f68b568293020c08e800701020a7400688e9008614ec47383ed06ad047608e8eeb055202044918921029223fc0b7830511e616c423b891712563c34832416f8102052448d88ab02de0f940ea4149823a0bfc0fb8f0b06060524003837903aa076a0fbc11d001a052617b8eea823b02044908907124607dc42d811d029223cc19081b911fe0c0c4558077038e466c48b891b1eda097a0a4c11d0102248418282ff115623fc03b85d3029247b448d411d8102248c49085a50b5e16c448788f3027e0c1417f88ab11fe02d403b814912360aa408e41f78102248c4908083115609842d888f3028e0bfc47588ff03ee41b448d866d0da60e1a130c081010622ac491892104c223cc17f88ff0ba60cc448d42618102020c455892312420c848dc891a84bf11d4487416f810223fc0b7892084bb0b5413a40198f6a006209ed04503b21d540d2813d09e1095e2e989fb029207dc8cb42539b8e) (ReplayFast.packedGroup 6 0xfc06440bd8eca03dc75e8379001a3cb43ab84db138a0db4019828103ba02f4064412d86f20032029c76500a6006c0d1405386f20004099812d007e0db43b281b301e600343ff9239077a046c0d8814700a504b63b2812c81c3079c09d40d59996086c587405580aa261a044c0cd00f20a02043c4ff03c9004e00983671d12004c0168369043a2cfa009c02d0026021c744821d043204d459f842f19dd021e0a78e8b0026021c016807d1d1a38ec2f787a280530c24193401380261ddc59f4013805a004c10e8e88802739cc02c8159000204cc19b8087005a3dbc39a851d00fa004c0148be118f23a34070815b0e6e08446a480d1248238240aa81050cc6185c04480d51b0d056e03e8e8d0a3a31e416b8e3a82b31ddc59f802d042e33ba0aac2ef05ee17e47044087810e33bc041802d000e085c59f40878eca021c07f414f824203f20a5c957209e25b20a1c88f008a017416b8c58827f00f40f240ab86ce02aa06fc0df027e070c16a8ab4827f0b4c16b8ade81bf017c15a82d915a1036e2ae84af100d03663d78040815f0364609407d80fa0dcc1bc8509015e036c41683670ce2037c22e813f0a1e0f6a09fc1bd1e9a08ba06dc03306fe0d9c1b983790a123f2c338807d131a0ccc7a680db0196021c39140e98896045204fc3ff013e1822065cb4d06461d4a046c2ff04c101c60468071119902364dd808d134227044e180cb1116071c0a184c70da215c43678633018a01dc0f081fb01d2047c4c280a3034a3f9c17f849f13260d6c4b2408d828602344e0917d0d9e032c44581c705fe000409f408d8196222c0e3814312ca270c4e0808d095e06148e18569056e261419089b502be264c1aa84731dd6181c09a414381961ce4445407180e200944874129895e08a2038c0cb111602a404082410d1e15b45e1807100022704182800705fe335402a89bb119a1d444c24071810209044b28f8900e1032e11d806b010200cc3b28083119a04a44dd81c900a2270c34783e507fa12bc26089a11bde1b2c2bf80cb096a3d540dd828902ca264a09fc169130904f61c6802c826700cc416411b82361f9a098c36d01f9042e28f8bb680c70804031810a824300cc274411183521244129410f92b2006c7d440e3807e2ae458382d1059a2c6c1198acc80fb115406f40218eca001c03e802081332ad421f8ade806715b43b2809906da00ca06fc5c11e89034600080e300262032035c9211236248c06f88ab0392034448b814b070e12bc3678709024223cc08888ff026243bc087806a8223034448b80df11560e1c36787090242044206fc0d1122e24842e8808310b6246c0e58479121e130c49140d1a39e03441a680d110b6246c0e4803f22fa1b442b8807701a7253481c40d182c607643b280d1026604f41f2838d01a6055406f815c827b23fc49081fb123504ce0a38f5107ca077a068c765123600fc0ec815f027e45f43658f550d42053c09e890b028623ac06881330d4d04f61fe813c829f1d9401f8f2d11d6050c19f890a828740c4145826b069607d411182ff03f104fe1f2815f071a04f614383550c3a1d82098c92b0cde400a088c2ff11e5040610a82f481e31a3c487868f0aba244a053c18d208e006c0d0409196de2f1421f8bb480db3eb4213818e80cb01e41c04055a46e087410c8adc808318f486740278f2e01b200dc01b02f611ec013809d033a41140ec819701620fec3fd8811027e05ec023830707120aac1ff81bd032e076405883fb02c2076a013c13f033a065c0bd80b7027a092c0ad8306803711d40208027032e011c40b8065046e0584416877f00aa006c0e78091012e0bfc3fa834d02e23c040ed405582f607640ac81c500aa04c417f83fb01ae1a141f88357001901562ff920900a901960138047138d009e05b8161008e20b423a881704f611d405b882d02c2076425d80b1033a065c02381ed01e24064032811108de02ec21483fb09c6009a032c0b7032e076425d81c5016205ec9048473047201948da830680db2ab43ba8b6280d7437c8324025860a0094181817b010601b41ff80a7020201ac3f583d7111211e426a85ac82030c0c182817b04de053c40f40f985ae3102053c0a700da020c1ff8305004a0c0c0bd80f902023f940064127808a078a080c87904be15340b340f9814e01b404183ff06060f8c00640a786f201b61828025060605ec0be847900da1f8c0d2406d9f161cd41c0831300190096181830504c609040bd808303b2058c0be8479014e0f941b68379004a13e407c807f00da0ffc06b83d701ba04041f18825245e0d7409385af0285049e4a7887b125a19644bd406d82fa05ec053836d004a0d940ba8303010607640e285d7031a01b413c83ff04be0f8c12e8f3a81f305f40bd80a706da00941b2847902ea0c0c182808303b20ffc07c81c504de175c0c681ab00da097c258820281f3029c04183ff02fa05ec1b6802508f20c0c18281d90306035c1eb8825096a06ac0c880f8814f0c14041826d04920c14412808302f60c0c0ba847902fa098c0ec816303563cbc13781c10fd606f482180b900f2035c06e850502021a1415181b90992029c3cf85b1024e070a137d059103d09b623c817502fa0c0c182826302f61fa419e8489050209ec0ed84b70f3a06c43b4426784ce380416b805c84cf0b24452425d89b6))) (q (q (ReplayFast.packedGroup 6 0xc40ce8bb5006a1904305806f011f0d9402f8dbb07960de4107406f806200bc0ce8bb5077600b2017c04b033a012c017806f0866021e01883c1019202bc5de406f806201c42b0838a8097006c07d402f8856116c22b844702f200bc07d809d04820e2a017c1dd006213ec5858dc31b8200bc2f685970b7a1c04323808700361992018c031163205e40474031809600c4066804b809601bc02a404b811e02f4025801b0f11012e047804f0a160dbc399900506c600b42278def0772012c5e181ed01b209ea047c1150eee023c58c4115819a1ddc1b98054817b0dcc018408f98a600c466a8dc7011e090405e81c1043637cc03e8891041a436c69840bd80621c2a047ccd500de178491c807d1bed00c60cd80311be601f43c48015119100c60cd81a31b8e00c406480fb011e02bc6f484331bee0bac7c3408f98a6488c21a81251bd100c62158031066a00540c88c532446084c6ba843506ca07446f4805f1b9a045405e83cb00b2375c6d490c5011e041430641a39b8e1dac104801518a6488c21a85170e0e37a20cdcdc7006201bc0d1876b041200540c88c531b6e066c18e800b000237cc7c387111bee224434482d71e3218bc78d8de88347371c1b28379057e0f2c02f40ed9e422b0410b848081cf030407640bb99aa33142f78cd6812f025c05d824307ae039a0bfc8bf00ee05c201dc299007505ce2b981cc82b714e40a4c591098e180c87940e1817203820a2c42b02fd050e0998624801704cc005410da12a043209ac1fd0409043e1f981d481ef02040b940eb854e07ba044c3f90fc203aa031c08900c6068c0fd829d053600340a1817503ea043c17f80f71e1e087412b410f811200340fd830705ee06c4003819900c60a6c14e8eeb03520c840ad4107a4561a5a044c133007e19c404480f30a3a051413f4089807e00940038671011204cc13d82810f56006c0d0869b06f20d9c083810f08f612cc79d872e821f0ae42394107807e04cc140808906561cba044c03f02660222031c0631016053a031c1a303f6041c15388b500ee043c0f5893107ca0fbc2f2893900c604d2087c1a9021e0bfc0d8410f83f6001c08382a7116a01dc04d81a3039616c41908933021e3bac24f82f7200604d48ea410783f6068c05b81070a7208040ac81a905fe05240d842018a721794108824683f7009401f41998136087401d400580de157402f858b000a14bc03240f59ac210fc61240af891e299c22684e308e21dc40cc40ab86f202aa01ec0f5007a02ba030c05f07010146028806083f301448a941ed80a212f20dcc05103710436028810c83b307643fd40bb80a202ea045c051011507ae028824e813b014404e41e780a21fd20f0c05107d5077e02884c881af076406b41cf80a209220e1c0510e8107060288548837b01441a141bb80a21b920d9c051037906c60288340835301443d141a380a21e820c8c0510805063e02886f0830b076425d417d83b211fa0bac051108905c6028887a82d3014443a416780a220fa0b2c05110bd0586028884c82bf014442c415d80a221720adc05110fd0566028886282ab0144438414f80a221aa0a3c0511091050e02888948277014443b411d80a221a2083c051107903fe028884281fb014442340f780a221f2063c051113902de028886c80bf01441ff40538966029a028c0530eca03fc05b813300be1d940298050801f160c0074051a3ae0c5402887610719013602682e10fed026e04d80c70019026e1bc809a81d301f405a40ad81a2003204dc09b165e2ccc09983b31671026e5998079015a2ce446a809a815b2ccc03c80ac818f03a401d8133019a000459c8b2f1612161408e80c715f209c41e08aa0818f2ce4111827f077a2cd41d38067018e2cc2074c03b15a2086458440d383ba1c2a056c3bb1541027e8be86d10ae2034a030d1910221017e11d805301f900ce019809a807704cc73580ad1c8200ec1e0806117ad00ee3bb803b19ce2cdc10b8db4807700ec7368827013d00ee074803b00bd03a62e7809f9cb2390404f8e6b076a0e745eb81eb1ca1027e72c83b31c8100ee0748b3706ea390404f803b07820ea473587c31ca1027e0748b371cb20dd47208133013d03a60568e410bee38040688d41042236d2056c1331cd601e4007836d1cb1027e1d98e6a80c336d404f83bd1cca067402f8081014602b40308e6c815b00ec2f08ce680c3027c1de8e65003e025c0ce805f09fa03a472f8107086a018416285c513ce138204fc0ad1cd500ee5eb803b1f7a39aa01dcdb500a6100c6be816100be10fc02485a5003e0ef404b8e65209200ec162826701a2278c6a08285027212cc1cc891509c618c201dc09700be10fc28081d900760f5c0d883890bee0184700810720b6397a01dc05f00763d7c23e848f013e397a079c049025d035616285c4817b0b8c3de409f886a041c265806081370f940de83610135011604f80450726050a04fc25100bd026604c809f041608343bb8b0a813f0264105820d03ea1ddc7f9862081331ddc04c81f50e461ddc04c821119ae1ddc04c81f5087e087a04cc09915a5020e147874480a71d9405e80f323ca02f41bc800d0106014c18382fb07fa00cc1b68765007e3e2491c87ff074e03541de809f0235035606a801e817b0de4006803306da1d9475e80f71e5a1d5c26d89c5017a) (ReplayFast.packedGroup 6 0x1bf40288b0b176a023c6e08dbb00561a54307859d0212147c02c80110db202942aa8557018d014609980350062003c00a80610dfa115c02686f903a61ddc04383c10b3a2a745db851f00b212742aa854700e22e9c2198f7500a101866e283c11781003e09980310eee01841b6819d001e331c1e08b8a80c31ddc01a806080ff14dc2ad859280eb000401d406d816a00ea020c03f027900160118009115200fc0248005015204cc02e88ae800b002402481cb07ee1d2c457874f0aba131c14f86cf0d9a227c35d869f07920f1c1c18005079626b41a58355114e00fc0948083091606d405f80c10a02180c2ba857308da03bc03a8040800b01241fb81cb115e131c36886f30d961a843a78133114603142bb83d30d460d2c0024049828e03f40ba80ff0a72043a01dc08d004a01240e7803b00fe01b40b3917d02e215743df406d80da127c05384a280db01fc036803b0092131436886f3044a03ac23c812a80db01b409981bb06ba00c2046c049001200ec0b0808d044a2282046c06d00120f9a036c009011a00ec0b081cb00da01fa046c025009200ec03f808d0396024411288be8123157412c408d8076012404681cf097e1b3c384807f02e216d44bf408d895600ea039c07301cd01b601f8049039e002401d815b02c1015e2e981808093073c01d8049001201ac09d817700ad0126004806b0092015e01288ba809304ec03b803b22fa1b442b886cb0d7e1b3c319816302660024035813b0092001c81c816b036a047c40780a3034a067c140849f031a03340a583830ebd012681e806280830ce402083910d3a1a2c30c86810c7610341a34041881e1a041a3840b08123cfa01dc97302d20a9c0998041006100de024827e804701ac004c2410ada00dc01d877f012a09040fc802300fa024402b8023007601e401b80f70efe0204018824108560234036881504ca0024663406d8b3e025422284d3221a08f483b806d08de0e044d6805e811b00dc07b8081006222b413287e480af008c01d8079010200c401b809708aa015c13286c080af331c1de8cd0804702040188563010200dc02b809d00b600c43bf8241004612cc0a981df219e00b402f82ff07c604b2011c081006e015c04e805b00761dfc04a824103062564275913f09a6138c7e5808d00460f3c4bd409d8076090404e4057806e1dfc01d82410122063c02b4091803600ea02bc08100620904078803701ee020401887a504ca3ff201dc70b006f090401b90a3062e02040998031002a02ac04884570d1d00de18b805702661c5402b8133048200dc021803a806f04cc01b80810ac600c201bc08101620c5c02b803709ee14bc05e83470d02197400682410002096c17780ad000e02c404080d101862ae458d85f9160d030e040804702fd02f60408091026600c2058c241223102b61208043001a0c0c056403586f200d2056c00104b502ae2a880810115024605585510102024438a8433010e022a048c081012102ae0408bc5010209a46dc409781021a3c0184091812209a43d2409380661daa045c03301f501be0998031005a01bc03080011f16039402bc02100ad022601883b3005901be0168133076600c2030c033026600c401683b30ffd01762ae8030806701740188033044d0176030837300f201741ba85ea80c30eec113405d9f72024c113404f850200fc018805b00ba013c0178cd6809f0b1416a81bf17161fdc02783c1198d01761408133007e00c402e806b0aba00c411a806b02ca089423c88ae80bb04cc01f80310d1a01740ef832505590176162803f005a01847c4813300ba1c5401f802d06ca0cd401f805d026600c4016806100862264346842b1e0e012c01b85b10b560d1c34085610ab20f0441a863f02162f02030c05f079600fc02e8133006210ac28280610cca09343cd80ab06f60d941a3906b04561a0430590c504fa00bc66440618036016a02ec0930261002e025800b05ae03cc09980ce8017002c0798c4507822dba028c191036d012e023804b001a034402d404b80b6002c025850d058a22240db404b8166016a024c02104f501064bb855d12e5008603c8041004209c402488890e6a1344031887900be11d41228486809309c40318879004207a41488821048a46ec03040418092010409780ac808306bc00a8041008f078c09380f900b901060108479035e0084215827104ee09144418015016a22242698f8b02fe12642208277093200c40108271002a0904259858f1e7617bc3f640218092445c0128277004200c413880a3008201c404581b90aba00b44df805f10f204e40618088808300847dc8049002a448479084b50f16010402f847b083e035c0f3404184ee187a010c0251f7202c4010827104ee0104269850d00c6001c43c805f072e054410e80ca8083012400081f080430104138801500c621e414881bd0b9a078400180d100020514010805d065a0b240cc404184e2018c43c83a2806b147401a8133003605ba01ac02d02660dcc01a80310766331a01ac1dd006a011c0ce813300a20824088809713c6065c13d810d0caa01041eb84470b46062201ac1330f72003a017c7770266006c007c035005e034c00782d503ba1b0201ac3730f1100be0188187036e2c6c1b9821b1be9003e017837303ba00c401a802d001e0a04035403586da00be025802f1616)) (q (ReplayFast.packedGroup 6 0xc0c01c847908ee0002001c0170012001400c8303001e00ec00580150a72015c387864b08f200c400181f50b66003403e804a800b00640038005007600a4008803b007e00a406880350019006600e80750076001c014800580ee001200bc0090079004e01e802300ae0092000c03d184e1b4437983f900fe072c2b880730d9e19ac35d85390a66000400c8017004212b40a68469205a1754080840521fa12742a981728003000400940058002001201fc001011100f6000806a8077000401f40378002020a01ac001008500ce0009118805f00040b2402b8002057a012c0011205008e00089248043000448c401b8002057200cc0010f19005e0008900802b000447e400b80022472001c90d000300541bf801500fa0dcc00580190a3a075c00180010b96018c00b8061005e016400d82fd023211dc23c83791f5a05b402283a28033003c005801500fa016c1bc836700fa12240d58063011a037c0268211038600d2005c01500ea003c03e801902420de40ed802b0366077c03380630015006603e806d00ea00ec7e5802f229100560078121004600dc01e80d5002a018c6b1805b008e00847f387eb0032138c0374015804600f406a8025009e005401085fa802b048401b803304f206ac05c81d900e205f408b81a1002a3d34864403d824200dc0128023005601d413c8007001a0c4c25b806500be0f8c2a78ef300ba081c0e2802f09ba17040434023824200f402880211fce014c0d28037010a433c0118081011645843944023824200dc02990cf00a200843f58777007a010405981e70045014623c812100f200f400380550ffe046418c8051012100f621581210482007403a800700aa01ec27c87ff007a0d1c344867b011e1154048c3bd0235023e36080a1080d01ee03a807980f209e2011c07b0045023616281128017002c05d408b858a279a031c28300c500ee14181070075022616280e2810f069c01d4083858a06b2040c283020501c601182c50f6501be162863080d30b147f440678f76008a030c6f500450176141868480b3257c0114051858a3e1a027c2c512ea008a026d0570045010614a80228073002c6694035801632da019c231004500c600582208053002c566401f8016335a00dc2c505810066141823e802b037401140138f4e01aa005c133002a00a4005877703ba085c10c8013030e006c12a82cf03260dcc1e086c6802b00a401f800b03ba00ec00a80e903ba00a401f803b002a018c040800b0eee085c10c805506220064594801f09fe00e408281e50c8a18b41408037016a0a34118803110120ecc1de87e90236115489290cb006500c620b9110805300a40078012805300a4018800b0eee077401d800f016a01f4006806f06da1ffc1de811b08aa0d942e0805f07820f7c2f581c1040900a6018800b0eee0774007801300760a0401b89b7016a01e403e800d0ffe0ef408d806708aa17040708134803b0c1401d4013802601f4014821704320072014c01300fa002c3bb81dd0052204c10d819480670d9402f847b1fc2135c1eb83df030a0712014c00b03ba01a403e8784803b002c3bb86368017002c03c801d0016050c01f8032803b002c03c800b003a1454231903708be069200ec1330076002c1b9877703ba013c360400b8eee0774005803b003a061c03e86c105a600643f7401d801600ec00780138eee07740c5805b042e026a005c04d026600240ee800b06f20d9c82b8013045a0102009c0130016172c3bb82dd058a002416f81dd0266141409f86450d0e416c16180ed003a163486d859a8027002c026836706f2415c16f82dd058a002417b801280171ddc16e82c500120b7c0ee81330a0a04fc32186770d82015401a84070bde002c014905a801707743bb82df05ba03b4162800a802701440d9801280a307741c58099036603d2026c063009a00ec028807d03ba003c02d4051801e018c026803b03ba016c0069105003a04da026c0630eee0b7409981dd05be013408383790112166a026c063026600c43bb82dd03ba0b7c28282c5001204fc321867700161e94790803520b60c2419385ef080d00d617b800c801700243bb81dd07161ffa000c07d06e6000428e800b007500be81e802280570bfc01d402380c6008c015813300ba251a015c0231295009e01383f322fa1b3c0ab87090281008e01a8023005e018c09980310aba00aa011c063004614e4026805101b6002401288ee80a304cc03180310aba0552026c025001223a201ac035009a008e0128022809b00d40998063004a0024018855d11dd00d60288539009a22cc0a787f1128600d417f84750076473409c4035806a22ca026c051009a0fe4013853900c60522026c02700a214e402485e51e2a0564026811c80a3018c05b88b5128a072c1fa809e809b0bfc23a803b024604e201ac14f125e071c8d3402f816e01dc45a402b82aa01dc45b402783960724024400f801e00fc008801b04f1005600d828080230004008845708b6005400781f3025e04cc3bb8027043a1062008c011009a05ec3c88306802304cc00781f302f63c1c847817d060e018c0fb8036801f004400a800f0266022a008c00f006a04cc017803119a21ddc037836d077a331a007c133001e00540498457001e3ee402680150eee04cc018803503fe1be402f80af06ca074c1e5863900c2) (ReplayFast.packedGroup 2 0x2002400b803b003614e40028003005d001600e8017001200040158049003600ec29c8026800716c40018011030e007a001c5b1009600cc03480388003005c00480050606000c61386cf0e12004c0048019000a003c01d80010066012c23c80368003005c00480050076000c1fc802d06f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25428 : (runProg 6 (evenMask 217) (s25428,get4 s25428 0) p25428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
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
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h78 h88 h94 h96 h100 h102 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u84 := (R u20 Z970 20)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R u96 (R (R (R (R Z1653 u80 80) u88 88) u94 94) u95 95) 96)
  have u128 := (R u96 (R (R (R (R Z1656 u80 80) u88 88) u94 94) u95 95) 96)
  have u124 := (R u128 (R u108 (R u92 Z3116 92) 108) 128)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s25428 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4624,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z964 u84 84),Z6095,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2083,Z7031,Z2083,Z2083⟩,⟨(R u63 Z3239 63),(R Z7585 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u100 Z180 100),Z4876,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R Z1128 u88 88) u94 94),Z6659,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2301,Z7135,Z2301,Z2301⟩,⟨Z3632,Z7745,Z3632,Z3632⟩⟩,⟨⟨Z406,(R Z5350 u124 124),Z406,Z406⟩,⟨(R u92 Z1423 92),Z6790,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R u49 Z2549 49),Z7269,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3849⟩,⟨⟨(R u15 Z631 15),(R Z5631 u126 126),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u100 Z1867 100),Z6898,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2862,(R Z7443 u94 94),Z2862,Z2862⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4688 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z6219,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2128,(R Z7057 u94 94),Z2128,Z2128⟩,⟨Z3359,Z7614,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z239 65),Z4938,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u20 Z1194 20),(R Z6720 u94 94),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2349,Z7170,Z2349,Z2349⟩,⟨Z3680,Z7768,Z3680,Z3680⟩⟩,⟨⟨Z473,(R (R Z5415 u120 120) u124 124),Z473,Z473⟩,⟨Z1507,Z6810,Z1507,Z1507⟩,⟨(R u49 Z2598 49),(R Z7307 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3883⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z5820 u120 120),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u38 Z1927 38),Z6925,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2947 113),(R Z7494 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4744,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R Z6407 u94 94),Z1076,Z1076⟩,⟨(R u108 Z2163 108),(R Z7082 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3488,(R Z7694 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z305 15),Z4984,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1286,Z6742,Z1286,Z1286⟩,⟨(R Z2476 u44 44),Z7201,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3735,Z7820,Z3735,Z3735⟩⟩,⟨⟨Z509,(R Z5493 u126 126),Z509,Z509⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6842,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2701 49),(R Z7350 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z4032⟩,⟨⟨(R u79 Z748 79),(R (R Z5850 u120 120) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1943 38),(R Z6956 u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z3012 u124 124) u126 126),(R Z7525 u88 88),(R (R Z3012 u124 124) u126 126),(R (R Z3012 u124 124) u126 126)⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1092,Z6555,Z1092,Z1092⟩,⟨Z2180,Z7103,Z2180,Z2180⟩,⟨Z3559,(R Z7721 u94 94),Z3559,Z3559⟩⟩,⟨⟨Z365,(R (R Z5056 u124 124) u126 126),Z365,Z365⟩,⟨Z1322,Z6764,Z1322,Z1322⟩,⟨(R u113 Z2533 113),(R Z7238 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3773⟩,⟨⟨Z562,Z5567,Z562,Z562⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6878,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u38 Z2769 38),Z7382,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z4100⟩,⟨⟨(R u20 Z876 20),Z5995,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R (R Z2028 u111 111) u119 119),Z6994,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u63 Z3128 63),(R Z7550 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4636 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,Z6135,Z969,Z969⟩,⟨Z2089,Z7036,Z2089,Z2089⟩,⟨Z3317,Z7590,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z200 1),(R Z4882 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1153,Z6691,Z1153,Z1153⟩,⟨Z2316,Z7149,Z2316,Z2316⟩,⟨Z3641,Z7751,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z426 1),(R Z5393 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,(R (R Z6795 u88 88) u94 94),Z1447,Z1447⟩,⟨(R u113 Z2569 113),Z7276,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3860⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R (R Z5647 u112 112) u120 120),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R u38 Z1879 38),Z6902,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2878,Z7447,Z2878,Z2878⟩,(R Z4302 u120 120)⟩⟩,⟨⟨⟨Z35,(R Z4704 u124 124),Z35,Z35⟩,⟨Z1032,Z6279,Z1032,Z1032⟩,⟨Z2134,Z7065,Z2134,Z2134⟩,⟨Z3412,Z7620,Z3412,Z3412⟩⟩,⟨⟨(R u38 Z263 38),(R Z4948 u112 112),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1235,Z6724,Z1235,Z1235⟩,⟨(R u38 Z2356 38),(R Z7177 u94 94),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3688,Z7799,Z3688,Z3688⟩⟩,⟨⟨(R Z482 u14 14),(R Z5428 u120 120),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R Z1525 u14 14),Z6815,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u113 Z2623 113),(R Z7313 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3915⟩,⟨⟨(R u15 Z728 15),(R (R Z5833 u112 112) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1931 38),(R Z6935 u94 94),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2968,(R Z7499 u88 88),Z2968,Z2968⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4750 u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1080,Z6443,Z1080,Z1080⟩,⟨Z2167,(R Z7087 u88 88),Z2167,Z2167⟩,⟨Z3510,(R Z7699 u94 94),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z318 15),(R Z5033 u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1294,Z6747,Z1294,Z1294⟩,⟨(R u49 Z2509 49),(R Z7206 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3756,Z7829,Z3756,Z3756⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5507 u120 120) u126 126),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1763 u102 102),Z6847,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2719 49),Z7355,(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R Z4048 u126 126)⟩,⟨⟨(R u15 Z765 15),(R (R Z5859 u112 112) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1950 38),Z6962,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z3016 u126 126),(R Z7530 u88 88),(R Z3016 u126 126),(R Z3016 u126 126)⟩,Z4400⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4807,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1096,Z6571,Z1096,Z1096⟩,⟨(R Z2212 u44 44),(R Z7120 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3574,(R Z7729 u94 94),Z3574,Z3574⟩⟩,⟨⟨Z375,(R Z5323 u112 112),Z375,Z375⟩,⟨(R u92 Z1330 92),Z6771,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R u113 Z2537 113),(R Z7246 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3813⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5575 u124 124),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6882,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R (R Z2801 u120 120) u126 126),Z7396,(R (R Z2801 u120 120) u126 126),(R (R Z2801 u120 120) u126 126)⟩,(R Z4116 u124 124)⟩,⟨⟨Z908,Z6025,Z908,Z908⟩,⟨(R u38 Z2033 38),Z6999,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3184,(R Z7555 u88 88),Z3184,Z3184⟩,(R Z4458 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4656,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z976 20),Z6159,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2104,(R Z7042 u94 94),Z2104,Z2104⟩,⟨Z3321,Z7596,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z221 65),(R Z4894 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z6707,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2330,Z7156,Z2330,Z2330⟩,⟨Z3647,Z7756,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z441 65),(R Z5401 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1470,(R Z6799 u88 88),Z1470,Z1470⟩,⟨(R u113 Z2573 113),Z7288,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3866⟩,⟨⟨(R u79 Z657 79),(R Z5689 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1897,Z6909,Z1897,Z1897⟩,⟨(R Z2884 u64 64),Z7470,(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4720 u112 112) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1053,Z6327,Z1053,Z1053⟩,⟨Z2143,Z7069,Z2143,Z2143⟩,⟨Z3432,Z7628,Z3432,Z3432⟩⟩,⟨⟨(R u78 Z281 78),Z4959,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1259,Z6729,Z1259,Z1259⟩,⟨(R u38 Z2365 38),Z7184,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3699,Z7807,Z3699,Z3699⟩⟩,⟨⟨(R u78 Z491 78),(R Z5440 u120 120),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6831 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2652,(R Z7318 u88 88),Z2652,Z2652⟩,Z3954⟩,⟨⟨(R u15 Z732 15),(R (R Z5837 u124 124) u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1935 38),(R Z6946 u88 88),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2978,(R (R Z7516 u88 88) u94 94),Z2978,Z2978⟩,(R Z4356 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4787,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1084,(R Z6511 u94 94),Z1084,Z1084⟩,⟨Z2172,(R Z7092 u88 88),Z2172,Z2172⟩,⟨Z3522,(R Z7709 u94 94),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z334 79),(R Z5041 u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1298,(R Z6753 u94 94),Z1298,Z1298⟩,⟨(R u113 Z2525 113),(R Z7211 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3761,Z7838,Z3761,Z3761⟩⟩,⟨⟨(R u79 Z543 79),Z5524,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1788 u36 36),Z6861,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,Z7361,Z2753,Z2753⟩,Z4064⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5870 u112 112) u120 120) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2001,(R Z6982 u94 94),Z2001,Z2001⟩,⟨(R u63 Z3024 63),(R Z7539 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4413 u124 124)⟩⟩,⟨⟨⟨Z146,(R Z4812 u126 126),Z146,Z146⟩,⟨Z1108,Z6595,Z1108,Z1108⟩,⟨(R u108 Z2219 108),(R Z7126 u94 94),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3589,Z7733,Z3589,Z3589⟩⟩,⟨⟨Z380,Z5333,Z380,Z380⟩,⟨Z1355,Z6776,Z1355,Z1355⟩,⟨Z2541,Z7251,Z2541,Z2541⟩,Z3826⟩,⟨⟨Z593,(R Z5580 u126 126),Z593,Z593⟩,⟨(R u100 Z1857 100),Z6888,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R (R Z2805 u102 102) u120 120) u126 126),(R Z7404 u88 88),(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R (R Z2805 u102 102) u120 120) u126 126)⟩,Z4260⟩,⟨⟨(R Z914 u84 84),Z6043,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2040,Z7013,Z2040,Z2040⟩,⟨Z3196,(R Z7563 u88 88),Z3196,Z3196⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4672 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z983 20),Z6195,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2109,Z7049,Z2109,Z2109⟩,⟨Z3326,Z7603,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4900 u112 112) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1186,Z6715,Z1186,Z1186⟩,⟨(R (R Z2344 u111 111) u125 125),Z7162,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3663,Z7764,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z450 65),(R Z5406 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z6804 u88 88),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u113 Z2577 113),(R Z7293 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3876⟩,⟨⟨(R u78 Z704 78),(R (R Z5703 u112 112) u124 124),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1922 u102 102),Z6917,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2921 49),Z7486,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4314⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4732 u124 124) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1071,(R Z6379 u88 88),Z1071,Z1071⟩,⟨Z2153,Z7075,Z2153,Z2153⟩,⟨Z3445,(R Z7689 u94 94),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z290 78),Z4972,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1273,(R Z6734 u88 88),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7188 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3718,Z7815,Z3718,Z3718⟩⟩,⟨⟨(R u78 Z498 78),(R Z5485 u120 120),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6837 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u20 Z2665 20),Z7329,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z4000⟩,⟨⟨(R u15 Z737 15),(R Z5846 u126 126),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1939 38),(R Z6951 u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2987,(R (R Z7521 u88 88) u94 94),Z2987,Z2987⟩,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4795 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1088,Z6537,Z1088,Z1088⟩,⟨(R u108 Z2176 108),Z7097,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3536,(R Z7715 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z343 79),(R Z5050 u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1308,Z6760,Z1308,Z1308⟩,⟨(R u113 Z2529 113),(R Z7216 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3765,Z7850,Z3765,Z3765⟩⟩,⟨⟨(R u79 Z551 79),(R Z5530 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1800 100),Z6867,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u38 Z2763 38),Z7375,(R u38 Z2763 38),(R u38 Z2763 38)⟩,Z4092⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5959,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,(R Z6990 u94 94),Z2016,Z2016⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7545 u88 88),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R Z4418 u126 126)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4824 u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1123 u88 88) u94 94),Z6617,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z7130,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3603,Z7739,Z3603,Z3603⟩⟩,⟨⟨(R Z401 u80 80),Z5345,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u92 Z1370 92),(R Z6782 u94 94),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u49 Z2545 49),Z7256,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3832⟩,⟨⟨(R u108 Z606 108),(R (R Z5584 u120 120) u124 124),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6893,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u63 Z2815 63),(R Z7434 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4268⟩,⟨⟨(R u20 Z925 20),Z6071,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z2050,Z7019,Z2050,Z2050⟩,⟨(R Z3200 u64 64),(R Z7578 u94 94),(R Z3200 u64 64),(R Z3200 u64 64)⟩,(R Z4504 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4628,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z965 u84 84),Z6099,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2084,Z7032,Z2084,Z2084⟩,⟨(R u63 Z3241 63),(R Z7586 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4879 u112 112),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1129,Z6663,Z1129,Z1129⟩,⟨Z2312,Z7136,Z2312,Z2312⟩,⟨Z3635,Z7746,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z411 1),(R Z5351 u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u96 (R u92 Z1426 92) 96),Z6791,(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨(R u49 Z2550 49),Z7270,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3854⟩,⟨⟨(R u15 Z634 15),(R Z5634 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1871,Z6899,Z1871,Z1871⟩,⟨Z2871,Z7444,Z2871,Z2871⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4692 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z6223,Z1023,Z1023⟩,⟨Z2130,Z7058,Z2130,Z2130⟩,⟨Z3378,Z7615,Z3378,Z3378⟩⟩,⟨⟨Z247,Z4944,Z247,Z247⟩,⟨(R u20 Z1195 20),Z6721,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u38 Z2350 38),Z7171,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3682,Z7773,Z3682,Z3682⟩⟩,⟨⟨Z475,(R (R Z5416 u120 120) u126 126),Z475,Z475⟩,⟨Z1509,Z6811,Z1509,Z1509⟩,⟨(R u49 Z2606 49),(R (R Z7309 u88 88) u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3884⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R Z5824 u112 112),(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨(R u38 Z1928 38),Z6929,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2958 113),(R Z7495 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4747 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,Z6411,Z1077,Z1077⟩,⟨(R u108 Z2164 108),(R (R Z7084 u88 88) u94 94),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3493,(R Z7695 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z308 15),Z4995,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1287,Z6744,Z1287,Z1287⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7202 u88 88),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3737,Z7822,Z3737,Z3737⟩⟩,⟨⟨Z512,(R Z5495 u112 112),Z512,Z512⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6844,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2705 49),(R Z7351 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,(R Z4036 u112 112)⟩,⟨⟨(R u79 Z751 79),(R (R Z5851 u120 120) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1944 38),(R Z6957 u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R (R Z3013 u124 124) u126 126),(R Z7527 u88 88),(R (R Z3013 u124 124) u126 126),(R (R Z3013 u124 124) u126 126)⟩,Z4376⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4800,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1093,Z6559,Z1093,Z1093⟩,⟨Z2182,Z7104,Z2182,Z2182⟩,⟨Z3560,(R Z7722 u94 94),Z3560,Z3560⟩⟩,⟨⟨Z366,Z5313,Z366,Z366⟩,⟨Z1323,(R Z6765 u88 88),Z1323,Z1323⟩,⟨(R u113 Z2534 113),(R Z7240 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3774⟩,⟨⟨Z565,(R Z5568 u112 112),Z565,Z565⟩,⟨(R u100 Z1847 100),Z6879,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u38 Z2773 38),Z7387,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z4104⟩,⟨⟨(R u20 Z877 20),Z6007,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z2029 u111 111) u119 119),Z6995,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u63 Z3137 63),(R Z7551 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4640 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z971 20),Z6139,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2090,Z7037,Z2090,Z2090⟩,⟨Z3318,Z7593,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z201 1),(R Z4886 u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1154,Z6695,Z1154,Z1154⟩,⟨Z2318,Z7150,Z2318,Z2318⟩,⟨Z3642,Z7752,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z434 65),(R Z5394 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,(R Z6796 u88 88),Z1452,Z1452⟩,⟨(R u113 Z2570 113),Z7277,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3861⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R (R Z5649 u112 112) u126 126),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u38 Z1880 38),(R Z6903 u88 88),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2880 u64 64),Z7449,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4304 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4708 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1048,Z6283,Z1048,Z1048⟩,⟨Z2136,Z7066,Z2136,Z2136⟩,⟨Z3417,Z7621,Z3417,Z3417⟩⟩,⟨⟨(R Z268 u14 14),(R Z4949 u120 120),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1236,Z6725,Z1236,Z1236⟩,⟨(R u38 Z2359 38),Z7178,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3689,Z7800,Z3689,Z3689⟩⟩,⟨⟨(R Z484 u14 14),(R Z5429 u124 124),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6816,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u113 Z2624 113),(R Z7314 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3918⟩,⟨⟨(R u15 Z729 15),(R (R Z5834 u112 112) u126 126),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u38 Z1932 38),Z6936,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2969,(R Z7500 u88 88),Z2969,Z2969⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4784,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1081,(R Z6495 u94 94),Z1081,Z1081⟩,⟨Z2168,(R Z7088 u88 88),Z2168,Z2168⟩,⟨Z3515,(R Z7701 u94 94),Z3515,Z3515⟩⟩,⟨⟨(R u15 Z320 15),(R Z5038 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1295,Z6748,Z1295,Z1295⟩,⟨(R u49 Z2511 49),(R Z7207 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3758,Z7830,Z3758,Z3758⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5508 u124 124) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1765,Z6855,Z1765,Z1765⟩,⟨(R u113 Z2732 113),Z7356,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z4057⟩,⟨⟨(R u15 Z767 15),(R (R Z5864 u112 112) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,Z6968,Z1977,Z1977⟩,⟨(R (R Z3017 u124 124) u126 126),(R Z7533 u88 88),(R (R Z3017 u124 124) u126 126),(R (R Z3017 u124 124) u126 126)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4809 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1099,Z6579,Z1099,Z1099⟩,⟨(R Z2214 u44 44),(R Z7121 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3575,(R Z7730 u94 94),Z3575,Z3575⟩⟩,⟨⟨Z377,(R Z5324 u120 120),Z377,Z377⟩,⟨Z1334,Z6772,Z1334,Z1334⟩,⟨(R u113 Z2538 113),(R Z7247 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3814⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z5577 u112 112),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u100 Z1854 100),Z6883,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7397,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,(R Z4120 u126 126)⟩,⟨⟨(R Z911 u84 84),Z6027,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u38 Z2034 38),Z7000,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3186,(R Z7556 u88 88),Z3186,Z3186⟩,(R Z4460 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4660 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z977 20),Z6163,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2105,Z7043,Z2105,Z2105⟩,⟨Z3323,Z7597,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z225 65),(R Z4897 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z6711,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2339,Z7157,Z2339,Z2339⟩,⟨Z3649,Z7757,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z446 65),(R Z5402 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,(R Z6800 u88 88),Z1471,Z1471⟩,⟨(R u113 Z2574 113),Z7290,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3873⟩,⟨⟨(R u79 Z659 79),(R Z5690 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1911,Z6910,Z1911,Z1911⟩,⟨(R Z2885 u64 64),Z7471,(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z4310 u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4724 u120 120) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1057,Z6335,Z1057,Z1057⟩,⟨Z2144,Z7072,Z2144,Z2144⟩,⟨Z3434,Z7630,Z3434,Z3434⟩⟩,⟨⟨(R u78 Z284 78),(R Z4962 u112 112),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1260,Z6730,Z1260,Z1260⟩,⟨(R u78 Z2381 78),Z7185,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3703,Z7812,Z3703,Z3703⟩⟩,⟨⟨(R u78 Z492 78),(R Z5451 u120 120),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1659,(R Z6832 u94 94),Z1659,Z1659⟩,⟨(R u20 Z2654 20),(R Z7319 u88 88),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3976⟩,⟨⟨(R u15 Z733 15),(R Z5839 u112 112),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u38 Z1936 38),(R (R Z6948 u88 88) u94 94),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2981,(R (R Z7518 u88 88) u94 94),Z2981,Z2981⟩,(R Z4358 u120 120)⟩⟩,⟨⟨⟨Z87,Z4791,Z87,Z87⟩,⟨Z1085,(R Z6519 u94 94),Z1085,Z1085⟩,⟨(R u108 Z2173 108),(R Z7093 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3524,(R Z7710 u94 94),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z335 79),(R Z5043 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1305,Z6754,Z1305,Z1305⟩,⟨(R u113 Z2526 113),(R Z7212 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3762,Z7839,Z3762,Z3762⟩⟩,⟨⟨(R u79 Z544 79),Z5527,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1789 u36 36),Z6862,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2755,Z7363,Z2755,Z2755⟩,Z4068⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5871 u112 112) u124 124) u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2002,(R Z6984 u94 94),Z2002,Z2002⟩,⟨(R u63 Z3025 63),(R Z7542 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4414 u124 124)⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4819,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1109,Z6599,Z1109,Z1109⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z7127 u94 94),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3598,Z7734,Z3598,Z3598⟩⟩,⟨⟨Z383,(R Z5337 u120 120),Z383,Z383⟩,⟨(R Z1364 u28 28),Z6777,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2542 49),Z7253,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3829⟩,⟨⟨(R u92 Z594 92),(R (R Z5581 u112 112) u120 120),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6890 u94 94),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u63 Z2808 63),(R Z7408 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z4262⟩,⟨⟨Z915,(R Z6059 u94 94),Z915,Z915⟩,⟨(R u38 Z2044 38),Z7014,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3197,(R Z7564 u88 88),Z3197,Z3197⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4676,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z986 20),Z6199,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2115,Z7050,Z2115,Z2115⟩,⟨Z3327,Z7609,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4901 u120 120) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1188 20),Z6716,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R (R Z2345 u111 111) u125 125),Z7167,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3668,Z7765,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5412 u112 112) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z6805 u88 88),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2594,(R Z7296 u94 94),Z2594,Z2594⟩,Z3880⟩,⟨⟨(R u78 Z706 78),(R (R Z5704 u112 112) u126 126),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1923,(R Z6918 u88 88),Z1923,Z1923⟩,⟨(R u49 Z2926 49),(R (R Z7490 u88 88) u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z4316⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1072,(R Z6387 u88 88),Z1072,Z1072⟩,⟨Z2154,Z7076,Z2154,Z2154⟩,⟨Z3460,(R Z7690 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R Z296 u102 102),(R Z4976 u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1282,Z6735,Z1282,Z1282⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7191 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3719,Z7816,Z3719,Z3719⟩⟩,⟨⟨(R u78 Z502 78),(R Z5490 u112 112),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6838 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2668 u36 36),Z7330,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z4020⟩,⟨⟨(R u15 Z738 15),(R (R Z5847 u112 112) u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u38 Z1940 38),(R Z6952 u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2989,(R Z7522 u88 88),Z2989,Z2989⟩,(R Z4366 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4796 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1089,Z6539,Z1089,Z1089⟩,⟨(R u108 Z2177 108),Z7099,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3543,(R Z7716 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5051 u112 112) u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 Z1316 92),Z6761,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u113 Z2530 113),Z7220,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3767,Z7851,Z3767,Z3767⟩⟩,⟨⟨(R u79 Z555 79),(R Z5562 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1809,Z6868,Z1809,Z1809⟩,⟨Z2764,Z7379,Z2764,Z2764⟩,Z4094⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5963,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z6991 u94 94),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R (R (R Z3096 u28 28) u44 44) u64 64),(R Z7546 u88 88),(R (R (R Z3096 u28 28) u44 44) u64 64),(R (R (R Z3096 u28 28) u44 44) u64 64)⟩,(R Z4420 u126 126)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4825 u126 126),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R Z1124 u88 88) u94 94),Z6619,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R (R (R u108 Z2291 108) u112 112) u124 124),Z7131,(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124)⟩,⟨Z3604,Z7741,Z3604,Z3604⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5346,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u92 Z1375 92),Z6783,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u49 Z2546 49),Z7263,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3842⟩,⟨⟨(R u108 (R u92 Z607 92) 108),(R (R Z5585 u120 120) u126 126),(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6894,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u63 Z2820 63),(R Z7440 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z4284⟩,⟨⟨(R u20 Z926 20),Z6079,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2055 u36 36),Z7020,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z3201 u64 64),(R Z7579 u94 94),(R Z3201 u64 64),(R Z3201 u64 64)⟩,(R Z4508 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4632,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),Z6103,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2086,Z7034,Z2086,Z2086⟩,⟨(R u63 Z3242 63),(R Z7587 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4880 u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1130,Z6667,Z1130,Z1130⟩,⟨Z2313,Z7139,Z2313,Z2313⟩,⟨Z3637,Z7747,Z3637,Z3637⟩⟩,⟨⟨(R u1 Z414 1),Z5356,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 (R u92 Z1432 92) 96),Z6792,(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨(R u49 Z2551 49),Z7274,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3858⟩,⟨⟨(R Z643 u14 14),(R Z5635 u120 120),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u38 Z1873 38),Z6900,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2872,Z7445,Z2872,Z2872⟩,(R Z4298 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4696 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,Z6227,Z1025,Z1025⟩,⟨Z2131,Z7061,Z2131,Z2131⟩,⟨Z3395,Z7616,Z3395,Z3395⟩⟩,⟨⟨(R u38 Z251 38),Z4945,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1198,Z6722,Z1198,Z1198⟩,⟨Z2351,Z7172,Z2351,Z2351⟩,⟨Z3684,Z7793,Z3684,Z3684⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z5417 u124 124) u126 126),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1518,Z6812,Z1518,Z1518⟩,⟨(R u49 Z2608 49),(R Z7310 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3885⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R Z5828 u112 112),(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R u38 Z1929 38),Z6930,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2965,(R Z7497 u88 88),Z2965,Z2965⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4748 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1078,Z6419,Z1078,Z1078⟩,⟨(R u108 Z2165 108),(R Z7085 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3495,(R Z7696 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z309 15),(R Z4999 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1288,Z6745,Z1288,Z1288⟩,⟨(R Z2478 u64 64),(R (R Z7204 u88 88) u94 94),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3738,Z7827,Z3738,Z3738⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z5503 u112 112) u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1712,Z6845,Z1712,Z1712⟩,⟨(R u49 Z2706 49),(R Z7352 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R Z4040 u120 120)⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R Z5853 u112 112),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨(R u38 Z1945 38),(R Z6958 u88 88),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R Z3014 u124 124) u126 126),(R Z7528 u88 88),(R (R Z3014 u124 124) u126 126),(R (R Z3014 u124 124) u126 126)⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4805,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1094,Z6563,Z1094,Z1094⟩,⟨Z2187,Z7106,Z2187,Z2187⟩,⟨Z3561,(R Z7727 u94 94),Z3561,Z3561⟩⟩,⟨⟨Z369,Z5314,Z369,Z369⟩,⟨(R u92 Z1328 92),(R Z6768 u94 94),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u113 Z2535 113),(R Z7241 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3793⟩,⟨⟨Z567,(R Z5569 u120 120),Z567,Z567⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6880,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2775,Z7392,Z2775,Z2775⟩,(R Z4108 u112 112)⟩,⟨⟨Z889,Z6019,Z889,Z889⟩,⟨Z2030,Z6997,Z2030,Z2030⟩,⟨(R u63 Z3140 63),(R Z7553 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4644 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z973 20),Z6147,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2093,(R Z7039 u88 88),Z2093,Z2093⟩,⟨Z3319,Z7594,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z212 1),(R Z4888 u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1167,Z6699,Z1167,Z1167⟩,⟨Z2319,Z7152,Z2319,Z2319⟩,⟨Z3644,Z7753,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z437 65),(R Z5399 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1453,(R Z6797 u88 88),Z1453,Z1453⟩,⟨(R u113 Z2571 113),Z7282,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3863⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R (R Z5651 u120 120) u126 126),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1886,(R Z6906 u94 94),Z1886,Z1886⟩,⟨(R Z2881 u64 64),Z7450,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4305 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4712 u112 112) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1051,Z6311,Z1051,Z1051⟩,⟨Z2141,Z7067,Z2141,Z2141⟩,⟨Z3418,Z7622,Z3418,Z3418⟩⟩,⟨⟨(R u78 Z275 78),(R Z4950 u124 124),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1247,Z6727,Z1247,Z1247⟩,⟨Z2360,Z7180,Z2360,Z2360⟩,⟨Z3691,Z7801,Z3691,Z3691⟩⟩,⟨⟨(R Z485 u14 14),(R Z5430 u126 126),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6817,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R Z7316 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3922⟩,⟨⟨(R u15 Z730 15),(R (R Z5835 u120 120) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1933 38),Z6943,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2976,(R (R Z7512 u88 88) u94 94),Z2976,Z2976⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4785,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z6499 u94 94),Z1082,Z1082⟩,⟨Z2169,(R Z7089 u88 88),Z2169,Z2169⟩,⟨Z3517,(R Z7705 u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z328 79),(R Z5039 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1296,(R Z6750 u88 88),Z1296,Z1296⟩,⟨(R u49 Z2515 49),(R Z7208 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3759,Z7831,Z3759,Z3759⟩⟩,⟨⟨(R u15 Z531 15),(R Z5519 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1786 u36 36),Z6856,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2733 113),Z7359,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z4058⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5868 u124 124) u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1978,Z6969,Z1978,Z1978⟩,⟨(R u63 Z3019 63),(R Z7537 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4408 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z4810 u120 120),Z139,Z139⟩,⟨Z1100,Z6587,Z1100,Z1100⟩,⟨Z2215,(R Z7124 u94 94),Z2215,Z2215⟩,⟨Z3578,(R Z7731 u94 94),Z3578,Z3578⟩⟩,⟨⟨Z378,(R Z5325 u124 124),Z378,Z378⟩,⟨(R Z1339 u94 94),Z6773,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2539 113),Z7249,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3816⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z5578 u120 120),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6886,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R (R (R Z2803 u102 102) u120 120) u126 126),(R (R Z7400 u88 88) u94 94),(R (R (R Z2803 u102 102) u120 120) u126 126),(R (R (R Z2803 u102 102) u120 120) u126 126)⟩,Z4254⟩,⟨⟨(R Z912 u84 84),Z6031,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2038,Z7009,Z2038,Z2038⟩,⟨Z3194,(R Z7561 u88 88),Z3194,Z3194⟩,(R Z4464 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4664 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z980 20),Z6167,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2107,Z7046,Z2107,Z2107⟩,⟨Z3324,Z7599,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4898 u112 112) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z6713,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R (R Z2342 u111 111) u125 125),Z7159,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3651,Z7758,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z447 65),(R Z5404 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1473,(R Z6802 u88 88),Z1473,Z1473⟩,⟨(R u113 Z2575 113),Z7291,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3874⟩,⟨⟨(R u79 Z660 79),(R Z5694 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1919 u102 102),Z6914,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2912,Z7477,Z2912,Z2912⟩,(R Z4311 u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4725 u120 120) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1063,(R Z6363 u88 88),Z1063,Z1063⟩,⟨Z2145,Z7073,Z2145,Z2145⟩,⟨Z3436,Z7631,Z3436,Z3436⟩⟩,⟨⟨Z285,(R Z4963 u120 120),Z285,Z285⟩,⟨Z1262,Z6731,Z1262,Z1262⟩,⟨(R (R (R Z2395 u102 102) u112 112) u126 126),Z7186,(R (R (R Z2395 u102 102) u112 112) u126 126),(R (R (R Z2395 u102 102) u112 112) u126 126)⟩,⟨Z3706,Z7813,Z3706,Z3706⟩⟩,⟨⟨(R u78 Z496 78),Z5481,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6835 u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u20 Z2656 20),(R Z7321 u94 94),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3992⟩,⟨⟨(R u15 Z735 15),(R Z5840 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1937 38),(R Z6949 u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2984,(R (R Z7519 u88 88) u94 94),Z2984,Z2984⟩,(R Z4360 u120 120)⟩⟩,⟨⟨⟨Z88,Z4792,Z88,Z88⟩,⟨Z1086,(R Z6523 u94 94),Z1086,Z1086⟩,⟨(R u108 Z2174 108),(R Z7094 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3525,(R Z7711 u94 94),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z340 79),(R Z5047 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1306,Z6756,Z1306,Z1306⟩,⟨(R u113 Z2527 113),(R Z7213 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3763,Z7841,Z3763,Z3763⟩⟩,⟨⟨(R u79 Z545 79),(R Z5528 u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u100 Z1796 100),Z6865,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u38 Z2756 38),Z7370,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z4072⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5872 u120 120) u124 124) u126 126),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2004,(R Z6988 u94 94),Z2004,Z2004⟩,⟨(R u63 Z3037 63),(R Z7543 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4415 u124 124)⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4822 u112 112),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1112,Z6607,Z1112,Z1112⟩,⟨(R u108 (R u100 Z2270 100) 108),Z7128,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3601,Z7735,Z3601,Z3601⟩⟩,⟨⟨Z392,(R Z5338 u124 124),Z392,Z392⟩,⟨(R Z1366 u28 28),Z6778,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2543 49),Z7254,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3830⟩,⟨⟨(R u108 (R u92 Z601 92) 108),(R (R Z5582 u112 112) u124 124),(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6891,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u63 Z2811 63),(R Z7409 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z4264⟩,⟨⟨Z917,Z6063,Z917,Z917⟩,⟨(R u38 Z2045 38),Z7015,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z3198 u64 64),(R Z7565 u88 88),(R Z3198 u64 64),(R Z3198 u64 64)⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4680 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z989 20),Z6203,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2116,Z7052,Z2116,Z2116⟩,⟨Z3335,Z7611,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4902 u120 120) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u20 Z1189 20),(R Z6717 u88 88),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7168,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3670,Z7766,Z3670,Z3670⟩⟩,⟨⟨Z455,(R (R Z5413 u112 112) u124 124),Z455,Z455⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z6807 u94 94),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u49 Z2595 49),Z7304,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3881⟩,⟨⟨(R u78 Z715 78),(R (R Z5706 u120 120) u126 126),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u38 Z1925 38),(R Z6921 u94 94),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2932 49),(R Z7491 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4736,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1074,(R Z6399 u88 88),Z1074,Z1074⟩,⟨Z2155,Z7078,Z2155,Z2155⟩,⟨Z3465,(R Z7691 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z300,(R Z4977 u124 124),Z300,Z300⟩,⟨Z1283,(R Z6737 u94 94),Z1283,Z1283⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7199,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3722,Z7817,Z3722,Z3722⟩⟩,⟨⟨(R u78 Z503 78),(R Z5491 u120 120),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6840,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2695 u84 84) u120 120) u124 124),(R Z7343 u94 94),(R (R (R Z2695 u84 84) u120 120) u124 124),(R (R (R Z2695 u84 84) u120 120) u124 124)⟩,Z4024⟩,⟨⟨(R u15 Z741 15),(R (R Z5848 u112 112) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1941 38),(R Z6953 u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2990,(R Z7523 u88 88),Z2990,Z2990⟩,(R Z4368 u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4797 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1090,Z6543,Z1090,Z1090⟩,⟨(R u108 Z2178 108),Z7100,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3553,(R Z7717 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5054 u120 120) u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 Z1317 92),Z6762,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u113 Z2531 113),Z7224,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3769,Z7852,Z3769,Z3769⟩⟩,⟨⟨(R u79 Z556 79),(R Z5563 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1817,Z6870,Z1817,Z1817⟩,⟨(R u38 Z2767 38),Z7380,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z4096⟩,⟨⟨Z864,(R Z5975 u88 88),Z864,Z864⟩,⟨(R Z2025 u111 111),Z6992,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7548 u88 88),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,Z4424⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4835 u120 120),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1125 u88 88),Z6623,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2295,Z7133,Z2295,Z2295⟩,⟨Z3613,Z7742,Z3613,Z3613⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z5348 u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R Z1393 u95 95) u123 123),Z6786,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u49 Z2547 49),Z7265,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3847⟩,⟨⟨(R u108 (R u92 Z611 92) 108),(R (R Z5586 u124 124) u126 126),(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨(R u100 Z1863 100),Z6895,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u63 Z2823 63),(R Z7441 u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z4288⟩,⟨⟨Z960,Z6087,Z960,Z960⟩,⟨(R u100 Z2063 100),Z7024,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3237 63),(R Z7581 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4510 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4634 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),Z6131,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2087,Z7035,Z2087,Z2087⟩,⟨(R (R u63 Z3247 63) u64 64),Z7589,(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨Z194,(R Z4881 u124 124),Z194,Z194⟩,⟨Z1151,Z6671,Z1151,Z1151⟩,⟨Z2314,Z7148,Z2314,Z2314⟩,⟨Z3639,Z7750,Z3639,Z3639⟩⟩,⟨⟨(R u1 Z415 1),(R Z5360 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u92 (R Z1444 u84 84) 92) u124 124),(R Z6793 u88 88),(R (R u92 (R Z1444 u84 84) 92) u124 124),(R (R u92 (R Z1444 u84 84) 92) u124 124)⟩,⟨(R u113 Z2568 113),Z7275,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3859⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z5644 u120 120),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u38 Z1874 38),Z6901,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2875,Z7446,Z2875,Z2875⟩,(R Z4300 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4700 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1031,Z6231,Z1031,Z1031⟩,⟨Z2133,Z7062,Z2133,Z2133⟩,⟨Z3399,Z7617,Z3399,Z3399⟩⟩,⟨⟨(R u38 Z260 38),Z4946,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u20 Z1201 20),Z6723,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u38 Z2353 38),(R Z7174 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3686,Z7797,Z3686,Z3686⟩⟩,⟨⟨(R Z481 u14 14),Z5424,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1522 u32 32),Z6814,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 Z2610 49),(R Z7312 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3886⟩,⟨⟨(R u15 Z727 15),(R (R Z5832 u112 112) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1930 38),(R Z6932 u88 88),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2966,(R Z7498 u88 88),Z2966,Z2966⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4749 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z6441,Z1079,Z1079⟩,⟨(R u108 Z2166 108),(R Z7086 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3496,(R Z7697 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z315 15),(R Z5000 u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1293,Z6746,Z1293,Z1293⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7205 u88 88),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3739,Z7828,Z3739,Z3739⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z5506 u120 120) u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1736 u36 36),Z6846,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2707 49),Z7354,(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R Z4044 u124 124)⟩,⟨⟨(R u15 Z763 15),(R (R Z5858 u112 112) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1948 38),(R Z6960 u94 94),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z3015 u124 124),(R Z7529 u88 88),(R Z3015 u124 124),(R Z3015 u124 124)⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4806,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,Z6567,Z1095,Z1095⟩,⟨Z2189,(R Z7118 u94 94),Z2189,Z2189⟩,⟨Z3572,(R Z7728 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z372,Z5319,Z372,Z372⟩,⟨(R u92 Z1329 92),Z6769,(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨(R u113 Z2536 113),(R Z7245 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3810⟩,⟨⟨Z576,(R Z5571 u126 126),Z576,Z576⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6881,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R (R (R Z2800 u102 102) u120 120) u126 126),Z7395,(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R (R Z2800 u102 102) u120 120) u126 126)⟩,(R Z4112 u120 120)⟩,⟨⟨Z907,Z6023,Z907,Z907⟩,⟨(R u38 Z2032 38),Z6998,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3182,(R Z7554 u88 88),Z3182,Z3182⟩,(R Z4456 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4648 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z974 20),Z6155,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2102,Z7040,Z2102,Z2102⟩,⟨Z3320,Z7595,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z213 1),(R Z4890 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6703,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2326,Z7154,Z2326,Z2326⟩,⟨Z3645,Z7755,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z440 65),(R Z5400 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1454,(R Z6798 u88 88),Z1454,Z1454⟩,⟨(R u113 Z2572 113),Z7287,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3864⟩,⟨⟨(R u79 Z656 79),(R Z5683 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1887,Z6907,Z1887,Z1887⟩,⟨(R Z2883 u64 64),Z7451,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4716 u112 112) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1052,Z6319,Z1052,Z1052⟩,⟨Z2142,(R Z7068 u88 88),Z2142,Z2142⟩,⟨Z3420,Z7627,Z3420,Z3420⟩⟩,⟨⟨Z276,(R Z4951 u126 126),Z276,Z276⟩,⟨Z1248,Z6728,Z1248,Z1248⟩,⟨(R u38 Z2362 38),Z7181,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3697,Z7805,Z3697,Z3697⟩⟩,⟨⟨(R u78 Z486 78),(R Z5439 u112 112),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6829 u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,(R Z7317 u88 88),Z2647,Z2647⟩,Z3950⟩,⟨⟨(R u15 Z731 15),(R (R Z5836 u120 120) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1934 38),Z6944,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2977,(R (R Z7515 u88 88) u94 94),Z2977,Z2977⟩,(R Z4354 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4786,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1083,(R Z6503 u94 94),Z1083,Z1083⟩,⟨Z2171,(R Z7091 u88 88),Z2171,Z2171⟩,⟨Z3521,(R Z7708 u94 94),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z331 79),(R Z5040 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1297,Z6751,Z1297,Z1297⟩,⟨(R u49 Z2524 49),(R Z7209 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3760,Z7837,Z3760,Z3760⟩⟩,⟨⟨(R u79 Z539 79),(R Z5520 u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1787 u36 36),Z6860,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2745 113),Z7360,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z4060⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5869 u112 112) u120 120) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,Z6970,Z1989,Z1989⟩,⟨(R u63 Z3023 63),(R Z7538 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4412 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z4811 u124 124),Z141,Z141⟩,⟨Z1101,Z6591,Z1101,Z1101⟩,⟨(R u108 Z2217 108),(R Z7125 u94 94),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3579,(R Z7732 u94 94),Z3579,Z3579⟩⟩,⟨⟨Z379,(R Z5326 u126 126),Z379,Z379⟩,⟨Z1341,Z6775,Z1341,Z1341⟩,⟨(R u113 Z2540 113),Z7250,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3823⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z5579 u124 124),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u100 Z1856 100),(R Z6887 u88 88),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R Z2804 u102 102) u126 126),(R Z7401 u88 88),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩,Z4258⟩,⟨⟨(R Z913 u84 84),Z6035,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2039,Z7012,Z2039,Z2039⟩,⟨Z3195,(R Z7562 u88 88),Z3195,Z3195⟩,(R Z4468 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4668 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z982 20),(R Z6179 u88 88),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2108,Z7047,Z2108,Z2108⟩,⟨Z3325,Z7601,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4899 u112 112) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1183 20),Z6714,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2343 u111 111),Z7160,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3661,Z7763,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z449 65),(R Z5405 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z6803 u88 88),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2576 113),Z7292,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3875⟩,⟨⟨(R u78 Z702 78),(R (R Z5702 u112 112) u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1920 u102 102),Z6915,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2920 49),Z7484,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4312 u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4728 u120 120) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,(R Z6371 u88 88),Z1070,Z1070⟩,⟨Z2146,Z7074,Z2146,Z2146⟩,⟨Z3437,Z7632,Z3437,Z3437⟩⟩,⟨⟨(R u78 Z287 78),(R Z4965 u126 126),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1267,Z6732,Z1267,Z1267⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7187,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3716,Z7814,Z3716,Z3716⟩⟩,⟨⟨(R u78 Z497 78),(R Z5484 u112 112),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6836 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u20 Z2660 20),Z7322,(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3993⟩,⟨⟨(R u15 Z736 15),(R Z5843 u112 112),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u38 Z1938 38),(R Z6950 u88 88),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2986,(R (R Z7520 u88 88) u94 94),Z2986,Z2986⟩,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1087,Z6535,Z1087,Z1087⟩,⟨(R u108 Z2175 108),(R Z7096 u94 94),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3528,(R Z7714 u94 94),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z341 79),(R Z5048 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1307,Z6757,Z1307,Z1307⟩,⟨(R u113 Z2528 113),(R Z7214 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3764,Z7849,Z3764,Z3764⟩⟩,⟨⟨(R u79 Z550 79),(R Z5529 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u100 Z1798 100),Z6866,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u38 Z2761 38),Z7374,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z4076⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5955,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2007,(R Z6989 u94 94),Z2007,Z2007⟩,⟨Z3073,(R Z7544 u88 88),Z3073,Z3073⟩,(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4823 u120 120),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1121,Z6615,Z1121,Z1121⟩,⟨(R u108 (R u100 Z2277 100) 108),Z7129,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3602,Z7737,Z3602,Z3602⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5339 u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u92 Z1369 92),(R Z6779 u88 88),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u49 Z2544 49),Z7255,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3831⟩,⟨⟨(R u92 Z605 92),(R (R Z5583 u112 112) u126 126),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u100 Z1860 100),Z6892,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2814 63),(R Z7410 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4266⟩,⟨⟨(R u20 Z922 20),Z6067,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u38 Z2046 38),Z7018,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z3199 u64 64),(R Z7566 u88 88),(R Z3199 u64 64),(R Z3199 u64 64)⟩,(R Z4500 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4684 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u20 Z991 20) u28 28),Z6211,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z2122,(R Z7054 u88 88),Z2122,Z2122⟩,⟨Z3341,Z7612,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z238 65),Z4937,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1192,Z6718,Z1192,Z1192⟩,⟨Z2348,Z7169,Z2348,Z2348⟩,⟨Z3672,Z7767,Z3672,Z3672⟩⟩,⟨⟨Z459,(R (R Z5414 u112 112) u126 126),Z459,Z459⟩,⟨Z1505,Z6808,Z1505,Z1505⟩,⟨(R u49 Z2597 49),Z7305,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3882⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R Z5819 u112 112),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R u38 Z1926 38),Z6922,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2946 113),(R Z7492 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4737,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,(R Z6405 u94 94),Z1075,Z1075⟩,⟨Z2156,Z7079,Z2156,Z2156⟩,⟨Z3467,(R Z7693 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z302 15),(R Z4978 u126 126),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1285,Z6738,Z1285,Z1285⟩,⟨(R (R Z2475 u44 44) u64 64),Z7200,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3733,Z7819,Z3733,Z3733⟩⟩,⟨⟨(R u78 Z504 78),(R Z5492 u124 124),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6841,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,(R Z7346 u94 94),Z2700,Z2700⟩,Z4028⟩,⟨⟨(R u79 Z747 79),(R (R Z5849 u112 112) u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1942 38),(R Z6955 u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2991,(R Z7524 u88 88),Z2991,Z2991⟩,Z4372⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4798 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1091,Z6547,Z1091,Z1091⟩,⟨Z2179,Z7101,Z2179,Z2179⟩,⟨Z3557,(R Z7720 u94 94),Z3557,Z3557⟩⟩,⟨⟨Z349,(R (R Z5055 u120 120) u126 126),Z349,Z349⟩,⟨(R u92 Z1318 92),Z6763,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R u113 Z2532 113),Z7226,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3771⟩,⟨⟨(R u79 Z557 79),(R Z5564 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u100 Z1845 100),Z6873,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2768,Z7381,Z2768,Z2768⟩,Z4098⟩,⟨⟨(R u20 Z875 20),Z5991,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z2027 u111 111) u119 119),Z6993,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u63 Z3127 63),(R Z7549 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4440⟩⟩,⟨⟨⟨Z178,(R Z4846 u120 120),Z178,Z178⟩,⟨(R (R Z1126 u88 88) u94 94),Z6627,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2300,Z7134,Z2300,Z2300⟩,⟨Z3620,Z7744,Z3620,Z3620⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z5349 u120 120),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u96 (R u92 Z1421 92) 96),Z6789,(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨(R u49 Z2548 49),Z7268,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3848⟩,⟨⟨Z618,(R Z5629 u120 120),Z618,Z618⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6897,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u63 Z2826 63),(R Z7442 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4290⟩,⟨⟨Z961,Z6091,Z961,Z961⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z7026,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u63 Z3238 63),(R Z7584 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4512 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25428 ok25428)
