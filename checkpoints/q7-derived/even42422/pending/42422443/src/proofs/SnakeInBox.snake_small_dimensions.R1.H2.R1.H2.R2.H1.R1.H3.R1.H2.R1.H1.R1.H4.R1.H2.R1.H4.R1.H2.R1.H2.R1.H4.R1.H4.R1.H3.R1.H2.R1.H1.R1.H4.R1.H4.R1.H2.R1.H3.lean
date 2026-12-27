import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s36658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13872528070710259515496) (lf 1099000915765919782) (lf 57349)) (node (lf 14832345229) (lf 3539325) (lf 6567806592340562624548) (lf 14832345229)) (node (lf 2072763) (lf 9297861658262689251352) (lf 2072763) (lf 2072763)) (node (lf 139103322218715) (lf 8043735284817523802176) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 1677860873) (lf 2105567) (lf 1004423676336767044) (lf 1677860873)) (node (lf 3691307015) (lf 864785697394393132) (lf 8560226100085774745656) (lf 3691307015)) (node (lf 1908935) (lf 8855211860285916020764) (lf 1908935) (lf 1908935)) (node (lf 1876069) (lf 8265123246295321624660) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 3490073) (lf 1062977062656868447) (lf 1187857)) (node (lf 15906218155) (lf 15033172003) (lf 15906218155) (lf 15906218155)) (node (lf 16175079633) (lf 7600923344060025405484) (lf 16175079633) (lf 16175079633)) (node (lf 15906726059) (lf 990896930509520904) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893331) (lf 3260753) (lf 9002749775282748817420) (lf 10268893331)) (node (lf 1515669) (lf 8264916043329066860560) (lf 1515669) (lf 1515669)) (node (lf 47834326425623) (lf 8265069182209072152622) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153054011731837136) (lf 1044957719029415956) (lf 1153054011731837136) (lf 1153054011731837136)))) (node (node (node (lf 1335431) (lf 9445854497302812360888) (lf 1098971775352168490) (lf 1335431)) (node (lf 1564833) (lf 878301992559493136) (lf 8707691955289546227748) (lf 1564833)) (node (lf 516155) (lf 95667712540696) (lf 516155) (lf 516155)) (node (lf 778331) (lf 116562057658446) (lf 778331) (lf 778331))) (node (node (lf 5033385995) (lf 8658067553) (lf 990900782491205702) (lf 5033385995)) (node (lf 319497) (lf 1135014320024813612) (lf 9002956971651933814852) (lf 319497)) (node (lf 50033081278475) (lf 8265006121918684200988) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906676933) (lf 9150666044325327929434) (lf 15906676933) (lf 15906676933))) (node (node (lf 7674566190327676371080) (lf 3326245) (lf 7674512142180183867400) (lf 7674566190327676371080)) (node (lf 1071961176664260774) (lf 1080977171206242382) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092925651) (lf 7822347323339725979692) (lf 133605092925651) (lf 133605092925651)) (node (lf 13429788191944845590572) (lf 1004392886252634124) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10330320810210796666888) (lf 3440987) (lf 8117513225325939146764) (lf 10330320810210796666888)) (node (lf 135802102669491) (lf 9297978747454954586128) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101255833) (lf 9298167915131978907694) (lf 15101255833) (lf 15101255833)) (node (lf 16577880243) (lf 1004410480049553444) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630683653) (lf 2072701) (lf 1062954527366152242) (lf 4630683653)) (node (lf 6509830173) (lf 878301993096364056) (lf 8707908128071660404772) (lf 6509830173)) (node (lf 680003) (lf 9150449835259330035736) (lf 680003) (lf 680003)) (node (lf 15101305041) (lf 136353804124246) (lf 15101305041) (lf 15101305041))) (node (node (lf 9887580933094851559428) (lf 17248952513) (lf 1004423676739420234) (lf 9887580933094851559428)) (node (lf 32438747504683) (lf 13087719478) (lf 8560280157574954451026) (lf 32438747504683)) (node (lf 61028331806795) (lf 9150593952646429409308) (lf 61028331806795) (lf 61028331806795)) (node (lf 15638257863) (lf 127558314950719) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161207443) (lf 3391803) (lf 7231871349203642138632) (lf 14161207443)) (node (lf 4362444817) (lf 1117015863829921888) (lf 4362444817) (lf 4362444817)) (node (lf 51132995624981) (lf 8855446056262632734764) (lf 51132995624981) (lf 51132995624981)) (node (lf 7584210991) (lf 1004423672578670604) (lf 7584210991) (lf 7584210991))) (node (node (lf 3959660571) (lf 3309923) (lf 9002758786880050085908) (lf 3959660571)) (node (lf 8120639543) (lf 123154966773776) (lf 8120639543) (lf 8120639543)) (node (lf 51133398212635) (lf 8265096208204882935862) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712114419) (lf 1044957720103157796) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 2617368583) (lf 16980549869) (lf 1044936275599810616) (lf 2617368583)) (node (lf 15101075617) (lf 13087506460) (lf 9002956955159259398182) (lf 15101075617)) (node (lf 56630687883271) (lf 8265123213309972791320) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892581) (lf 9150539936938691559502) (lf 1892581) (lf 1892581))) (node (node (lf 3154255887) (lf 3440907) (lf 990907373118521426) (lf 3154255887)) (node (lf 1417261) (lf 12885450816) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 100067101294636) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175145189) (lf 860288693024784392) (lf 16175145189) (lf 16175145189))) (node (node (lf 86321931657363) (lf 3342661) (lf 8560172030501967134728) (lf 86321931657363)) (node (lf 12282388627) (lf 6420169578360718196752) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 9297996778346138517550) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856946257) (lf 1004400583371014164) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 51129505521677) (lf 3277173) (lf 9002947938064399990804) (lf 51129505521677)) (node (lf 32439015923739) (lf 8265105194513416765456) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029609626) (lf 131953878499386) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7986798647) (lf 882796792805621798) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 548869) (lf 13872528070710125199416) (lf 882810541734133802) (lf 548869)) (node (lf 778273) (lf 3441023) (lf 8117333094534983532580) (lf 778273)) (node (lf 1581213) (lf 7084324427007554584600) (lf 1581213) (lf 1581213)) (node (lf 139103053766813) (lf 9298113881832055013440) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 84122371432581) (lf 2056415) (lf 1062957277017636932) (lf 84122371432581)) (node (lf 100617059360903) (lf 927836092177694764) (lf 8707908139066776682552) (lf 100617059360903)) (node (lf 15638077637) (lf 6862972507520915324956) (lf 15638077637) (lf 15638077637)) (node (lf 7047258149) (lf 9150593983432754987092) (lf 7047258149) (lf 7047258149))) (node (node (lf 1140957193) (lf 3440925) (lf 1099005867393450088) (lf 1140957193)) (node (lf 130303739076749) (lf 16107724912) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898670224) (lf 8265006130714777223212) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16846250155) (lf 1044909887320743944) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282159251) (lf 3227987) (lf 6789167508031340363788) (lf 12282159251)) (node (lf 16443187349) (lf 6715398548333900709904) (lf 16443187349) (lf 16443187349)) (node (lf 12618104422856248573974) (lf 8855392014166615818286) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986913395) (lf 1098959680724262932) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1597579) (lf 8255266907) (lf 882803389875388466) (lf 1597579)) (node (lf 1564827) (lf 927820693310300176) (lf 8560172045895129923620) (lf 1564827)) (node (lf 1564859) (lf 8264925054926368129048) (lf 1564859) (lf 1564859)) (node (lf 1827035) (lf 131955220676686) (lf 1827035) (lf 1827035))) (node (node (lf 10403029131) (lf 8658034753) (lf 1044943972181205062) (lf 10403029131)) (node (lf 7046750217) (lf 11678277678) (lf 8707908145663846449220) (lf 7046750217)) (node (lf 12175328513094792527882) (lf 119857237147676) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15369543845) (lf 9298276037806919712880) (lf 15369543845) (lf 15369543845))) (node (node (lf 936836693155217544) (lf 3391789) (lf 6125057697579801018376) (lf 936836693155217544)) (node (lf 385069) (lf 1008922877850550356) (lf 385069) (lf 385069)) (node (lf 133605361377491) (lf 9298086849239174463532) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104396091621) (lf 860288693293219852) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10330428900450345582600) (lf 3277149) (lf 6272631656766815633428) (lf 10330428900450345582600)) (node (lf 100617327796375) (lf 9297996761853464100880) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040021) (lf 105565330604086) (lf 2040021) (lf 2040021)) (node (lf 9224480056519836713138) (lf 909832139095752740) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 11074084997) (lf 70926889492573) (lf 1099000916571226162) (lf 11074084997)) (node (lf 4362346513) (lf 13087473688) (lf 8560054953404329705510) (lf 4362346513)) (node (lf 1728707) (lf 117657945423896) (lf 1728707) (lf 1728707)) (node (lf 17248821409) (lf 136354072559706) (lf 17248821409) (lf 17248821409))) (node (node (lf 95117487743115) (lf 3187075) (lf 1062960575552520266) (lf 95117487743115)) (node (lf 90068884478223274941366282) (lf 1080971125167358006) (lf 9003074078436385194076) (lf 90068884478223274941366282)) (node (lf 43435743043599) (lf 7084333445201925619756) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577781959) (lf 630578720997998600) (lf 16577781959) (lf 16577781959))) (node (node (lf 7748434236364146507923) (lf 3350935) (lf 9002758780282980319240) (lf 7748434236364146507923)) (node (lf 925761) (lf 6420151563962208682000) (lf 925761) (lf 925761)) (node (lf 64327672045637) (lf 9298239971626505338924) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175194347) (lf 1062972117002059788) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537361555) (lf 3539303) (lf 7748461254658811691028) (lf 10537361555)) (node (lf 66524816023577) (lf 7822347307946563190800) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357895706) (lf 8855446061760190873654) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114405) (lf 1098983323445657636) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 9597689991) (lf 1056887) (lf 1062972119954849848) (lf 9597689991)) (node (lf 319523) (lf 981891931620196380) (lf 8560118005998136262698) (lf 319523)) (node (lf 12027736550504384708614) (lf 9298167903037351002136) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876131) (lf 9150548944137946316878) (lf 1876131) (lf 1876131))) (node (node (lf 3154239495) (lf 3260685) (lf 1062964968028889170) (lf 3154239495)) (node (lf 24741897609229) (lf 1080971125838446656) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513271053890756686) (lf 8264961094718503436332) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1925227) (lf 1004410478170505224) (lf 1925227) (lf 1925227))) (node (node (lf 117108525703317) (lf 3260743) (lf 9002947931467330224136) (lf 117108525703317)) (node (lf 8929061901273685835922) (lf 8043483056850111528976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443482325) (lf 8043645202929371578414) (lf 16443482325) (lf 16443482325)) (node (lf 8657969261) (lf 882786897200971796) (lf 8657969261) (lf 8657969261))) (node (node (lf 10478164982626875818004) (lf 3408249) (lf 8560280123490093989908) (lf 10478164982626875818004)) (node (lf 11585104751532957909018) (lf 9298140877041540218896) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725987057755) (lf 9150593969139103825978) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712130775) (lf 1004413778718703654) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16712130745) (lf 909820589593149482) (lf 77978150488493595035746308)) (node (lf 188431) (lf 107212852977692) (lf 7674647265562168016932) (lf 188431)) (node (lf 16980123805) (lf 7895981166252251250712) (lf 16980123805) (lf 16980123805)) (node (lf 1135030266232520916) (lf 9150548936441364922432) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 684626317392527492) (lf 2023615) (lf 1098986069003329604) (lf 684626317392527492)) (node (lf 1035923583015338118) (lf 1008900885470511148) (lf 8117477227315245695044) (lf 1035923583015338118)) (node (lf 15637979273) (lf 8264925057125391384604) (lf 15637979273) (lf 15637979273)) (node (lf 7852564549) (lf 8265123247394833252438) (lf 7852564549) (lf 7852564549))) (node (node (lf 5435957257) (lf 3408159) (lf 6051162634893771505672) (lf 5435957257)) (node (lf 3154468903) (lf 16644595832) (lf 3154468903) (lf 3154468903)) (node (lf 50033618214931) (lf 113261241024556) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727060930667) (lf 1062972116733624328) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14429905047) (lf 3424597) (lf 7674674273965792755724) (lf 14429905047)) (node (lf 16443023509) (lf 7895990169053459496976) (lf 16443023509) (lf 16443023509)) (node (lf 16577650887) (lf 8265105211006091182126) (lf 16577650887) (lf 16577650887)) (node (lf 8255332435) (lf 860280998322323492) (lf 8255332435) (lf 8255332435)))) (node (node (node (lf 1089541) (lf 16980599003) (lf 909832140035276850) (lf 1089541)) (node (lf 1826967) (lf 1080971122617221136) (lf 8560226089090658467876) (lf 1826967)) (node (lf 11806492703664705568800) (lf 7084369463003828371480) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 70925010313297) (lf 119860995244116) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 13624270987) (lf 17249050873) (lf 1062972120894373958) (lf 13624270987)) (node (lf 3825508361) (lf 1008901984982138926) (lf 8117513257211776352326) (lf 3825508361)) (node (lf 120410416439435) (lf 138548935098396) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986815079) (lf 122606687084582) (lf 7986815079) (lf 7986815079))) (node (node (lf 3422773267) (lf 3309875) (lf 7231862342004387381256) (lf 3422773267)) (node (lf 385041) (lf 1080981571400237142) (lf 385041) (lf 385041)) (node (lf 8929206034056162730178) (lf 8855392013067104190508) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298240007368016167084) (lf 1004410478438940684) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10805780629) (lf 3440993) (lf 7748371182666264117268) (lf 10805780629)) (node (lf 9076653869361651925142) (lf 8265006115321614434320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950489) (lf 9150449851752004452406) (lf 16711950489) (lf 16711950489)) (node (lf 68727597867109) (lf 945860936114782244) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 13221601413) (lf 14020102025499227553884) (lf 891817741928415288) (lf 13221601413)) (node (lf 10805813393) (lf 1080971123154092056) (lf 7305739406784581795878) (lf 10805813393)) (node (lf 1459221259480481796) (lf 136349643374616) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 942181) (lf 138553498501216) (lf 942181) (lf 942181))) (node (node (lf 95118293049477) (lf 3260675) (lf 1099000918181838922) (lf 95118293049477)) (node (lf 129204361732267) (lf 13087752250) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405532717199) (lf 7895990184446622285868) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528037642343) (lf 1004384089891045384) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 15944596496389) (lf 3506497) (lf 8560090965708674318344) (lf 15944596496389)) (node (lf 32439284424723) (lf 7600743184681767469072) (lf 32439284424723) (lf 32439284424723)) (node (lf 12544308438262509879364) (lf 7822239238048180518958) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16040943823) (lf 738671709124853780) (lf 16040943823) (lf 16040943823))) (node (node (lf 12550627475) (lf 3244397) (lf 9002839851673342902292) (lf 12550627475)) (node (lf 16711622839) (lf 8855364976076177129488) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139083) (lf 8265006138411358617658) (lf 138003542139083) (lf 138003542139083)) (node (lf 16443547861) (lf 1004396186532397094) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208351879) (lf 1007711) (lf 1004411581708681284) (lf 11208351879)) (node (lf 1368227) (lf 1135014318951071772) (lf 8560118010396182773810) (lf 1368227)) (node (lf 15503909063) (lf 6862963500321660567580) (lf 15503909063) (lf 15503909063)) (node (lf 1892515) (lf 9150566958536455831630) (lf 1892515) (lf 1892515))) (node (node (lf 9731956871) (lf 3490067) (lf 1099000918718709842) (lf 9731956871)) (node (lf 7315234853) (lf 13826023502) (lf 7315234853) (lf 7315234853)) (node (lf 12396716473473078771728) (lf 7084387488397454164012) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7449960523) (lf 909832137216704520) (lf 7449960523) (lf 7449960523))) (node (node (lf 7822122132367603810436) (lf 3195211) (lf 8707908112678497615880) (lf 7822122132367603810436)) (node (lf 16443187379) (lf 6420241635954756255760) (lf 16443187379) (lf 16443187379)) (node (lf 16443416725) (lf 9298023799943902789678) (lf 16443416725) (lf 16443416725)) (node (lf 132507192107241) (lf 909808494965243924) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537361549) (lf 3539321) (lf 6272640672762163413028) (lf 10537361549)) (node (lf 16845856939) (lf 9298239956233342550032) (lf 16845856939) (lf 16845856939)) (node (lf 68725718605853) (lf 117660629778496) (lf 68725718605853) (lf 68725718605853)) (node (lf 16577781975) (lf 1004418176765280294) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1335429) (lf 17249018089) (lf 1044940128319766570) (lf 1335429)) (node (lf 86441664369572614215221262) (lf 878287698908119056) (lf 7453313358275015016484) (lf 86441664369572614215221262)) (node (lf 16979959965) (lf 9297933715856727310360) (lf 16979959965) (lf 16979959965)) (node (lf 1135028616763703452) (lf 9298167925027583557696) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 5033271307) (lf 9445859000902036996286) (lf 1004417079401119814) (lf 5033271307)) (node (lf 3825524773) (lf 1080958476085649452) (lf 8707800059272789360708) (lf 3825524773)) (node (lf 1908873) (lf 8264961085922410414108) (lf 1908873) (lf 1908873)) (node (lf 16443580645) (lf 9150593984532266614870) (lf 16443580645) (lf 16443580645))) (node (node (lf 114908697043081) (lf 3178789) (lf 6051198663690790535176) (lf 114908697043081)) (node (lf 96218744414351) (lf 963883583041880142) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 123156845821996) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13429788193594314408036) (lf 666609717040283660) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 31337759301641) (lf 3490135) (lf 8117450174931155845132) (lf 31337759301641)) (node (lf 93696104730989123407855638) (lf 9297942718657935556624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101255893) (lf 8855419035764380090414) (lf 15101255893) (lf 15101255893)) (node (lf 16846332147) (lf 860288694903832612) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1409392645) (lf 16846250203) (lf 1004418177570586674) (lf 1409392645)) (node (lf 1318945) (lf 774702703288090648) (lf 9002956954059747770404) (lf 1318945)) (node (lf 1597507) (lf 8855274908481676066840) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600452128) (lf 138552693194836) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 7453250302387237781643) (lf 17249018097) (lf 1004417079669555274) (lf 7453250302387237781643)) (node (lf 860217) (lf 1135002774548742190) (lf 8117513259410799607882) (lf 860217)) (node (lf 1053962173196812426) (lf 8855392004271011168284) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 6912794663) (lf 122609505796159) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403094675) (lf 3424567) (lf 8707601867903835865096) (lf 10403094675)) (node (lf 7583686673) (lf 1117012567442522202) (lf 7583686673) (lf 7583686673)) (node (lf 8929206034056095482002) (lf 8855401020266358947884) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135039063399366828) (lf 1004413776973873164) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 12416458905) (lf 3539297) (lf 6789149498030877360148) (lf 12416458905)) (node (lf 4362543159) (lf 113259361976336) (lf 4362543159) (lf 4362543159)) (node (lf 51133398278219) (lf 119858981978166) (lf 51133398278219) (lf 51133398278219)) (node (lf 13724918087124272316500) (lf 990882084351082532) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 7231862348606289805445) (lf 16980599021) (lf 1004417078461595704) (lf 7231862348606289805445)) (node (lf 12953329817) (lf 878297595318222876) (lf 7748515307749944885286) (lf 12953329817)) (node (lf 1026937276495052932) (lf 7896161310237346398232) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942187) (lf 7896161339924160348238) (lf 942187) (lf 942187))) (node (node (lf 774704907479523466) (lf 3178761) (lf 1004423677142073424) (lf 774704907479523466)) (node (lf 8633913991695816810658) (lf 1008913531397734458) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092566125297806) (lf 9150368781461153497132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905372803303) (lf 860278797419986952) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10182981046451145187346) (lf 3195205) (lf 8707691939896383438856) (lf 10182981046451145187346)) (node (lf 11289920815357227327522) (lf 8855121781696298680336) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16443416787) (lf 102266258800686) (lf 16443416787) (lf 16443416787)) (node (lf 16040714415) (lf 1004393986301149204) (lf 16040714415) (lf 16040714415))) (node (node (lf 1286173) (lf 3441009) (lf 9002893894868871446548) (lf 1286173)) (node (lf 16711688377) (lf 8265096187314162008080) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 113262180548666) (lf 120410684874907) (lf 120410684874907)) (node (lf 8121147495) (lf 860288695038050342) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 13356032135) (lf 115457138689183988937637950) (lf 1004417079266902084) (lf 13356032135)) (node (lf 15369347237) (lf 819749701120606252) (lf 8117450199120411656248) (lf 15369347237)) (node (lf 15637995717) (lf 7822194192156302082076) (lf 15637995717) (lf 15637995717)) (node (lf 1990851) (lf 8043744303011894837332) (lf 1990851) (lf 1990851))) (node (node (lf 13892706443) (lf 3326229) (lf 1062972122370768988) (lf 13892706443)) (node (lf 11611234469) (lf 14362632278) (lf 11611234469) (lf 11611234469)) (node (lf 14027448465) (lf 8855274919476792344620) (lf 14027448465) (lf 14027448465)) (node (lf 7181262891) (lf 1004417075240370184) (lf 7181262891) (lf 7181262891))) (node (node (lf 3691192343) (lf 3490127) (lf 7674584201973245181964) (lf 3691192343)) (node (lf 12013838485) (lf 94567664025616) (lf 12013838485) (lf 12013838485)) (node (lf 134704470204565) (lf 123156980039726) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347153) (lf 1004418175557320724) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14832378013) (lf 3391869) (lf 8117315080136474017828) (lf 14832378013)) (node (lf 12953542813) (lf 85772107743256) (lf 12953542813) (lf 12953542813)) (node (lf 68725718556701) (lf 136352327729216) (lf 68725718556701) (lf 68725718556701)) (node (lf 2039929) (lf 1044957720237375526) (lf 2039929) (lf 2039929)))))) (node (node (node (node (node (lf 90117) (lf 13872528070710259515448) (lf 860285396771553322) (lf 90117)) (node (lf 8117288054694580748428) (lf 3359103) (lf 6789167521225479897124) (lf 8117288054694580748428)) (node (lf 12550774941) (lf 6420241640352802766872) (lf 12550774941) (lf 12550774941)) (node (lf 123709890977949) (lf 8265096213702441074752) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 9739988966106397196292) (lf 2105535) (lf 1044942878508122180) (lf 9739988966106397196292)) (node (lf 6912663591) (lf 878307491996762156) (lf 8707800052675719594040) (lf 6912663591)) (node (lf 1630345) (lf 9150359765465805717532) (lf 1630345) (lf 1630345)) (node (lf 7315726437) (lf 8855419056655101018196) (lf 7315726437) (lf 7315726437))) (node (node (lf 9346855575561) (lf 3522841) (lf 1062977070374420584) (lf 9346855575561)) (node (lf 130303739125901) (lf 15033720928) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206673) (lf 7822284272944942678060) (lf 15101206673) (lf 15101206673)) (node (lf 16040943819) (lf 990866691188293640) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268893319) (lf 3342673) (lf 6789149493632830849036) (lf 10268893319)) (node (lf 2007225) (lf 8855211853688846254096) (lf 2007225) (lf 2007225)) (node (lf 12618104422856248672326) (lf 7896161322331974303790) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153054011731804368) (lf 1062954525352886292) (lf 1153054011731804368) (lf 1153054011731804368)))) (node (node (node (lf 1597575) (lf 2056315) (lf 1099000916034355242) (lf 1597575)) (node (lf 1826977) (lf 864780748316999696) (lf 7674728330355460833316) (lf 1826977)) (node (lf 516151) (lf 7600842268271616311320) (lf 516151) (lf 516151)) (node (lf 778327) (lf 117661569302606) (lf 778327) (lf 778327))) (node (node (lf 5033517067) (lf 8658067521) (lf 990900776048754758) (lf 5033517067)) (node (lf 860199) (lf 819750800632234030) (lf 8560280149878373056580) (lf 860199)) (node (lf 58829979607051) (lf 113260167282716) (lf 58829979607051) (lf 58829979607051)) (node (lf 15906676901) (lf 9150666047623862812768) (lf 15906676901) (lf 15906676901))) (node (node (lf 936828446616682632) (lf 3162411) (lf 7748299118475156291592) (lf 936828446616682632)) (node (lf 1071961176664260750) (lf 1135020368882270286) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361361107) (lf 8265069181109560524844) (lf 133605361361107) (lf 133605361361107)) (node (lf 13429788193594314358828) (lf 860278797688422412) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10330428900450345598996) (lf 3490139) (lf 9002956940865608237068) (lf 10330428900450345598996)) (node (lf 101717107859607) (lf 102264245534736) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040023) (lf 9150666020136072118318) (lf 2040023) (lf 2040023)) (node (lf 16846315731) (lf 891817740586237988) (lf 16846315731) (lf 16846315731)))) (node (node (node (lf 4630814725) (lf 68727732084845) (lf 1062972119552196658) (lf 4630814725)) (node (lf 2214797329) (lf 878307490654584856) (lf 9003056033251550101540) (lf 2214797329)) (node (lf 1614019) (lf 9298023787849274884120) (lf 1614019) (lf 1614019)) (node (lf 17248821469) (lf 138552827412566) (lf 17248821469) (lf 17248821469))) (node (node (lf 9887652990688889487364) (lf 17248821441) (lf 1044946177043005514) (lf 9887652990688889487364)) (node (lf 58827831877675) (lf 927848737836482614) (lf 9003002015344788996178) (lf 58827831877675)) (node (lf 61028331806791) (lf 9150666010240467468316) (lf 61028331806791) (lf 61028331806791)) (node (lf 15638257831) (lf 127556167467103) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013756563) (lf 3440955) (lf 8117315064743311228936) (lf 12013756563)) (node (lf 7583834157) (lf 1135030264486920288) (lf 7583834157) (lf 7583834157)) (node (lf 64327135158341) (lf 9150593961442522431532) (lf 64327135158341) (lf 64327135158341)) (node (lf 7449960527) (lf 1044912086343999500) (lf 7449960527) (lf 7449960527))) (node (node (lf 6107144219) (lf 3342691) (lf 8707628896098669903892) (lf 6107144219)) (node (lf 66524279136281) (lf 131951059927056) (lf 66524279136281) (lf 66524279136281)) (node (lf 67626072694859) (lf 9150539923744552026166) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980549875) (lf 1062954526426628132) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 4764852231) (lf 16980549853) (lf 1044957721445335096) (lf 4764852231)) (node (lf 8265006124671490523280) (lf 927848736091652124) (lf 8707908129171172032550) (lf 8265006124671490523280)) (node (lf 12027736550504854511682) (lf 8855419023669752184856) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925349) (lf 9298113889528636407886) (lf 1925349) (lf 1925349))) (node (node (lf 5301739535) (lf 3178765) (lf 1004423677276291154) (lf 5301739535)) (node (lf 3020251173) (lf 13087801408) (lf 3020251173) (lf 3020251173)) (node (lf 53331750412305) (lf 7600878308063751618604) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712016101) (lf 1004403881100640264) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268876947) (lf 3162439) (lf 9002893888271801679880) (lf 10268876947)) (node (lf 16308953267) (lf 7084252365015470014480) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 105564793733166) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129722695761) (lf 860288693830090772) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 51129237020685) (lf 3309941) (lf 8117513229723985657876) (lf 51129237020685)) (node (lf 67623924949035) (lf 8855401004873196158992) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956382669815962) (lf 136351925076026) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7986667575) (lf 1004410480183771174) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 90119) (lf 16712130805) (lf 882798991828877354) (lf 90119)) (node (lf 221207) (lf 3506559) (lf 8560054952304818077732) (lf 221207)) (node (lf 2072769) (lf 94568200896536) (lf 2072769) (lf 2072769)) (node (lf 139103322218709) (lf 8043744292016778559552) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 9731907717) (lf 2056383) (lf 1062957271447494724) (lf 9731907717)) (node (lf 127005875364007) (lf 927848737165393964) (lf 9003056044246666379320) (lf 127005875364007)) (node (lf 14027366537) (lf 95667980976156) (lf 14027366537) (lf 14027366537)) (node (lf 7852630117) (lf 9298167936022699835476) (lf 7852630117) (lf 7852630117))) (node (node (lf 44531361882121) (lf 3490077) (lf 1099008064269221996) (lf 44531361882121)) (node (lf 15906218125) (lf 16643981347) (lf 15906218125) (lf 15906218125)) (node (lf 1728595) (lf 8855301941074556616748) (lf 1728595) (lf 1728595)) (node (lf 15772246187) (lf 1044957718224109576) (lf 15772246187) (lf 15772246187))) (node (node (lf 14429642899) (lf 3277139) (lf 8560054939110678544396) (lf 14429642899)) (node (lf 1351829) (lf 7084333429808762830864) (lf 1351829) (lf 1351829)) (node (lf 14430134471) (lf 9150539919346505515054) (lf 14430134471) (lf 14430134471)) (node (lf 7852679251) (lf 1099000914557960212) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 1335443) (lf 8255135803) (lf 1004410480989077554) (lf 1335443)) (node (lf 1826971) (lf 927831143100301328) (lf 8707745998485074772004) (lf 1826971)) (node (lf 1564855) (lf 8855220865286147522584) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 136353267253326) (lf 1827031) (lf 1827031))) (node (node (lf 11476770955) (lf 8657969249) (lf 1044957722384859206) (lf 11476770955)) (node (lf 466981) (lf 13087653934) (lf 9003056050843736145988) (lf 466981)) (node (lf 12175328519691862294538) (lf 123155772080156) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9003074085041038983332) (lf 122605479125012) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1204243) (lf 3440943) (lf 6272631650169745866760) (lf 1204243)) (node (lf 4362461229) (lf 1080980471888609364) (lf 4362461229) (lf 4362461229)) (node (lf 120410953375891) (lf 7896161321232462676012) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507057823917) (lf 1004403881369075724) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84122774184073) (lf 3318163) (lf 6789140490831622602772) (lf 84122774184073)) (node (lf 135801968418983) (lf 105562780467216) (lf 135801968418983) (lf 135801968418983)) (node (lf 1745049) (lf 7822284278442500816950) (lf 1745049) (lf 1745049)) (node (lf 2007157) (lf 909817291058266148) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221568645) (lf 68727329366109) (lf 882810542673657912) (lf 13221568645)) (node (lf 6509830161) (lf 927848735823216664) (lf 8707628905994274553894) (lf 6509830161)) (node (lf 1613893) (lf 119856968712216) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005126304) (lf 138553095848026) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 86321394720901) (lf 3195139) (lf 1062960569982378058) (lf 86321394720901)) (node (lf 90068884532266470469812234) (lf 1116999922186387510) (lf 9003074085033454960744) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465358) (lf 95669054717996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577781927) (lf 1004379691844468744) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 3375425) (lf 6789167505832317108232) (lf 1220629)) (node (lf 925713) (lf 6715299469142098378768) (lf 925713) (lf 925713)) (node (lf 51132995510293) (lf 9298276000423524368428) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175194343) (lf 1098955282677751820) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537361547) (lf 3211625) (lf 8117396136133673811988) (lf 10537361547)) (node (lf 8120639513) (lf 7896134284241535614992) (lf 8120639513) (lf 8120639513)) (node (lf 104576584825607806998102042) (lf 9298167919530025418806) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712114389) (lf 1098968476817285156) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 10134560903) (lf 1056863) (lf 1098983324787834936) (lf 10134560903)) (node (lf 352291) (lf 1008913529384468508) (lf 8707691958588081111082) (lf 352291)) (node (lf 14430101703) (lf 9298239960631389061144) (lf 14430101703) (lf 14430101703)) (node (lf 1925351) (lf 9298122896727891165262) (lf 1925351) (lf 1925351))) (node (node (lf 5301723143) (lf 3293453) (lf 1062972121699680338) (lf 5301723143)) (node (lf 59926403964965) (lf 1116999922857476160) (lf 59926403964965) (lf 59926403964965)) (node (lf 1513262256791076880) (lf 8855256905078282829868) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7449976939) (lf 891817738707189768) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268876933) (lf 3293511) (lf 8117513223126915891208) (lf 10268876933)) (node (lf 1515699) (lf 8855139796094808195088) (lf 1515699) (lf 1515699)) (node (lf 14832803989) (lf 8265006131814288850990) (lf 14832803989) (lf 14832803989)) (node (lf 7584194641) (lf 1004410478975811604) (lf 7584194641) (lf 7584194641))) (node (node (lf 10478164982626875817996) (lf 3424633) (lf 9003001981259928535060) (lf 10478164982626875817996)) (node (lf 11585104751532957843482) (lf 8855446040869469945872) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332555816989) (lf 9150666026733141884986) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712130743) (lf 936853736994242598) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 1106053) (lf 17249018101) (lf 1004413778987139114) (lf 1106053)) (node (lf 516119) (lf 107213926793251) (lf 8707664933691781955620) (lf 516119)) (node (lf 1417373) (lf 8264916047727113371672) (lf 1417373) (lf 1417373)) (node (lf 1008927827197329564) (lf 8265123235300205346880) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 1138699) (lf 1958111) (lf 1099000917779185732) (lf 1138699)) (node (lf 1035927981061849222) (lf 1008913530458210348) (lf 9002920942854914785348) (lf 1035927981061849222)) (node (lf 1908945) (lf 8855220867485170778140) (lf 1908945) (lf 1908945)) (node (lf 7852564517) (lf 8855419057754612645974) (lf 7852564517) (lf 7852564517))) (node (node (lf 79724190736521) (lf 3440927) (lf 6789032397843495747592) (lf 79724190736521)) (node (lf 7449468971) (lf 16912449571) (lf 7449468971) (lf 7449468971)) (node (lf 63227757748243) (lf 116559775957036) (lf 63227757748243) (lf 63227757748243)) (node (lf 62129722712109) (lf 1098983321566609416) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 7896026202252887867526) (lf 3359063) (lf 8117396131735627300876) (lf 7896026202252887867526)) (node (lf 1098979476094877844) (lf 8264925050528321617936) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 14430036119) (lf 8855401021365870575662) (lf 14430036119) (lf 14430036119)) (node (lf 8255332403) (lf 1004396186398179364) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 872488965) (lf 16980598971) (lf 1004413779524010034) (lf 872488965)) (node (lf 1564815) (lf 878287699444989976) (lf 8707800041680603316260) (lf 1564815)) (node (lf 12953526433) (lf 100065759117336) (lf 12953526433) (lf 12953526433)) (node (lf 53332555735073) (lf 123159530176596) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 11476885643) (lf 17249050865) (lf 1098987168514957382) (lf 11476885643)) (node (lf 7046897701) (lf 1008901980485607470) (lf 9002956972751445442630) (lf 7046897701)) (node (lf 1053962173398212802) (lf 7896134290838605381660) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7047274567) (lf 105014501302310) (lf 7047274567) (lf 7047274567))) (node (node (lf 5570453523) (lf 3326259) (lf 7674584199774221926408) (lf 5570453523)) (node (lf 925743) (lf 1135024766928781398) (lf 925743) (lf 925743)) (node (lf 8043744303020015894674) (lf 9150539918246993887276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1080994218402152620) (lf 891789698409218060) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 101715094446217) (lf 3473761) (lf 8117306064141126238228) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 8855301925681393827856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2039961) (lf 9298023804341949300790) (lf 2039961) (lf 2039961)) (node (lf 68727597867093) (lf 945846088077295652) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 11074183301) (lf 14020102025498824900700) (lf 1004411580903374904) (lf 11074183301)) (node (lf 12953329821) (lf 1116999920173121560) (lf 8560118003799113007142) (lf 12953329821)) (node (lf 11953940565910645915652) (lf 138548666662936) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 876647) (lf 136355548954736) (lf 876647) (lf 876647))) (node (node (lf 6346382602072256233604) (lf 3285391) (lf 945870283775557712) (lf 6346382602072256233604)) (node (lf 102816082649227) (lf 927848738104918074) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532684431) (lf 8043564137036567134252) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121032807) (lf 860277697908342792) (lf 8121032807) (lf 8121032807))) (node (node (lf 46731190542357) (lf 3522881) (lf 7231952413996934955016) (lf 46731190542357)) (node (lf 63225878470707) (lf 7822104113566684741648) (lf 63225878470707) (lf 63225878470707)) (node (lf 12544308438262509879316) (lf 8264961095818015064110) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16040943791) (lf 1004392886789505044) (lf 16040943791) (lf 16040943791))) (node (node (lf 14698111123) (lf 3309933) (lf 7748515297854340235284) (lf 14698111123)) (node (lf 106115288719513) (lf 9150512881256066826256) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510733373595) (lf 8855301948771138011194) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298276040563618513108) (lf 860285396503117862) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 13355835527) (lf 974959) (lf 909834881834975295) (lf 13355835527)) (node (lf 1400995) (lf 783720904101576748) (lf 8707691962986127622194) (lf 1400995)) (node (lf 127008023109831) (lf 7084324429206577840156) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990891) (lf 9150593980134220103758) (lf 1990891) (lf 1990891))) (node (node (lf 11745239183) (lf 3178773) (lf 1044956066809110620) (lf 11745239183)) (node (lf 7315234829) (lf 14227767331) (lf 7315234829) (lf 7315234829)) (node (lf 1513271053890756624) (lf 102266124582956) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7449960491) (lf 909801897895477256) (lf 7449960491) (lf 7449960491))) (node (node (lf 1237015) (lf 3244363) (lf 6125057699778824273932) (lf 1237015)) (node (lf 1466533) (lf 6715389541134645952528) (lf 1466533) (lf 1466533)) (node (lf 134705007206597) (lf 113261375242286) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107217) (lf 1004413777510744084) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14832345243) (lf 3187075) (lf 6789149506826970382372) (lf 14832345243)) (node (lf 9224227823600260169882) (lf 6346382606463792283672) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057749) (lf 119859653066816) (lf 68725987057749) (lf 68725987057749)) (node (lf 16577781943) (lf 990896932522786854) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1597573) (lf 141303956185273) (lf 1044928579018416170) (lf 1597573)) (node (lf 1319067) (lf 774708755769425936) (lf 7674674287159932289060) (lf 1319067)) (node (lf 1135012671697289372) (lf 6715398552731947221016) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1135030266232471708) (lf 9150666030031676768320) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 2885804043) (lf 2105473) (lf 945864786217418822) (lf 2885804043)) (node (lf 2617548809) (lf 1080971124496269356) (lf 9002947964452679057476) (lf 2617548809)) (node (lf 1044949476048404616) (lf 8855256896282189807644) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15638241477) (lf 8855446081551400173658) (lf 15638241477) (lf 15638241477))) (node (node (lf 114909770817677) (lf 3227941) (lf 6124985639985762959368) (lf 114909770817677)) (node (lf 131403384971431) (lf 981897981551394894) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 131952938975276) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 110016824881924623630630956) (lf 1004384090159480844) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 18143619751945) (lf 3539287) (lf 9002893890470824935436) (lf 18143619751945)) (node (lf 93696104730989123407757334) (lf 7084369458605781860368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761493) (lf 9298140893534214635566) (lf 1761493) (lf 1761493)) (node (lf 16443662547) (lf 1004403882979688484) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483134469) (lf 16846250171) (lf 1004423675128807474) (lf 2483134469)) (node (lf 2214830105) (lf 878296495538143256) (lf 8560280132286187012132) (lf 2214830105)) (node (lf 565315) (lf 105563317338136) (lf 565315) (lf 565315)) (node (lf 12987084341976450695200) (lf 119861129461846) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 1155085) (lf 17249018081) (lf 945866978798223434) (lf 1155085)) (node (lf 860169) (lf 1135014320159031342) (lf 9002956974950468698186) (lf 860169)) (node (lf 8634058124478159274122) (lf 8043744272225569259548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108203214782563847118569510) (lf 122609640030271) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 12013707411) (lf 3506487) (lf 9002749773083725561864) (lf 12013707411)) (node (lf 532525) (lf 1135026965952036954) (lf 532525) (lf 532525)) (node (lf 1744981) (lf 9150548925446248644652) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 945832893937762316) (lf 1957999) (lf 1957999))) (node (node (lf 12416393353) (lf 3162467) (lf 7231871355800711905300) (lf 12416393353)) (node (lf 35737953558553) (lf 116557896908816) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626206978131) (lf 123157516910646) (lf 67626206978131) (lf 67626206978131)) (node (lf 13724936101522781798484) (lf 1004423674189283364) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1105927) (lf 141304224653533) (lf 1004418177973239864) (lf 1105927)) (node (lf 15100813465) (lf 878301993364799516) (lf 8560172046994641551398) (lf 15100813465)) (node (lf 1630279) (lf 8265096191712208519192) (lf 1630279) (lf 1630279)) (node (lf 876579) (lf 8043735292514105196622) (lf 876579) (lf 876579))) (node (node (lf 774704907278172292) (lf 3211529) (lf 1044957723055947856) (lf 774704907278172292)) (node (lf 8633859947400709554314) (lf 1135014320964337722) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092566125265038) (lf 9297942734051098345516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175145191) (lf 1004393985495842824) (lf 16175145191) (lf 16175145191))) (node (node (lf 10182981044251920580612) (lf 3227973) (lf 7674728314962298044424) (lf 10182981044251920580612)) (node (lf 11289920813158002606098) (lf 9150269686876188377104) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14295916693) (lf 7822257252446690033710) (lf 14295916693) (lf 14295916693)) (node (lf 8855513644349823500462) (lf 1004396185324437524) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944730714125) (lf 3457393) (lf 7748524305053594992660) (lf 15944730714125)) (node (lf 136902151184537) (lf 8855391997673941401616) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956933029675210) (lf 116560715481146) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121147479) (lf 828753597277077542) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 7305658333200028598407) (lf 2105595) (lf 945863680263340100) (lf 7305658333200028598407)) (node (lf 1026915284114751620) (lf 819749694678155308) (lf 8560172056890246201400) (lf 1026915284114751620)) (node (lf 13356277897) (lf 7895981168451274506268) (lf 13356277897) (lf 13356277897)) (node (lf 1990819) (lf 8265105231896812109908) (lf 1990819) (lf 1990819))) (node (node (lf 11745222791) (lf 3375385) (lf 1098999263142838335) (lf 11745222791)) (node (lf 95119232770189) (lf 14362894422) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353743) (lf 9150422824656682041388) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040960235) (lf 945860934235734024) (lf 16040960235) (lf 16040960235))) (node (node (lf 5838675991) (lf 3178833) (lf 8117306059743079727116) (lf 5838675991)) (node (lf 16443138213) (lf 7600833256674315042832) (lf 16443138213) (lf 16443138213)) (node (lf 9003002017000365523092) (lf 131953073193006) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464107210014928) (lf 990873288258060308) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10537312397) (lf 3416479) (lf 8560036937906308562980) (lf 10537312397)) (node (lf 16980123835) (lf 8043483061248158040088) (lf 16980123835) (lf 16980123835)) (node (lf 12839492374438441861204) (lf 138551351017536) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 66528440393833) (lf 1062954526560845862) (lf 66528440393833) (lf 66528440393833)))))) (node (node (node (node (node (lf 155653) (lf 13872496543863466164280) (lf 860288695306485802) (lf 155653)) (node (lf 270363) (lf 3383707) (lf 7231889378995314442276) (lf 270363)) (node (lf 16980074653) (lf 6715389545532692463640) (lf 16980074653) (lf 16980074653)) (node (lf 139103053766869) (lf 8855392024062220468288) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 84122371432583) (lf 2056439) (lf 1044942872669577284) (lf 84122371432583)) (node (lf 56628540203047) (lf 11544059948) (lf 9002956965054864048184) (lf 56628540203047)) (node (lf 15637995657) (lf 9297933718055750565916) (lf 15637995657) (lf 15637995657)) (node (lf 7852597349) (lf 9298140914424935563348) (lf 7852597349) (lf 7852597349))) (node (node (lf 1140973581) (lf 3375389) (lf 1099005865245966440) (lf 1140973581)) (node (lf 11611185293) (lf 15033983072) (lf 11611185293) (lf 11611185293)) (node (lf 16174948497) (lf 7896071249239915102252) (lf 16174948497) (lf 16174948497)) (node (lf 16040943787) (lf 1004423672310235144) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282175639) (lf 3162451) (lf 8560036924712169029644) (lf 12282175639)) (node (lf 12416491669) (lf 9150359758868735950864) (lf 12416491669) (lf 12416491669)) (node (lf 12617996332616565440534) (lf 8043735274921919152174) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153054011597586640) (lf 1062930883168428052) (lf 1153054011597586640) (lf 1153054011597586640)))) (node (node (node (lf 1204363) (lf 8389615707) (lf 860288695843356722) (lf 1204363)) (node (lf 1269911) (lf 10939924496) (lf 7748515306650433257508) (lf 1269911)) (node (lf 516143) (lf 7822203197156533583896) (lf 516143) (lf 516143)) (node (lf 778319) (lf 119860592590926) (lf 778319) (lf 778319))) (node (node (lf 80396297311661228071944203) (lf 8658034801) (lf 1004423676470984774) (lf 80396297311661228071944203)) (node (lf 3825524745) (lf 878301994572759086) (lf 8707854102468317904964) (lf 3825524745)) (node (lf 12175328519692063694914) (lf 116558702215196) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443547845) (lf 9298240000213807661152) (lf 16443547845) (lf 16443547845))) (node (node (lf 936836693155233932) (lf 3260715) (lf 8117233999950018412552) (lf 936836693155233932)) (node (lf 1071961176664227982) (lf 1008922871206674467) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410819158163) (lf 8855364991469339918380) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104396091627) (lf 1004393985764278284) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10330428896601853558792) (lf 3539291) (lf 9003001976861882023948) (lf 10330428896601853558792)) (node (lf 135802102669479) (lf 7822257235954015617040) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761433) (lf 9298239972726016966702) (lf 1761433) (lf 1761433)) (node (lf 16846315699) (lf 891802892548751396) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 9463472261) (lf 68727732019293) (lf 1098983324385181746) (lf 9463472261)) (node (lf 4362346521) (lf 10200834072) (lf 9003074047650059616292) (lf 4362346521)) (node (lf 1630403) (lf 113259898847256) (lf 1630403) (lf 1630403)) (node (lf 15101304993) (lf 123159932829786) (lf 15101304993) (lf 15101304993))) (node (node (lf 9887652997285959254020) (lf 9482761497348356702400) (lf 1044946171204460618) (lf 9887652997285959254020)) (node (lf 58827831894059) (lf 1008906383028650038) (lf 9003056058540317540434) (lf 58827831894059)) (node (lf 44535523106831) (lf 9298275991627431346204) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911047) (lf 129755190755423) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161240211) (lf 3506491) (lf 8560036922513145774088) (lf 14161240211)) (node (lf 7583670289) (lf 5756068777307456864272) (lf 7583670289) (lf 7583670289)) (node (lf 46734814781461) (lf 9298167914032467279916) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449927727) (lf 1044957718492545036) (lf 7449927727) (lf 7449927727))) (node (node (lf 6107127819) (lf 3424615) (lf 9002776801278559600660) (lf 6107127819)) (node (lf 4362543129) (lf 136349106503696) (lf 4362543129) (lf 4362543129)) (node (lf 50033349713947) (lf 8043744286519220420662) (lf 50033349713947) (lf 50033349713947)) (node (lf 16443662549) (lf 1062939679261450276) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4764917767) (lf 16980484317) (lf 1062954527768805432) (lf 4764917767)) (node (lf 1335331) (lf 954870333855924252) (lf 9003056034351061729318) (lf 1335331)) (node (lf 12027664488512300269574) (lf 9298140881439586730008) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1990885) (lf 8043744299713359953998) (lf 1990885) (lf 1990885))) (node (node (lf 3154239499) (lf 3195149) (lf 1044950569250971730) (lf 3154239499)) (node (lf 3020251149) (lf 954868679756505152) (lf 3020251149) (lf 3020251149)) (node (lf 62127843434513) (lf 7822239236948668891180) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712081641) (lf 882810539452432392) (lf 16712081641) (lf 16712081641))) (node (node (lf 86321931657349) (lf 3211591) (lf 8117504215927661133832) (lf 86321931657349)) (node (lf 16308986035) (lf 85771570872336) (lf 16308986035) (lf 16308986035)) (node (lf 134704470319253) (lf 7822284274044454305838) (lf 134704470319253) (lf 134704470319253)) (node (lf 7584194665) (lf 828743701672427540) (lf 7584194665) (lf 7584194665))) (node (node (lf 10477894764999764770828) (lf 3252619) (lf 8560235087493820203028) (lf 10477894764999764770828)) (node (lf 67623924883483) (lf 9298122862643030704144) (lf 67623924883483) (lf 67623924883483)) (node (lf 1810525) (lf 138550948364346) (lf 1810525) (lf 1810525)) (node (lf 16712130803) (lf 1004411579695415334) (lf 16712130803) (lf 16712130803))))) (node (node (node (node (lf 155655) (lf 16712130793) (lf 1004410480452206634) (lf 155655)) (node (lf 516123) (lf 3539327) (lf 8707628904894762926116) (lf 516123)) (node (lf 12953428125) (lf 7600833261072361553944) (lf 12953428125) (lf 12953428125)) (node (lf 139103322218653) (lf 8265105220901695832128) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 10268778629) (lf 2023663) (lf 1062972120760156228) (lf 10268778629)) (node (lf 819750800901554310) (lf 954857689941966892) (lf 9003074058645175894072) (lf 819750800901554310)) (node (lf 1908933) (lf 7822203199355556839452) (lf 1908933) (lf 1908933)) (node (lf 7315693637) (lf 9150666041026793046100) (lf 7315693637) (lf 7315693637))) (node (node (lf 5435957261) (lf 3522845) (lf 1099008059235991647) (lf 5435957261)) (node (lf 1062944631225090188) (lf 16644333688) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 50033618231379) (lf 9150449846254446313516) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224444023324234301610) (lf 1062954524547579912) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282159239) (lf 3342675) (lf 8707628891700623392780) (lf 12282159239)) (node (lf 2007205) (lf 95667175669776) (lf 2007205) (lf 2007205)) (node (lf 16577650899) (lf 9298113871936450363438) (lf 16577650899) (lf 16577650899)) (node (lf 7852679219) (lf 860278799299035172) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1597587) (lf 16980599027) (lf 891817741525762098) (lf 1597587)) (node (lf 1237135) (lf 1008895936393117712) (lf 9002893903664964468772) (lf 1237135)) (node (lf 1564847) (lf 9150368770466037219352) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 138552290541646) (lf 1827023) (lf 1827023))) (node (node (lf 13624254603) (lf 8657969217) (lf 1062958376529264710) (lf 13624254603)) (node (lf 303113) (lf 963877534318641198) (lf 9003074065242245660740) (lf 303113)) (node (lf 99740291233317385788735498) (lf 131951865233436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892455) (lf 122606552866852) (lf 1892455) (lf 1892455))) (node (node (lf 3422724115) (lf 3162419) (lf 6567779555349635563528) (lf 3422724115)) (node (lf 3154485265) (lf 981902379597906006) (lf 3154485265) (lf 3154485265)) (node (lf 133605092909203) (lf 8043735273822407524396) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104396091565) (lf 882810539720867852) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12416393367) (lf 3375457) (lf 7231862348601457147924) (lf 12416393367)) (node (lf 7010591510958326464662) (lf 7822284257551779889168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040033) (lf 7896071254737473241142) (lf 2040033) (lf 2040033)) (node (lf 68727597867123) (lf 1004413778584485924) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 10000375941) (lf 114852675792889672658419804) (lf 882806688410271800) (lf 10000375941)) (node (lf 6510092321) (lf 981891931351760920) (lf 6789203551122010554406) (lf 6510092321)) (node (lf 1459221260487139394) (lf 123155503644696) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 843877) (lf 131956428636256) (lf 843877) (lf 843877))) (node (node (lf 95117487743109) (lf 3219847) (lf 1062972121162809418) (lf 95117487743109)) (node (lf 102816082665643) (lf 1135014320695902262) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532717255) (lf 7600842279266732589100) (lf 131405532717255) (lf 131405532717255)) (node (lf 15503777959) (lf 860268901815189512) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944596496403) (lf 3408193) (lf 8117333079141820743688) (lf 15944596496403)) (node (lf 7583834129) (lf 7084234350616960499728) (lf 7583834129) (lf 7583834129)) (node (lf 64327672045589) (lf 6863008546213539004462) (lf 64327672045589) (lf 64327672045589)) (node (lf 16175194319) (lf 1099000914021089292) (lf 16175194319) (lf 16175194319))) (node (node (lf 12550643867) (lf 3178861) (lf 8560117993903508357140) (lf 12550643867)) (node (lf 12953526455) (lf 8043708236831480463376) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439179) (lf 105565599039546) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980549861) (lf 1099000915631702052) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11208302727) (lf 1007735) (lf 1099000916973879352) (lf 11208302727)) (node (lf 417827) (lf 1080971123422527516) (lf 8707800044979138199594) (lf 417827)) (node (lf 15503843527) (lf 6420241642551826022428) (lf 15503843527) (lf 15503843527)) (node (lf 1990887) (lf 8265123242996786741326) (lf 1990887) (lf 1990887))) (node (node (lf 5301985295) (lf 3326221) (lf 1098993765584617535) (lf 5301985295)) (node (lf 59926403964941) (lf 1135012667535679552) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513271052884099088) (lf 9150404810258172526636) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7315742795) (lf 891787499385962504) (lf 7315742795) (lf 7315742795))) (node (node (lf 14295441557) (lf 3342663) (lf 9002956938666584981512) (lf 14295441557)) (node (lf 12416606373) (lf 9150287701274697891856) (lf 12416606373) (lf 12416606373)) (node (lf 16443416773) (lf 8855301942174068244526) (lf 16443416773) (lf 16443416773)) (node (lf 7584161873) (lf 891794096455729172) (lf 7584161873) (lf 7584161873))) (node (node (lf 10478164980977407000588) (lf 3449251) (lf 8707908119275567382548) (lf 10478164980977407000588)) (node (lf 12550824107) (lf 9150593946049359642640) (lf 12550824107) (lf 12550824107)) (node (lf 68725718605909) (lf 113262583201856) (lf 68725718605909) (lf 68725718605909)) (node (lf 16577880279) (lf 1004417077253636134) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 1138821) (lf 16712114409) (lf 1004418177033715754) (lf 1138821)) (node (lf 778263) (lf 1597475) (lf 7231952429390097743908) (lf 778263)) (node (lf 2072749) (lf 8855211858086892765208) (lf 2072749) (lf 2072749)) (node (lf 9298167940976811344028) (lf 8855446067257749012544) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 1006739467) (lf 1958079) (lf 909835982755938374) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 1080958476085461027) (lf 8117504248913009967172) (lf 8486322024707295297670)) (node (lf 1712265) (lf 9297942725255005323292) (lf 1712265) (lf 1712265)) (node (lf 6778560549) (lf 9150566962934502342742) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697059469) (lf 3490079) (lf 8117197971152999383048) (lf 114908697059469)) (node (lf 7449468943) (lf 16913031292) (lf 7449468943) (lf 7449468943)) (node (lf 102158438020456222141603906) (lf 117659287601196) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727060930661) (lf 1098953083654496264) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1253401) (lf 3408215) (lf 8560117989505461846028) (lf 1253401)) (node (lf 1499191) (lf 8855220860888101011472) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 9298122879135705120814) (lf 135804116164807) (lf 135804116164807)) (node (lf 7718199347) (lf 860285396368900132) (lf 7718199347) (lf 7718199347)))) (node (node (node (lf 1409359877) (lf 16846315739) (lf 1004417078058942514) (lf 1409359877)) (node (lf 1826959) (lf 774702701744513048) (lf 9002947946860493013028) (lf 1826959)) (node (lf 17248559289) (lf 9150404799263056248856) (lf 17248559289) (lf 17248559289)) (node (lf 70925010313249) (lf 131955623329876) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 13624369291) (lf 17249050849) (lf 1099000917913403462) (lf 13624369291)) (node (lf 7046733833) (lf 1008913530592428078) (lf 9003002008747719229510) (lf 7046733833)) (node (lf 981897982089117834) (lf 8265069172313467502620) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7047274535) (lf 107764958093380) (lf 7047274535) (lf 7047274535))) (node (node (lf 82814444134824463330082835) (lf 3359031) (lf 8117306057544056471560) (lf 82814444134824463330082835)) (node (lf 4362461201) (lf 1008926176385433690) (lf 4362461201) (lf 4362461201)) (node (lf 8929188018558074372242) (lf 9298113870836938735660) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135039063399415980) (lf 1004411577950584844) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10268876937) (lf 3490145) (lf 8707601874500905631764) (lf 10268876937)) (node (lf 9076653868811560468630) (lf 9150449830861283524624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867253227672) (lf 113261912113206) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 66528306045013) (lf 1004418176631062564) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 13221666949) (lf 139105067245805) (lf 1004413779926663224) (lf 13221666949)) (node (lf 15100813469) (lf 878296495806578716) (lf 8707691956389057855526) (lf 15100813469)) (node (lf 11953940565910645915652) (lf 7896134288639582126104) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 942183) (lf 138554572243056) (lf 942183) (lf 942183))) (node (node (lf 702640716170477700) (lf 3293443) (lf 1004418179583852624) (lf 702640716170477700)) (node (lf 129205167055019) (lf 981891933633462330) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092566125297862) (lf 8264925065921484406828) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121098345) (lf 738665112055087112) (lf 8121098345) (lf 8121098345))) (node (node (lf 46730922074117) (lf 3547567) (lf 7674674271766769500168) (lf 46730922074117)) (node (lf 63225610002451) (lf 8043465042451602014224) (lf 63225610002451) (lf 63225610002451)) (node (lf 14832804051) (lf 8855256906177794457646) (lf 14832804051) (lf 14832804051)) (node (lf 16040911055) (lf 860278798225293332) (lf 16040911055) (lf 16040911055))) (node (node (lf 14698111115) (lf 3342701) (lf 8117450179329202356244) (lf 14698111115)) (node (lf 136902151184567) (lf 7896161305839299887120) (lf 136902151184567) (lf 136902151184567)) (node (lf 138003542139035) (lf 9150449853951027707962) (lf 138003542139035) (lf 138003542139035)) (node (lf 2023543) (lf 1004400584578973734) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208417415) (lf 974943) (lf 909834883244310596) (lf 11208417415)) (node (lf 1466531) (lf 878297596391964716) (lf 8707908135768241799218) (lf 1466531)) (node (lf 8486466157489704943750) (lf 94568469331996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925315) (lf 9298167932724164952142) (lf 1925315) (lf 1925315))) (node (node (lf 13892722831) (lf 3277077) (lf 1044957723861254236) (lf 13892722831)) (node (lf 59926403915789) (lf 14228414548) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206735) (lf 7822257251347178405932) (lf 15101206735) (lf 15101206735)) (node (lf 8255266891) (lf 1004413776705437704) (lf 8255266891) (lf 8255266891))) (node (node (lf 1677910035) (lf 3342667) (lf 6272631652368769122316) (lf 1677910035)) (node (lf 1466517) (lf 6862963493724590800912) (lf 1466517) (lf 1466517)) (node (lf 121510330671253) (lf 116559910174766) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419347177) (lf 1004417076045676564) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 121506840682645) (lf 3219847) (lf 7231871364596804927524) (lf 121506840682645)) (node (lf 1581243) (lf 6420169582758764707864) (lf 1581243) (lf 1581243)) (node (lf 53332555767837) (lf 123158187999296) (lf 53332555767837) (lf 53332555767837)) (node (lf 16577650871) (lf 1004423674323501094) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1138823) (lf 17249018041) (lf 1044957720505810986) (lf 1138823)) (node (lf 1319063) (lf 878296495001272336) (lf 8117396144929766834212) (lf 1319063)) (node (lf 1564735) (lf 6862972505321892069400) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 9298239982621621616704) (lf 1826911) (lf 1826911))) (node (node (lf 5033287691) (lf 8658067577) (lf 945864779774967878) (lf 5033287691)) (node (lf 7046750245) (lf 1116987276527599660) (lf 8117513256112264724548) (lf 7046750245)) (node (lf 1663051) (lf 9297978754052024352796) (lf 1663051) (lf 1663051)) (node (lf 15638241445) (lf 9150593986731289870426) (lf 15638241445) (lf 15638241445))) (node (node (lf 114909770817673) (lf 3260709) (lf 6789068426640514777096) (lf 114909770817673)) (node (lf 131403384938639) (lf 1008919577168183374) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438020456222074355730) (lf 136350985551916) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13429734148749317144620) (lf 860277698176778252) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 31337759285257) (lf 3359067) (lf 8117504218126684389388) (lf 31337759285257)) (node (lf 101717107957927) (lf 100065222246416) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843415) (lf 8855446057362144362542) (lf 1843415) (lf 1843415)) (node (lf 16443662515) (lf 882810541331480612) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630618117) (lf 16846119099) (lf 1044940128856637490) (lf 4630618117)) (node (lf 2214830097) (lf 783715955561054232) (lf 8707854084876131860516) (lf 2214830097)) (node (lf 581699) (lf 8265006119719660945432) (lf 581699) (lf 581699)) (node (lf 106390194929471084095471648) (lf 123159664394326) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 24740957921293) (lf 17249018049) (lf 1004418179181199434) (lf 24740957921293)) (node (lf 7046897673) (lf 878307492667850806) (lf 9003002010946742485066) (lf 7046897673)) (node (lf 1695823) (lf 9298122869240100470812) (lf 1695823) (lf 1695823)) (node (lf 16040927463) (lf 122610311200831) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161191059) (lf 3522871) (lf 6567788562548890320904) (lf 14161191059)) (node (lf 368657) (lf 1080987066810892384) (lf 368657) (lf 368657)) (node (lf 51132995625029) (lf 9298122878036193493036) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584211047) (lf 1004418175020449804) (lf 7584211047) (lf 7584211047))) (node (node (lf 6789122479188201341064) (lf 3195235) (lf 7748380189865518874644) (lf 6789122479188201341064)) (node (lf 66524816023607) (lf 117657408552976) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398278171) (lf 136351656640566) (lf 51133398278171) (lf 51133398278171)) (node (lf 13724936103172250566740) (lf 1044940127917113380) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 2617319431) (lf 17249050861) (lf 1004423675531460664) (lf 2617319431)) (node (lf 12953329809) (lf 878304192388087836) (lf 9002893904764476096550) (lf 12953329809)) (node (lf 56630687948871) (lf 8043744270026546003992) (lf 56630687948871) (lf 56630687948871)) (node (lf 942115) (lf 8265096221399022469198) (lf 942115) (lf 942115))) (node (node (lf 774704907479523460) (lf 3293449) (lf 1098992666072973375) (lf 774704907479523460)) (node (lf 8633913990596238000266) (lf 12885426211) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092016033906830) (lf 6863008545114027376684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712016103) (lf 860280996443275272) (lf 16712016103) (lf 16712016103))) (node (node (lf 10182981046450943836164) (lf 3260741) (lf 7748515291257270468616) (lf 10182981046450943836164)) (node (lf 11289920815357025861650) (lf 9297843639466133225488) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134705007206611) (lf 8264979110216524578862) (lf 134705007206611) (lf 134705007206611)) (node (lf 1974385) (lf 860285395295158292) (lf 1974385) (lf 1974385))) (node (node (lf 51129237069845) (lf 3482023) (lf 7748542319452104507412) (lf 51129237069845)) (node (lf 1116998273120780440) (lf 9150539902853831098384) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8191345281055680184474) (lf 117660227125306) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8121147447) (lf 1004403883113906214) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1122313) (lf 2105591) (lf 1004418178778546244) (lf 1122313)) (node (lf 1368103) (lf 878301994438541356) (lf 8707746009480191049784) (lf 1368103)) (node (lf 1712327) (lf 8043555121041219354652) (lf 1712327) (lf 1712327)) (node (lf 1597603) (lf 9150548947436481200212) (lf 1597603) (lf 1597603))) (node (node (lf 13892706439) (lf 3408153) (lf 1099000919389798492) (lf 13892706439)) (node (lf 130303739125925) (lf 14631067738) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573265) (lf 9297996777246626889772) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846266603) (lf 945830694914506760) (lf 16846266603) (lf 16846266603))) (node (node (lf 5838659603) (lf 3211601) (lf 8560027917512914272268) (lf 5838659603)) (node (lf 16443138197) (lf 7822194185559232315408) (lf 16443138197) (lf 16443138197)) (node (lf 1761367) (lf 136351119769646) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837160) (lf 1004423673115541524) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 121506572181645) (lf 3441021) (lf 8707610890496253411364) (lf 121506572181645)) (node (lf 1532077) (lf 8264843990133075312664) (lf 1532077) (lf 1532077)) (node (lf 12839366271999406669852) (lf 7822347334334842257472) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926621122665) (lf 1062972118746890278) (lf 70926621122665) (lf 70926621122665)))))) (node (node (node (node (node (lf 286725) (lf 13872528070710259417144) (lf 1004403883382341674) (lf 286725)) (node (lf 270359) (lf 3408255) (lf 7674611236765148987428) (lf 270359)) (node (lf 1581229) (lf 6862963498122637312024) (lf 1581229) (lf 1581229)) (node (lf 121510733455517) (lf 9150539929242110165056) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 9731907719) (lf 2056431) (lf 1044957722250641476) (lf 9731907719)) (node (lf 56628540137479) (lf 13087637548) (lf 9003002001051137835064) (lf 56628540137479)) (node (lf 1712325) (lf 6715398554930970476572) (lf 1712325) (lf 1712325)) (node (lf 7047258181) (lf 8855446078252865290324) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361898505) (lf 3391773) (lf 1099005860212703327) (lf 44531361898505)) (node (lf 15906218149) (lf 16107462768) (lf 15906218149) (lf 15906218149)) (node (lf 132506252353681) (lf 8043645201829859950636) (lf 132506252353681) (lf 132506252353681)) (node (lf 16846250187) (lf 1044940126038065160) (lf 16846250187) (lf 16846250187))) (node (node (lf 14429659287) (lf 3195219) (lf 8707610877302113878028) (lf 14429659287)) (node (lf 16443187365) (lf 9297933711458680799248) (lf 16443187365) (lf 16443187365)) (node (lf 12618104422856248672278) (lf 8265096203806836424750) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1990771) (lf 1062972117538930708) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1335435) (lf 8389615675) (lf 1004403883919212594) (lf 1335435)) (node (lf 1269903) (lf 13087408144) (lf 8117450188125295378468) (lf 1269903)) (node (lf 1581247) (lf 7895990173451506008088) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 123159127523406) (lf 1843423) (lf 1843423))) (node (node (lf 9597722763) (lf 8658034785) (lf 1044943978019749958) (lf 9597722763)) (node (lf 7046897703) (lf 878304193596047406) (lf 9003002007648207601732) (lf 7046897703)) (node (lf 12175256455500754599946) (lf 117658213859356) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443547813) (lf 9298276029010826690656) (lf 16443547813) (lf 16443547813))) (node (node (lf 936836693155233928) (lf 3326251) (lf 9002677715489687502856) (lf 936836693155233928)) (node (lf 8781505959233624260750) (lf 1008922875703066708) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133604958691475) (lf 9150512896649229615148) (lf 133604958691475) (lf 133604958691475)) (node (lf 132507057873069) (lf 1004400582834143244) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10330428900450345598984) (lf 3244381) (lf 8707908114877520871436) (lf 10330428900450345598984)) (node (lf 135802102669463) (lf 8855274904083629555728) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843413) (lf 102266795671606) (lf 1843413) (lf 1843413)) (node (lf 16309182643) (lf 1004411579561197604) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 10000343173) (lf 70926889558125) (lf 1098976173398679602) (lf 10000343173)) (node (lf 6509830169) (lf 10939990040) (lf 6789167522324991524902) (lf 6509830169)) (node (lf 1663171) (lf 116558433779736) (lf 1663171) (lf 1663171)) (node (lf 17248821457) (lf 131956025983066) (lf 17248821457) (lf 17248821457))) (node (node (lf 86321394720907) (lf 3162371) (lf 1044957722653294666) (lf 86321394720907)) (node (lf 90068884532267570048622626) (lf 1008913531129298998) (lf 9003056064037875679324) (lf 90068884532267570048622626)) (node (lf 61028197556295) (lf 6715398563727063498796) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911015) (lf 860264503768612872) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161436819) (lf 3522875) (lf 8707610875103090622472) (lf 14161436819)) (node (lf 532497) (lf 6346364587667236257808) (lf 532497) (lf 532497)) (node (lf 64327135158293) (lf 9150666019036560490540) (lf 64327135158293) (lf 64327135158293)) (node (lf 7449731119) (lf 1062926485121916940) (lf 7449731119) (lf 7449731119))) (node (node (lf 6107389979) (lf 3506535) (lf 7231952420594004721684) (lf 6107389979)) (node (lf 8120705081) (lf 138548129792016) (lf 8120705081) (lf 8120705081)) (node (lf 104576584825608357357961242) (lf 8265123229802647207990) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980582645) (lf 1062972118612672548) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4765048839) (lf 9445872513900345131228) (lf 1062950674377728056) (lf 4765048839)) (node (lf 303139) (lf 963877533110681628) (lf 8117396148228301717546) (lf 303139)) (node (lf 12027736546106338197510) (lf 8855446045267516456984) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876163) (lf 8265105228598277226574) (lf 1876163) (lf 1876163))) (node (node (lf 5301723147) (lf 3244301) (lf 1044957723190165586) (lf 5301723147)) (node (lf 7315234859) (lf 1080969474624847936) (lf 7315234859) (lf 7315234859)) (node (lf 62128917192721) (lf 7896026213243641315372) (lf 62128917192721) (lf 62128917192721)) (node (lf 1117024664621465828) (lf 882780300131205128) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10537345173) (lf 3227975) (lf 8560226073697495678984) (lf 10537345173)) (node (lf 133602945163411) (lf 7822122127965194256400) (lf 133602945163411) (lf 133602945163411)) (node (lf 14832804037) (lf 7896071250339426730030) (lf 14832804037) (lf 14832804037)) (node (lf 70926084186193) (lf 1004403881905946644) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 85837127537679366701088780) (lf 3375481) (lf 9002956945263654748180) (lf 85837127537679366701088780)) (node (lf 11584834533905444192282) (lf 8265123208911926280208) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332555817045) (lf 9298122885732774887482) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712130791) (lf 909832139229970470) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 155659) (lf 136905775456441) (lf 1004411579963850794) (lf 155659)) (node (lf 778267) (lf 107212047671312) (lf 9002776810074652622884) (lf 778267)) (node (lf 16980123821) (lf 7822194189957278826520) (lf 16980123821) (lf 16980123821)) (node (lf 139103053717661) (lf 8855401031261475225664) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 10268844169) (lf 2023647) (lf 1098986074036666436) (lf 10268844169)) (node (lf 1035927981531652258) (lf 954870334929666092) (lf 9002902928456405270596) (lf 1035927981531652258)) (node (lf 1613961) (lf 7895990175650529263644) (lf 1613961) (lf 1613961)) (node (lf 7315693605) (lf 9298239993616737894484) (lf 7315693605) (lf 7315693605))) (node (node (lf 44532435656713) (lf 3359007) (lf 1099008066416705644) (lf 44532435656713)) (node (lf 1433647) (lf 16643981379) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 9298023798844391161900) (lf 63228026216531) (lf 63228026216531)) (node (lf 1941613) (lf 1062924286098661384) (lf 1941613) (lf 1941613))) (node (node (lf 14429642887) (lf 3391829) (lf 9002776796880513089548) (lf 14429642887)) (node (lf 2007189) (lf 7822203192758487072784) (lf 2007189) (lf 2007189)) (node (lf 14430134423) (lf 8043744282121173909550) (lf 14430134423) (lf 14430134423)) (node (lf 7986896979) (lf 1004393987374891044) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 7158066364012550996100) (lf 16980599019) (lf 1004411580500721714) (lf 7158066364012550996100)) (node (lf 1564823) (lf 1080953530431176720) (lf 8117504231320823922724) (lf 1564823)) (node (lf 1581121) (lf 9297942723055982067736) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 117661971955796) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 8657838145) (lf 1062958370959122502) (lf 11476787339)) (node (lf 860197) (lf 981891932828155950) (lf 9002947965552190685254) (lf 860197)) (node (lf 129207314800843) (lf 136349911810076) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449944167) (lf 105014367084580) (lf 7449944167) (lf 7449944167))) (node (node (lf 5570207763) (lf 3277107) (lf 6789140484234552836104) (lf 5570207763)) (node (lf 532527) (lf 1008923977362178134) (lf 532527) (lf 532527)) (node (lf 133605361344659) (lf 8265096202707324796972) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135039063399416036) (lf 882782499154460684) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 88520954912905) (lf 3408225) (lf 7674584206371291693076) (lf 88520954912905)) (node (lf 9076653869361651925158) (lf 7896071233846752313360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843353) (lf 8265006136212335362102) (lf 1843353) (lf 1843353)) (node (lf 66528306159701) (lf 1004417077119418404) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 11074117765) (lf 14020102025499227619420) (lf 1004410481391730744) (lf 11074117765)) (node (lf 10805813401) (lf 1008895936929988632) (lf 7231952430489609371686) (lf 10805813401)) (node (lf 1459212463387459588) (lf 131951596797976) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 876645) (lf 136354475212896) (lf 876645) (lf 876645))) (node (node (lf 95118293082253) (lf 3227907) (lf 1098989367538212938) (lf 95118293082253)) (node (lf 96218878664843) (lf 12483584058) (lf 96218878664843) (lf 96218878664843)) (node (lf 113813078204559) (lf 7822203208151649861676) (lf 113813078204559) (lf 113813078204559)) (node (lf 1908841) (lf 666607518017028104) (lf 1908841) (lf 1908841))) (node (node (lf 46730922074131) (lf 3440961) (lf 8707628889501600137224) (lf 46730922074131)) (node (lf 1466419) (lf 83572547584016) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 100067235512366) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194287) (lf 860277698713649172) (lf 16175194287) (lf 16175194287))) (node (node (lf 14698127515) (lf 3195245) (lf 8707691946493453205524) (lf 14698127515)) (node (lf 12416639129) (lf 8265069165716397735952) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439131) (lf 7822284280641524072506) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980549845) (lf 860280998456541222) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13355786375) (lf 1007727) (lf 891820484734795844) (lf 13355786375)) (node (lf 1351843) (lf 1116999920441557020) (lf 8707908131370195288106) (lf 1351843)) (node (lf 13893165191) (lf 6715389547731715719196) (lf 13893165191) (lf 13893165191)) (node (lf 1892547) (lf 8855419053356566134862) (lf 1892547) (lf 1892547))) (node (node (lf 9731956875) (lf 3424531) (lf 1098993765584724050) (lf 9731956875)) (node (lf 3020201997) (lf 13825761358) (lf 3020201997) (lf 3020201997)) (node (lf 12396716473473078771728) (lf 9297978762848117375020) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7315742763) (lf 1004411577682149384) (lf 7315742763) (lf 7315742763))) (node (node (lf 14295474325) (lf 3162443) (lf 9003001974662858768392) (lf 14295474325)) (node (lf 12416606357) (lf 9297861653864642740240) (lf 12416606357) (lf 12416606357)) (node (lf 14295802005) (lf 9150449847353957941294) (lf 14295802005) (lf 14295802005)) (node (lf 111225898279995991999184976) (lf 1004411578487455764) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10478164982626875768844) (lf 3506553) (lf 9003056024455457079316) (lf 10478164982626875768844)) (node (lf 12550758555) (lf 9150666003643397701648) (lf 12550758555) (lf 12550758555)) (node (lf 51133398294557) (lf 116561118134336) (lf 51133398294557) (lf 51133398294557)) (node (lf 16577880247) (lf 945860936248999974) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1204357) (lf 16712114361) (lf 1004423674591936554) (lf 1204357)) (node (lf 778255) (lf 123156241842243) (lf 7305739405685070168100) (lf 778255)) (node (lf 2072733) (lf 9150359763266782461976) (lf 2072733) (lf 2072733)) (node (lf 1135030266232520860) (lf 9150593972437638709312) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 2885787659) (lf 1827007) (lf 1004413780866187334) (lf 2885787659)) (node (lf 319525) (lf 1080958479508570156) (lf 8560226106682844512324) (lf 319525)) (node (lf 15638077577) (lf 100066027552796) (lf 15638077577) (lf 15638077577)) (node (lf 15906709733) (lf 9298140915524447191126) (lf 15906709733) (lf 15906709733))) (node (node (lf 88520417976457) (lf 3522847) (lf 8707493781512778776584) (lf 88520417976457)) (node (lf 91277957943849737030778894) (lf 954876376337989667) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102157552558725185994768402) (lf 119858310889516) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727060930605) (lf 1099000913752653832) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13745439023113) (lf 3424599) (lf 8707691942095406694412) (lf 13745439023113)) (node (lf 31339772796967) (lf 9150368766067990708240) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 8265123225404600696878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896691) (lf 1004400584444756004) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630585349) (lf 16846315707) (lf 945860937054306354) (lf 4630585349)) (node (lf 8191210140627507527822) (lf 774708756306296856) (lf 8117513238520078680100) (lf 8191210140627507527822)) (node (lf 1153027620231119008) (lf 7084387477402337886232) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12987084341976450695248) (lf 136353669906516) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 13624500363) (lf 17249050817) (lf 936859785985917002) (lf 13624500363)) (node (lf 466953) (lf 1080971124630487086) (lf 9002947967751213940810) (lf 466953)) (node (lf 1053955576127045770) (lf 8043735265026314502172) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449927751) (lf 122609103093823) (lf 7449927751) (lf 7449927751))) (node (node (lf 10134659219) (lf 3408183) (lf 8560027915313891016712) (lf 10134659219)) (node (lf 7583834159) (lf 1080983770423492698) (lf 7583834159) (lf 7583834159)) (node (lf 8929206032956583854226) (lf 8265105209906579554348) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135037413930598572) (lf 909804096918732812) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12416393365) (lf 3514795) (lf 9002749779680795328532) (lf 12416393365)) (node (lf 1515577) (lf 9298023783451228373008) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 117659958689846) (lf 1794139) (lf 1794139)) (node (lf 112434676557187077582389332) (lf 990896932388569124) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 13221798021) (lf 139105067180253) (lf 936849883938816056) (lf 13221798021)) (node (lf 10805780625) (lf 783715955829489692) (lf 9002839861568947552294) (lf 10805780625)) (node (lf 14295801989) (lf 8265069170114444247064) (lf 14295801989) (lf 14295801989)) (node (lf 843811) (lf 138555109113976) (lf 843811) (lf 843811))) (node (node (lf 774698310208405636) (lf 3326211) (lf 990906280049344592) (lf 774698310208405636)) (node (lf 6862972516324592599178) (lf 1008908582051905594) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8191291231262545068174) (lf 8855220876281263800364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13282196226605860044900) (lf 1004392885984198664) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 83418980732527781374738436) (lf 3178821) (lf 8560117987306438590472) (lf 83418980732527781374738436)) (node (lf 63225878437907) (lf 8264825971336519286800) (lf 63225878437907) (lf 63225878437907)) (node (lf 14295916741) (lf 9297978763947629002798) (lf 14295916741) (lf 14295916741)) (node (lf 16040911023) (lf 747678908379611156) (lf 16040911023) (lf 16040911023))) (node (node (lf 14698373275) (lf 3285391) (lf 8560172037099036901396) (lf 14698373275)) (node (lf 12953526425) (lf 8043735258429244735504) (lf 12953526425) (lf 12953526425)) (node (lf 138003407855819) (lf 9298023806540972556346) (lf 138003407855819) (lf 138003407855819)) (node (lf 8121147507) (lf 828753595129593894) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 13355901063) (lf 909407) (lf 1004413780731969604) (lf 13355901063)) (node (lf 10773348923200854310916) (lf 819749693805658147) (lf 7748515317645549535288) (lf 10773348923200854310916)) (node (lf 1630405) (lf 7600833263271384809500) (lf 1630405) (lf 1630405)) (node (lf 1925283) (lf 9150666037728258162766) (lf 1925283) (lf 1925283))) (node (node (lf 11745222795) (lf 3293461) (lf 1062970465587028060) (lf 11745222795)) (node (lf 11068532857727317475340) (lf 14228676692) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16174948559) (lf 8264979109117012951084) (lf 16174948559) (lf 16174948559)) (node (lf 8255266859) (lf 936853734980976648) (lf 8255266859) (lf 8255266859))) (node (node (lf 1677910023) (lf 3359055) (lf 6789140486433576091660) (lf 1677910023)) (node (lf 2007219) (lf 7084324422609508073488) (lf 2007219) (lf 2007219)) (node (lf 134705007206549) (lf 117659421818926) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507057856721) (lf 945837291984273428) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805813389) (lf 3375485) (lf 7674593222366639472676) (lf 10805813389)) (node (lf 12953542829) (lf 7084252369413516525592) (lf 12953542829) (lf 12953542829)) (node (lf 68725987057693) (lf 131954281152576) (lf 68725987057693) (lf 68725987057693)) (node (lf 9150697582724241866934) (lf 1044940128051331110) (lf 9150697582724241866934) (lf 9150697582724241866934))))) (node (node (node (node (lf 1204359) (lf 16712016057) (lf 1062972119015325738) (lf 1204359)) (node (lf 1319055) (lf 878297594512916496) (lf 8560118002699601379364) (lf 1319055)) (node (lf 532543) (lf 7084333434206809341976) (lf 532543) (lf 532543)) (node (lf 794719) (lf 9298276011418640646208) (lf 794719) (lf 794719))) (node (node (lf 2885902347) (lf 8658067569) (lf 1004418178912763974) (lf 2885902347)) (node (lf 466983) (lf 1116999921515298860) (lf 8560235113882099269700) (lf 466983)) (node (lf 58829979639883) (lf 105563585773596) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443613413) (lf 9298167939321234718810) (lf 16443613413) (lf 16443613413))) (node (node (lf 720655664502898824) (lf 3309861) (lf 7231790284410349322248) (lf 720655664502898824)) (node (lf 855780147877691534) (lf 1008919579315667022) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953392339) (lf 138550008840236) (lf 120410953392339) (lf 120410953392339)) (node (lf 13429788193594314407980) (lf 738667311078342668) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 84626873552489231146975240) (lf 3391835) (lf 8707800028486463782924) (lf 84626873552489231146975240)) (node (lf 101717107957911) (lf 8855256889685120040976) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950551) (lf 9150593962542034059310) (lf 16711950551) (lf 16711950551)) (node (lf 16577880275) (lf 882795693293994020) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483200005) (lf 9298289549712696230074) (lf 1044957721042681906) (lf 2483200005)) (node (lf 4362346525) (lf 878297595049787416) (lf 9003001990056021557284) (lf 4362346525)) (node (lf 614467) (lf 8855301930079440338968) (lf 614467) (lf 614467)) (node (lf 12987084341976450596896) (lf 131955757547606) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 80999653353768227677749252) (lf 17248952545) (lf 990902975072010314) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 12215148598) (lf 9002956978249003581520) (lf 1400875)) (node (lf 44535523139655) (lf 8855446047466539712540) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577798375) (lf 120959097626716) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 3359035) (lf 6789149491433807593480) (lf 12013723795)) (node (lf 925741) (lf 1080987068958376032) (lf 925741) (lf 925741)) (node (lf 64327672045651) (lf 9150566939844758159404) (lf 64327672045651) (lf 64327672045651)) (node (lf 7584211023) (lf 990868890211549196) (lf 7584211023) (lf 7584211023))) (node (node (lf 1269787) (lf 3228003) (lf 8560036929110215540756) (lf 1269787)) (node (lf 3825655833) (lf 119856431841296) (lf 3825655833) (lf 3825655833)) (node (lf 67626206978123) (lf 7822347328837284118582) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104933028083) (lf 1044925280483532836) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 4764803079) (lf 139104664527069) (lf 1044936275599548472) (lf 4764803079)) (node (lf 15100813457) (lf 10940022812) (lf 8560226090190170095654) (lf 15100813457)) (node (lf 47834057990151) (lf 8265105198911463276568) (lf 47834057990151) (lf 47834057990151)) (node (lf 106994141370981130044981282) (lf 8855392031758801862734) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171471) (lf 3326217) (lf 1099000918584492112) (lf 1171471)) (node (lf 8633913991695749628042) (lf 12886237248) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 7084369473998944649260) (lf 1712209) (lf 1712209)) (node (lf 136905372803301) (lf 860285394489851912) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10182981046451145187332) (lf 3293509) (lf 8117450172732132589576) (lf 10182981046451145187332)) (node (lf 12550856883) (lf 6346382602065745772560) (lf 12550856883) (lf 12550856883)) (node (lf 121510330785941) (lf 8855274920576303972398) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856946281) (lf 801722103908155412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 51129505521685) (lf 3178869) (lf 7748569341049868779540) (lf 51129505521685)) (node (lf 1531963) (lf 9298113855443775946768) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 123157785346106) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986798679) (lf 882810541465698342) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1140924423) (lf 2105583) (lf 990899676537126980) (lf 1140924423)) (node (lf 3691372583) (lf 878304193461829676) (lf 9002893914660080746552) (lf 3691372583)) (node (lf 14027382921) (lf 8264916049926136627228) (lf 14027382921) (lf 14027382921)) (node (lf 8929278100447367282850) (lf 9298122900026426048596) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13892968591) (lf 3424537) (lf 1062977068226936936) (lf 13892968591)) (node (lf 11611234445) (lf 14631329882) (lf 11611234445) (lf 11611234445)) (node (lf 132505178595473) (lf 105564659515436) (lf 132505178595473) (lf 132505178595473)) (node (lf 15906726091) (lf 1004418174752014344) (lf 15906726091) (lf 15906726091))) (node (node (lf 5838921751) (lf 3244369) (lf 8707601870102859120652) (lf 5838921751)) (node (lf 1515685) (lf 7895981161854204739600) (lf 1515685) (lf 1515685)) (node (lf 65426781003847) (lf 138550143057966) (lf 65426781003847) (lf 65426781003847)) (node (lf 1085498367919587536) (lf 1044916484390510612) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14832345237) (lf 3506557) (lf 9002758795676143108132) (lf 14832345237)) (node (lf 1532061) (lf 8855139800492854706200) (lf 1532061) (lf 1532061)) (node (lf 123709890978005) (lf 8265069192104676802624) (lf 123709890978005) (lf 123709890978005)) (node (lf 66528306077753) (lf 1098983323579875366) (lf 66528306077753) (lf 66528306077753)))))))
set_option maxRecDepth 524288 in
private def p36658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x178631485e08c97189c32553bd888a4fa29ddc6a327794ea622493a8a73709cc9cd467d8cfa4eea989c42b26251c8e1388722863f015418f5417890e048aa0ac74f0f05504e093941180e20a42483c61f0c7626bc4fd89070842070498281eb01be02ec08f540f834650364d888ff93da23fa191c28d05261b1c191540b8a0a4cbaa04c18f01f603cc048540782ba50169c18452a80704bc6d85401927626664db8998927327b449c53ff80e208da9fec74f0ef94fee079850527f3095c09353f78f724fd622993f392be278a92ec12d1b6146ee8dd925ca7e323dc4f153ef8d961b0c41053ed8d4211629f5c7250e5219fa18ec899063a08da9f4c0790d9a11d29f3c0fb01ee00ba229c43b08a54f9600d866701b94f8e33780230521496630f88af0c7546f619e833f176514d62248534a37746ec8de854f24b146ee2a3854323754f8621680f325f54f7e13780492756198406e53dd84de1b0c9b2801305254f6e11f93d9838207a29ebc54725394f560ea80ef046d4f4e4538623279a14344ce899f140a27ec4d689950c76081c2c353d1914e17d49e193cf848226e40f4890d92aa24329e6c1c7105614342e353cb811e4e8612b81bca35b4e8491291ad0a82489a31fc61f0c7d4f263a587490cfd4f1e215818507594f164d889eb93da27aa9e1c61f048217d431d4c3187960f041e38c30a7031b0c37352a78d524e02930d1eb254e15149614db1887601040ad938308a514d63d38534986b36c461a525da38249842a2925ca7833e2c8788545212514d60a38534a77f111c385867ea77b013c18480dca77719bc0118292a77301240368090a76f1bbc04b865f0592270c493c949124d36c61e283bf1b61310611182310379015e02b8458986b30d41dc8c40a76b04f429b53b38036008c04853b1a74e4eaa9d7c01f01214eb631586270b694eae0368292a75318a43158530a74f1b2c363889886b709b41ad53a5849e06f29d1c449027a14d29d0d3a1236214f48d953a18a96151491b539f889214d246ec9ab11b94a6e1e28ae2a51f4a3c94984bf25354e7613886c3051d4e6e38580b705b90c962168324a7330c849cbc7570ea619fa227c43b089d0b2e1358097059510de4618436a72b1a1c2295393821a044488953919c8e39542f48e4ca71f0aec1509184a71b451c1519170a717227c4275389807a1156346845492bf26ac4af48f7935623da9c3c3cb0f714e1621d81e326224cd49c1c96111f3252447c538180ae03729bfd16b22de150c8af537d8cd619b441f52df8d9a4b7a26cc62709fa03d426c537b81e604929bcc8a308614dde21d868d08a14dd60858bc0a653025c99453738d1e1bbc1358097263e0b244918918a4471dac9115371905e22c444c536f888a18b43158474a6db097c13d481b901e206c44c492d93e624b2094cd190e2e3942091c129043e048a9b5c33306922e2a9b4d3690d261a3c9565369a4561a2c9165367828e14e21ccc4230731236e01b84510106236c4ac53658d3a03729b1c03708a14d86222807301fe11d29afc39d25bd4d7634e935b85f64d6602780dca6af02b425a535589ce13845dc5353844208cc09041e78c3e18f40f39351935e4d3e4fd8906905f20bc416867ea69b31d42f58d16a697097413dc0f3024d0376137827a81b3036400a80dc852309c41485349815a12da96fc27125bd4d1e21388bd07aa10da9a2c427086d4d0e0e185c8a5df18b407f92eea68302b425c533f92a226d64db89b4a67b013409b802ea67710a441d874911314ce6079825d023d4cde2dc8e3aa647197c9918720a66b153c096815ca6670f141df8da8a6631ae4033846891b727d446d532f8e9e1e02419c83311314cb64c98a0511f54cae4258720a65300cc08580c2a64f23244ab53258cbe4c8e4e689f313754c86425854d0f754c7e133803b05ea09da98ec6ef05da1c7298dc45126331c8498bc95b13a327944e8531583ee045c06948d391a627843dd53138fea06441d8496f92de27cc4ab41af83c603120d5c1af035608da988c6910082153c22a530f8cf2199422c530d8eea1dc444c530b8a8e4c26097815ca60f1a4c13b53058482086431d890f140a26b247ac9d711e924462e48219133e27ec488530382f61f6c980c1a7100e4bfe48089b713dd4bf610f821d064a22341d952fb8e9e0c9297cc42302f21f741cd92f7900e24d450289e6a22f4bdc17882ef222d4bde88882f322714bd605580d2a5d7203440c88988f0b111c97547238d860e8c03a82928e3f1c8c327871e8eff1dfc43f8784a5e71bb439052eb8e1602dc25b4139871a0dfc8e84007800e00149754137827204dc11b52f18d361a8492052ef8eb21362976c42d06454bae3c6835aa5d306141e781bc939718b426c496b935625aa4b1c9f312dd23264648962863f110c18f492393e6248a4c5c8d313150026004800112cb1acc23348cd919a272a497c8d3125d1ce646689648af31a7435486a325510c7e352857908b1063e216831e8317062c0c7802e8e6b1ce43318734a5cf06340c4802ea5cb060c0c0802ea5c720c40e785dea5c31e0434b8782a5bf01e414952dd927e28144fb518d85e20bbc171918ca5b749141799180a5b31db43b59288a5af1a143ff87b6a5ab2bfc2868afaa5a7220c44092d180e201d411b52cf80a21162966c24d0861) (ReplayFast.packedGroup 6 0x52ae3438450a953243442754a7809a034aa52c2cf25d9528e210893f11c20fa40b9834f076152860e185c6a93f089c2f0542381fe508aa4ec8ed12c1526e181932ea8fb0954a3e549989321e0aa4bc05127d901a60238069005d525623584d4a92701a40485491a7a65062a47c227024d50361208153281a4f0aa22c0ef024911be23784da925f51bc22948d1916a51120bbc8b30e5a4cba0bac17702ea0d6c49788d0839707240e5802ea91b18fca06d40d0351522e062872111da2752a44c7ed1131521e3a384ca8f431e8444c54858f1a2452a41c23d0e8a52062fb88a10c7951fe0e0882707d551f645f864aa8f71c0416c547991821e0a4bcc979138551de31f940d034d51d60c783250ea60b72a39c07d024d51c60e081eb269e26bc31c546f92422582a36c22d037951ae280932ea8d310c4a1481a6a8cf20f42f154658efe518e1858122a8c31cac33f545f819a0324017545d8bc6178428f861a8e8b209c0e084210bee2284120861f135a26bc49f934f13920fac1f481e903d621444279315012e1bbc3c6812d0e3a2734491892d122a0b241ad87e10e8a26faa2dc257023d51660c283b08e7b24b448a835b0fc21cf44df545781e2049aa2ac0f3059a4bb2500c851121b24345005453857e0c32a28c1850765513e04793f8a89b01b4148544b81ea136c3c19449890a049a9ead3d50c79511e3618290a88b0954306864aa887073c2f05441838617c441285c8849f093c0b48202a87f054c0f4543d92062692a1dc951287326d431f543781e64bb2a1ad35103d550ce0799424a863007416e542f838207aaa16c0ad01b550ae281864a91fb4d3c47e542992022542a13c1c3104a14342e354258e9e4bb2a11c75925d950864c5895ca83f20942e3541da8324f5642893d3939226ba9e6c427086d4ede4af890e80d301a40358236a763235448753998d2e1b9a9cac25926894e1610c89c2a6f31d3426d5373803a02429b5c69127ed4d8e3a68782a687228499ac5f728314cae282877ea6531d3c190532187d6251c4dc531b9392214a98ac84f0d162142483c241120d0c76216831ca60f09ac9db53058c3e4c1297ec43b26350c8e1388322a5f31f6c9e952cd885a4e628dec2712761079e12081e691b710ec46d463b914e18ea61ac68b264130c6345932a941b0f0c97c4a0b867646f2504c62927a9281e31093cc940b00dc9ca4459888e1162501cc31186927ee1a5936a93f3107c9bc4455887611524fac2f526e527ce21d936293db01049c249e585da4ca24f0c8c10f012776310934293b7088497e4965887a25924dbc03f260d26ae02293149347010499a42c784d60b1a164c26b059112b621f84ac8c7b187c31e4463887a118a234c43d08d10e6e211839a895310fc2544317884a0c5a13bc26704ed0d76136835c86b309b41ac4955883e4b32218c41f0861114621d8450889b10ec226451988821462232c43d08c9119e21e84668a2b110428a451d8882147228bc4410a2d172631085c88997189426548f192aa23c24a9c95512a5251e4aa8946927b255449e490392aa240a10cc9b7043104d64db8134921726dc4854979936e25e24a4c9b7134524064db890080232524008492192922482476c94911d9237e4a488de9267252449948d593562352475c9ab11d5275e4ee89da937b27b44de48d793da235a4c8c9ed1321265e4f68996939327ec4fc499f93f6267a4c7c9fb131d25064fd8940925327ec49449bf940a26fa470ca0511c12676502899c932728144c94977940a25da49fca05127d24d65028934938f275c4f049a993ae26a24d3c9e5134d25fe4f2897e92e727944b948e793ca239a4bec9f512f924564f98914918f27cc463498593e6261243cca0d10f1271650388789387282c43c49c1941221e24dfca0310f11aee4e486ba937b271435d49bb938e1aea32fc9bf0cbd245e4de865e922b26ec32f49139386197a487c9c10cbd086648a821891e3245c10c48ef92260862470c90f043104d6478813491af23bc09a40a591c20292008c8d70021235646a801091a3234400848cf919e0042465c8cb0021231e4638010a83701542ba93e887cf10841f343e988420fa21f5c42107d5172e31085ca8b8f18842e345838c46160a2c3c6230b0d161631185848b13188c2c444a7887e129a255c43f0955129621f84a48a37110428d54198c3e18ea31bc61f0c6d18e630f8638a7db110c9f65259849a496221bc261086d4eae13893aaa59f110c96740578886015a9dfc273277d4ed622493b4a6bf1b349af537b84ba4dea9abc44726ad4d9e3d39366a683111c9a0531188764c4298fc68f263d4d262239348a66310f4998530f80a24c3a97dc42d25f54bc635492f0a5c718249714321885a0c82193c42d064d137631684dc85af09cc16b42db84e60b6a16cc27305b1176e31485daa7d3110c22c44bb888e12ea25ac447096912ce22384b289af18b426b44d58c5a135226dc62d09b50ebe21583ae876710ac1d943b588560ed2298c4490a610fce21483f2852709c4149428f84e20a3a14ac27105290b7613982dc8a73112429c4533889214ca146c2710519165e3158596875b10ac1d643b188560ec21b4c27506d10b7e13982de88eb111423a44b7888e12da25cc447097114de22485368bc718a42f145df8c52177a2eec6290bb9)) (q (ReplayFast.packedGroup 6 0x3fec17a8f22a9df1a54a75c48d1fbd012e02593e8a9bb1e343dc54cba8021622a5bc42b085a52be036828ca6f313fc9bc54a58842209c4df535b926a252a3d2c27304e20c823d0c7a50f4121464138850a69b00bc9f394a4a5a722fc12f85070c953a8e9e288089bd721f4446877c9bd31f6c0bd85889bcf1f6c0bd88a7048e068c47d88ff1202264c4d889ef0b1218fc403845b09be1b3c24d4dc99142532a662c0ef01e200ba661c089010a00ba64dc1c1104e0fa2130c261296d31ae43f92d3064930e63f1817f07352fb61fc9474926f0b04a3f41e584ba109c07994ef03ca4bb40c7887f268a102420394ea920f17dc4508179120d10de2fb81ea875305ec3ed858683cb53bc17f83a903ca379c205893702510ea60f2825d192e379c07994ef01565474139842718720ea41eb9345086e21f459f83f5080e0b74335866318d50ea6a7782ff075224de07994ef015654742138c9a875353bc12e8c971bce079461c82ff01e602aca8e827d1d46319c5f683cd1b92543449b892907ea350405582bf01760b741d482af05ed30e6a7782ff04ba325c6f380f329de02aca8e827318720f5c9a2887d07ea0b7433586630cea31ae3808deb26b64e049cd43a98cd6198c38083a8987303cca7780ab2a3a30e46358bed83ca097464b8de701e653bc055951d04e6109c9a2843710fa0fd45f682dd0cd6198c33a8deb26b64e049a64c9d8812036a64dc43718d710241fa83cd2a3130e60f2842718720f3421b833f182530e607994ef015654741fa82dd081202aca8b43a9a7564d6c9c08c3883cb0ea40ec81e5079a546a1d4c1e507ae097464b83a908122fe261cd171055a49020f2d4af29de09cc055825d01e654749a2887d080e0fd416e866b0cea37ac9a584df192e379c331938126b61024440889b07520c6c15f80bb0816379461c8de9002653649699513037e052c635824103ca4d4431f4c6b98d6326c38b8cc50782327264dcc83078231ba635ccc30782326a61cd50f18d61c5c61c8bfe98d70cfc6354c398482520438b89ad29ba30e2a57d4ef04e602ac12e80f32a3a4d1443e840707ea0b7433586751bd6325c6f3866327024d6c380939ba9ce37926f4c427267a37a41494deb808a01b4a8f93aa9bd30614a724c9787b222f49a243a9a9de0bfc6f38c970752091ca7782bf017610246f483f5067e37aa6f4c4091bd2325c1d488a1048e53bc05d8c830bee0fd49cd4de99bce325c1d48de91ca537ae6618deb0bee51fc0e094aea9cf0ae41559240a73733ec5008c82992f097407994ef0156547418d82730ff210246f38c97268a21f41fa840705ba19ac331867526b64e04a8a94d92a3e01149a6c3cb1bcb379415d82ad243d37968ab82af225d325e20483a91142091c07994ef0156547413e82bf076e0f346f283f5192d379ea7780ab080e539a6f2c24702f2543449d89b5120218fc0d384df00fa4d2a1f3c9b1136627ac4eb83e7100d325e64b88a10bee50644d6893f28fe369a1f3c8730edd0ea61f38409075132f631f950d127a26e21f3d4ef0156102c12e889b1156229c9a2840707b2539c75443a9848e18bc12e80f329de02aca8e831b057e09cc20584272a364d1c1e694d9268a21f443d888111820fd4203939b05ba198c33a935b267a547c022934b09be0ea41d89313072605cc11287ab0c7e26c44f58e571bca0f9c48385e50bc24d321f3c3e7197937966f383e7879653ea1d4c247069e0ea411b81bf0c7e26b449f83e71bc9547e973802f06c20ec2a8ec3f5080e51d2a8dd4ef015603cc1fa840728ea546616e95178cd65456149801301b54cf605582732679544e97294e4aa2309040e185eb286b50d4a0c550f980e2fcc60c932183820904a408827264154361e181790fba0e6aa85c2f305e245f2a84c2f305e245da8cbd19705de4882a83d24105de469a094c1291c9953760e0882729b9541641294a0aa07081c2c355018322165a600c5e9180153fe41293d4a9fb091c0d354fb8fb6200aa7cc17902f6339a0a2c5f3196105060a28141046d53de2928616a9eb05eca3b534da69a0cfc9c8523d85e648f2a79c173034d53c662985f717f153be99c94ed892a4deaa3bc8a71d4f091ca3b4de98e2e34725f6c40717da102c75383f51bd2209c2048cc10382101c6a182bf01560faca73893f1d4627dc38b889f299e2142a73c8c107ea0b74380940a97db109ca738bed04ba03cc976818f10fe4d1420494eb879a0c8ca74c013003a036aa73c40902020362a72c3d7037939de21481cd046d3986301864a88df03f43a6846e907721ec41b883b25c219fa5eece6109c62f725e9cbd31d462fbc2718e7697a72f4c27384e51ce52f4e5f684e117a5538e3ac80ff09b552fe0bf94bea9c302ac38082daa9bf0b6c05780ab0249537649f83eaa9b72f1472784e71ca552bea5781eaa9b303ec1448324a9831d64a6054d7831e08b41da54d58e120b72a69c82510a1534641381c107d252bc0f454cf9c9e17dc65754cd8be6091ca65d41929934f4c42754c7927a21e29eac8a127a953169f38324a987112422385dca98303fc19254bf8fc60e62a5ed2ef2736508aa5dc1a7038252b247ec8fd03c952e60e98236a96f230c32554b590f621fca59c5e12963089c4e5490d921a07aaa57c90b128928060e08827140207aaa56c8ff11dd) (q (ReplayFast.packedGroup 6 0x86418a89c09fe7435c2dc90d29aef16e46544891912201f42168427090e16ac2d293e91be235dc0289353066a2ef2448c0e5085610b44488fefa7d2004c1464fe7897e2ee2448c0e51f9e08bc44885570b2e3124215822f01ca3f3c44885570b2e36dc0bc84271be209142148ddd1fa638ec0e3842d1aee2254119841d090e16a426d8e411c463f9ca864feb931625a27f3c93b1fbf189407682189fb31e5448a4fd3911608a42ab85670bbd3f3e215842d0d9a01e414a4f8d885610b425984b51eab19ac00e82949e471bfc9a040e581ca3d526eac6950911246e48c891f1236258c47589d10952030c272871c925f24bc13b491d8d66118a244c04301d309dc48f895f08a1039607280e91ffe153c7ef8489090e3faa244c0e501d23ffc2a78fdf123a1a847fd8fe70a9a3fcc2448fcf2a563fdc48d89d11baa3e343498ed98ec61c72572c5cd2681247607280e91ffe153c7ef952b1fee14ec6ea8f8d00962b92074c0e50a7603a47f9854b1fbe1a94025950e81d324741c180e8923b1a9434f8fdf1ff63f3c48f895f1baa3e3401f937681d33f640728dd51f1a03a47ef88632a860acc7fb40e981ca14ec6ea8f8d00960ac476c40e5aa6e37547c6803f01ca10ac0748ff31f9e246448f891d125a23dc4e3815d02b63c8ca778fff1fa60e0c7f78fd907760f246e187c929d53f4ea9b80e91fe63f3c48c892d123a271c6ea8f8d007e247c47b815d02b63c8ca778fff01ca0e0c1bb8fd91fa60eec1ad54ef81ca08fca9787bb0f72228c1e484311fb2253c1b589391fa654341ad54eba9d63b647918dd51f1a00fc0748ff31f9e247c4af856900965492a75cdd51f1a00fca9b80e91fe653bc7e74f239baa3c8c7c64fcf891237547c6803f04ee3c8e34a86891fbe3fdc248950e891337547c68429084e0b842448fcf05d60ba47fd8f2310ca080420d40e99baa3e34072826729d63ffc074833b136d03a6a758fff2a5e37547c686932a6e00fc48f891d11ee271c0ae8c350f7603a47fd54eba9d6543aa77c91f11ee056c0ce94eeaa1f3b646ea82ad1f1953be1c18fd8a9d737547c6803f01ca544c7ef869529d6247c19d8276a9d737547c68695007e3ace4af84529baf1a9402540e9908203a26e7c413193d36ce2a7845281cb03947fb8dd5055e3e326d5c6a52a7d2bb649d890103452b9615a8ed881cb37547c680e52a6612261708dd51f1a549ca94950e81d30764214842703c63c8c185841a81cb37547c694ef1baa3e347aa803f04ee247ca9e8fff0912039407494ea91ab105420b8c7281d337547c6803f04ee246c4e888611ff63f9c39040e591ee54dc6ea8f8d007e099c7598429083a10ac216842702b6057411d80e91c12373c6b28dab15ca1f1c0e081791c0e0394a8640e991ee37547c6803f2a6e05740ad823b04ce3acc214841d085610b421387cb0f9e387c5768dd71b6635c4a8681c102f2039649d821901d2039446a4489aa7a3ffc42094eb091255147f7c3771fa61e542ac8feeaa8b10a421584271b9e36ac1a983771fa553ae7aa953d29d63ffaaa1c53b0d3215147f788152a831e6c3e954eb8a761a6440a87d30f363fbc2a294ea891354f47ff8dd51f1a3d5401f8277123e257c47b8919130a24b4a9b842702b60574244838306ee3f647e9835b078620542b48e06aa7f15cc96744899eaa54dc6ea8f8d007e220c11084271fe617dc2f884530a363f7c7f784890ac2192c701553daa5e37547c68f55007e09dc48e89c7123e23dca95953d0f7554be3c6952f1fa554f67aa95370856109ca9e8da8aa6f04bc0968fef2a6e3f4aa9ecdd51f1a00fc36787b902b654ee44e8a0caa6f10a421581470f4e0da2a97c42908561e1c3c58369028e3fbaa29c0bb28a53d56a978f54aa670b8c7e7552f87023f646ea82ab1f1954962298fde9fcf1bbc7f38fceaa4713fc0934dd5aa463754027936506fe5492a96c38d1041549e214842d2a3137561bf8fd92a4610a44418891085a109c791838d1ffe54bca93952d1fee20843ff8dd51ade0b047e7952905e63feaa96cf2307163d5401c838d1ffe0dcc7e9837f1fb2548ca9692a71fbe54c63489386aa4f54bc791838b1eaa00e41c68fff06e63f4c1bf8fd92a4654c47fb952d2a4e1a2c7fd952905ca3f3aa96c38d2a5954c6791838b1eaa00e41c68fff06e63f4c1bf8fd92a461a14a93854f2a6154be1c68fff06fe3f64a91842b2a5e54dca998ff70ffe54e61dc8cecaa6754bca9b8f2307163d5401c838d1ffe0dcc7e9837f1fb254cca959526aa6f0dfc7ec95230856109c68695358782337aa97cf2307163d5401c83731fa60e347ff837f1fb254bc9c39533871a3ffca9186912a634a9c7ef552f871a0dfc4418891104254b67ff838b1eaa54ae2a794eaaa5310a4216947aaa470c141c58f5506fe3f641b9838d060e3f4c7ff95231ff5549e3c6812d2a4e0d6c498892d11ee277c0ad83c90f71549e1de83bb2a51548e3458f230072549ca9193878f1a04b4a95835b126224b447b89df270e056aa95c3bf078254a60ad93f10f71548e2a79522aa4f0adc76c55259fb20ae47fb5523891e3f7aa90c7650e39547604b80c4aa37190430d4fe7885210b437486ed05be02dc7f35401a80230e2a8cc0ab05ad545e359805f08d14e8e2c593a2aa2b1e540998518aa271a942b6804aaa1f) (ReplayFast.packedGroup 6 0x153c7e44f13853e0392786c35b1d673acc4984f019dbe0dcc7804f078c32169c30b4f0181ca0dac14f8f989df706746d84ef78dde1c7276fc29701c93b363ff87b89bb350f40d34c318dde30c26d3c5b9095523ae06285f125e512f6478899b07510e264e988eb1f190b7e3c181250eda04345e840e581ca10ac216939d05bd0d5e2498126862b07ec06d42df862a039416f835686ab15649cf42df9dee369c1aa8389296e3f3c215842d051a0a3c7fd805b003a19ac25e8ee51dc23b7c1c283871d9a3c4c02082de897b3bdc25e88d386fe412a25ec42d08560a3c335828d003a016c77b8da706aa0e247e78037097a0b7c1bf838d20d5222e4b5890e85bf0e2c136878d06fe10a421682df20a240147b1854f060e114c6ec89568a27234c4b444bd806e3f3c21d8429085a10ac147866b051a007416f86ad0cda007c02d8ffb1dee0e244458229205a40948018385070e09ac7ae90450a9e114c4ab88c908ce11a425e857d096e40c437c80a3122a231c2899037273e14e42aa85e09def0ae41aa4eeb87860f2466f435586aa369e215842d1dee369a763c66b0e6d369e215842d051a122600980dc86ab0d5418390fe86ab0e24841848920323f3c85394b71e0e017c01b842b085a0a341478ffb003a19ac356903d06aa430c25b84bd1fde119a244d4b71e0e00dc1198221085a109c77d90c3091243fc376845112b627446d382e105f61c7408f89fa9b4f10a4215842d05b23d5416b448985fa54a21c4c38921061a441c6910487131a1c342838d211d0d5e18a835707121a243438f9c8713420c34a8fbc86af0c540728da706ae52dc1568f0686af039418a8da706ae0e242448ec69dbb19ac3974ec785660ad4a5b8ee08913039418a8489296e0ad440b8f12891352dc76384888713039418a8da707123c041ab8da71d8f010c21d8267085210ac21682b5051a0a3ca5b8ffb1fa6004c00e86610cd63b7c16f878d1dba3b1c48c88c9122a1be47754ec7885210b416f8edd04ee0b8417487371d8e105c06d438981ca0c546d38357085610b41c4853b1e02010c2298961124209dc15a82e1051e52dc330866b1e261f3c39b4f01862a3c34072438981ca0c546d38357085610b421382b3056a0a3ca5b8ffb1dc23c4c330866d1dca3b7c1c483dd0fa63b340ca885f025a3c042a58db09f471a7c3e986730e5d381e0bd94fb1b874bfc0d14da79f3a369c4648957296e27cc7694da79f3a3ea46d38f4f1c0e3edc2a58dc29c0f0d5c7ce8fa91fb210ac2168e071f921a7c84d4e079b4e3d3c7ce8fa90a9e370e215842d051e3ec433681951fed369e7ce8fa91f7a3f646e18fb71c0e3e6415e8da69c0f3f3c7d18fbd0d6652dc769805f08d215f40db85b50c82126a6e1cfd9071e3f242a48dc307023e626e1c42b084e1ffc70383b91b85428637f9348a137217c85087d29fff1a7c42f87d29fef10a42158db1025604b41b48f949fb314ec7fd8fb11f2a06540b6925d1e9d3ec6215842714060f747cc4fa99f9e3e8c7de842b085a1fe4a5b8ed3051a0a3c7fd8037003a007c335866d1f2a3ea429d87cb08a63f244ae878d138e1ee27d4c429085a0b7c7c8826d00be1acc21d89f312ae23242338469097a15f425b939f1f523ec437c8fd89fe7153c92e45658f3604f42b2939e86af0d5c8418f9d1e1b52dc244c2b51dc90d5e1ab8fcf1ffe3c347d18fcf091242b2786cff71fe63f0c15a8f0c9fe73fdc359878d04da10ec214842b085a1224a5b8ed300be00dc146828f003a19ac16f8f910dde0d544878fa912d63fcc25b4fff9ffe3fec81e4fff9ffe3fee214842b085a42dc1464357885210ac21683571ff63ffc84d90b7803e0da4850c66d051d426e215842d05193ffe215842d1f2a0a3403682b51dbd3fee882837720790d5e1ab8ff7a96e3c1c1568fbc9fe712f42334f8d812e030a1abc3571f1a3fcca5b8ee49fe71224786d4b71e193fbe4648ef192ae1142775cfcf085610b4146828f296e016c00e866b1dd63bc425b84bd12c9122617884889fa73f3c215842d0d5a1acc14a806d1dd53e361ab8da7a96e3b4a1abcfcf085210ac21682b5051a0a3c7ce8fa31f86016c00e866b0d5a00dc16f8f9106aa3ea425b84bd12ca23244ab89f286ab1bbc21d826d085210ac051845112ae2454463835706aa369a77dc429085a1c2c05b82de862b0394215842d062a3bde330828e9bb31acc21e88c9122a259437c86ef097a12dc86448918dde245218ac48d01ca10ac21683150b563fba18ac891091e3c1c2438ef7112a220c18a93e900a24d4c76387830eda36e60868bc2862b22440728fcf091e3bac2438233112a136c2ab85671fa616a42cd85a71df63c047c68ef1062a4cda6dac6f9095135ce00b93e8912303947e78895046610ac216848709b622447c68fd327d2004c00a82950cd612da448c0e5112210ac2168fef090e12340728fcf0856155c2b385ab1fa616a42d38db5062a428484d85b9189639246dc817b2a1a1f6ca65431581ca3f3c119889509b610ac21383151be6312c7228e491c4a36e445482452a1a12fca1c893a862b03947e78233112a136c6b983149b6b42dc861807d112a08cc44182210f06049c088876d178535ce25f8ff2862b188c214841d085610b47138dd91b6a35cc7158c45048e229c0e3882b0fc605fca86893b1272)))) (q (q (ReplayFast.packedGroup 6 0x88c115862927d20c7c00b8f81040614cc0f18d7721cd501642f85692a8d00e68818039280a43d2aa4c8412185501685395492809552e31586290a76153c2a3908721ce4fb400b8532aa93189c31481d911d3219430b4039a2123a8c86380990072552caa98f8103c6031447488f52a91554e01c954b2212554c84386910a92114c4b08921071609dc7e04039807200f47c09553210d552e8848c532a96554caaa90e702da435aaaacc530b563a8c8639109210e1524aa755539d4644242b190e70ade554629f90c72a9f222480145638ac6435aaa5c2e11f02552c84392a72a9b0bbc7e0554b8a9a078c4f69311207e25849e588f921ce04bc0ab55498072078c2a6815e9d473a8ca8790e698630bb4618550f8c5618a431684b50966009433985389f2b3e544b04ea38c5218b475193571e893a8e7518f810716543c7e0548b9082440c0ec948aaa8f189c3148610aa1f314c7518f8102ce42dc88182f50d1e550c80e80970dde543c47188ed1246275416483330e39550e314862d016e1c2c25d550f80763a8c7c090b722060bd47c69543210e551c785810b2a1d551e0da8c52aa87110431386292a8614ec29e854321ea4424aa2c8630c29550e04b86ef05ea4e244ab892306620b22751cea32a5742dc8814ea3829654ac75190872a8655142b39536aa8b442438780bb11122204111822b21ea080c433884b1961550e2b695369d4700e409784410a8a3a8c9c4552b8c4e18a40ec81e321ea54ac88488630c2d54ae0f190f503b2151caa181e321ea076431386290c262364a9555438c4e18a4a9fc8410c2d54a62c0857f0992131c9c24b51821612fc5a84c65a1ae439a629c62918ca189c62988410c2e076430894058a7615ac2b385550ad23e0484390e722120104348812f280a055a629cc652a7e314c431856b2a523e02a9fcc650c4e18a430984170c2154f61008f44aa6f18a431684b50966005433193e8aa67138462740eb81ce03ac463552f93d6201aa94c53b22123194a94952b8ace421aa94c62b0c520104348931112c2257447c89c702b61eec095812f0f0e14e487355018b7253be9ab90c6a79718ac31490d2a6330e0c4334c65a1ea319420b93190c524ec662585eb17f14c663138c4c98cb43d43138c65189a17a46294c658c52312a5fdcbfb263231842fb8c64a63317ac2f88c6882d318ac0b48c4891b318a4316935709661e1425a90b71e8a1ba4335901d003a440c9b782ed215610f43469319271105a62d586270c5654040b48e3d21ea18ac31485e71c7505a6a8081690462189c3148613276253bc86d88d903fe4f2aa77c487210e53bca92c6290c4e07fc309550f890e436aa80c62b1c5d53be0f38f809d474e0c0ab416982d2224c4408ea329d714143c14ea38c4e18ac71e93b1076e06dc7515355863e421a751c6290c5638ec9aa824b11b2436c7c084870b5616cc8438e2f1c82179c31c854f114e3a8aa65c4b3218d4d563158bbc91b318ac5de862b0c5a23642718e2291b3189c3158e3c82d3189c315862d299605a428490db26aa399c2728be082d318ac3148e3b0c4e18ac71e94cb0c5618b40b484e11c4505a608093b121b6023c78581691f0200d4243847d0b56421c855805f0106236446f88c912c211a4326845303cf153c2a2910921fe439a0b4d3b1299622ac31594eb03ce179c2f58e2f02d2329a0f3c0bb029618ac87a81fd194e070c0f354eba762023c11a8223023d532e3158e3ea87b121c8435439811e04829d8c62b18914d4e3398736a19343247a252f38c5618a4095812f025a3cf479387a70a71497642f8610a1af18ac31490d6a20b150c79e50ff8f364ea286bc13d0a65434e2249366a1930ae4795837f055e3c82861c1ff0c2942de314862d215b1bfc25950a78c4e18a44328610a137228442940078d22277c4f1892d12be001c229508f861603623c9c793104e0d72835c25907b64d12828c4f709b5300630f85f30f6618ec9e2880297f72fec6008bfc906722cc419435582820d52822c6c31f51369e04c8da6a07b0bd44db50378f221e541f4491b81321bb448d5031825e078c2dc951d0a362614471502d8a3200342344927a64a3b62061c6f9012e0ba42558975124e23b416483310185400e28585e5200540961f682dca03320c42ed50038bb616e47184ffb8e020c0439b4ff788020b727efc7010e653f663f8867e9fa71bfc25b4fcf832a16d27e4c1b91f8706b411b4fbd8c22073c30d4fb781321bb42544fb18d66017c23342cb8dde0bb41654fa9873a0a4a7cac8f902b53e463fa95009ec7009406d4f558b9a4ed2163c4311226200a141cedf058d0a06134828105064ec27a7c1eb100e27ac4844f0182663c0278ec695008609da497c695008624ba780c7950a353abe7ef89c2986b1bfc39b491392a627c220ec35d1266244a163cf011f3a3c4c7cc8f951eaa10a4213838107063d3c7e4812d00821e34163841d13c623dc0ae81d91ec6106a20ec691008210a421387bb1082106c0ec9406858f1e34348804108763c7475780e505c20c2c17f8fc31f221bbc1888fb1186a0b1c4b08452858f04b4072841d11f2249c499806102ba056c163835b038208ec0bc8fa89f6301049fa4fa991c224140f54f639f921e34348804110823d769fa87ba80c309a404d806100213d561c083831e9e) (ReplayFast.packedGroup 6 0x23ec37488e10d731714a65409d8296003c316862b1cb205ec58b845312ae2c9412380390c4e06542da881721fe439c2208ec10c3a231c0e286b9034223ec470809d013650e486346b9a0c64fc401c406780ce1ae42334bb98072189c315800f032a16d440b90630c5a2ee2592c0390c4e18ac00781950b6a205c83190ff21ce1104314862d1d0239ec72e8b250a22143c0a790ab17734ef42418ff9054a3c2a0a7c6290c5a117c22e88c7122a024c25086e90976431a01cc039210e2ee472f90f5029e155c873848721b618a43169357218e16e45e5414f8072421c5dc8e5f21ea053c884889311122204313862d090e436ca4b910310ce1dec4258e8b1cc613847474e5f8ace05a25e5c6290c5a2f2c7124bb98072421c2478039210e2ee486395371e16159c87a8f45046a088c115856f1f02080c0f1848721b604840858b64977300e48438487177200e484390db179712fc23b90aa97732ee401c943c97733c2c7a28235044618b486d88cf8242042c5dc414f88864424007862b0c5214ec5e58f8102aa151c0a790e726ce4ea4299954b207e19949878017090e11dc247910304da11647a290db21563c2c863843d00be026425f88cf12e63eda5e5c53b221208d4111856321ce14fc87a8169090e11dc2478f4521b604848558f0b0216122c25f9537218d122e31586290c5a2f2c2868bcc8073442401c853b091500e601c95011cbe418aa80d109007201047c08c5321ce1e2c01e8f45000a1a4400781951102223c314862d076e208408790f5089a255c4c295010a35397e0218fc100820e147c04039a2121a44229895d138e397c3c580390f7150e6aa1901c8207091ca0c89b1135a23fc4ce88e1034e172404e8103018100e600791091cbe00e40a5850b089606543fc93ad287215eaa9ec2472a57229ca0c948ba78a201aa1cc6270f161a44229895d138e258447c8f958c524c2c3dd8ea383b254fa742c09d00c612a432d80108073442472f878b00721a44229895d138e003c0ca8f811d461fe43dd8e85021e43d2751d1091cbe1e2c01c869108a625744e387b71d0a3e0442090f50c4e18a42b586109d0b16e4425952b218d397e01c91090d22114c4ae89c712ae24b44b0800f1d8218ac30e862921ce11249b3903f18ca314c7c04c658f1a23e4348843b134604b43dd87b90476070c3c9835d06b617c42e381791342269449c894711e25434030947e80734424348845312ba271c4b088f912ae24b421d800f1d8218ac314803921ce11249b3903f04da1e3463290f518a63e044d1812d0f7208ec0ee835b1b5617dc3dd4dab8c4e18ac30e86290c5a3a44736817f075203ac4cb88ee98cb44244ae89c712c223e43488c6510821554315862908924d9c81f862721ae18547c081d913453196884862b0c5211249b3903f0f1a1eea087c56b2759041e0bd82471142503ca0c4039a2121a442298957130a1e2c28d812f1f023c041ba903e801f3a8c86380390dda041c843810f21ea36ac87385b90a7a397c63291090f16146c0078005095625bc22a4c659b56439c08790f51d46431c2dc8107210e14f401c8e5f1e0240fc632837d1f01397e3768989131625cc4ae84ab00061152632c107210e043c87a8dab21ce14f401c8041025e31926d5c10f21ea00e408390870c5618a42249367207e314c7c080410a9604b4632cf9508a9314e2ad90d692eb198c16e410faaa6043a32bc06f26dd122e2a7854318ca3e02087c6270c52184ca9e86290c4e184c3088039020e421c3468ea3218e1bb43878099007a314a083cea3218e00e4376870f0c4e18a408391090d16195c4ba81691e8a043c04c848b0c22184c785803318a70bcca4541698c4e18a41008612821f224c01c870f11021dec86d810f21ce05a46d5850d0cae3a8c86382350c4e088c3168c531cba3a1c25f84e521563a145ec4c53912600e438788810ef6436c08790e702d236ac28686571d46431c62982350446397c25f84e109c642ac5ed8e8588f6048272fc235044618b472f84e728722f226d5cea3218e18a43168477090e42ac86d8bd3897e38924bac657021e439c083910900721c3c75190c71112220431490f510ce14fc2dc884b1d09195e08790e7020e442475190c700721c3c44488810c52159c87a88670b72212c725410f8aae18a43158533275219946b94107820e439c2b090fe820f1a943d580390e1e3a8c863843f18a605a476088931102189c30e862d0ada012c785831f1f0231040978035076e205c243847721b61dec85585810afe12fc02f8dab12ea25c446f87390106119c080810f020e195c5e98011100a02844f588ee9b57121c86d8ea3218e11dc85584bf00721bb42528fb70b723d146d590f4a7e30ac49aac3911f813b1e3308ec68073554c01c8f45220618ac314935521ce11249b390d70a664ea487f903f1f02005c09587870cca44249f890f50a9a4fa484394058d2236c29f8c6270c52525caa586110c26421c42081d90d221eec9f889a2a6ab440c9aa90a721e94d569aa91091d4655429aad10324ba4d5487a525d8c4e18a492e53559d46431c2dc8d770a8214f49aa8f809aef18a47184039a2063a8c86386290072501487a8d77210e554c87f90e70b7214f471855538b56314a6bbc56d280a1a7c7518d77218d551e08584bf179935de87a80bb0c56)) (q (ReplayFast.packedGroup 6 0x3dcc1018f790b72158465b853d1ed6375c76884871eea04840858b688ac33dcc7be90ff1ef216e444490030c4e18a422ec5f51c8909de00785711efa3dcc2e4853b08ba26143188f530d1200ec13b891f12be114c7b5856106ee3de42308f608c6311744c2853b06f63d8423085591ef1117648c845d04ef1a2401d82768b9315c41c682ef1ea511862dc8f0088bb0e347a941e3807a114c4ab896112b6258c476809d93a202720ccc6ad26de42920a7c2f507223eb204ec0990dda369c255809d05ea0e447da409d813223aa04dc69f007321847fd400f8072003c7a281e301363e041c8954c81370664843800f1e8a00f404e853b0072117487a855921ce026c0a784528137027401c809b001e11742ac90e7025e43d40cc90871e8a14ec32786510d1a146c881898912e6369c85b90c683c7066484381e31f821a540078f45007a027429d845d08c2114a22ec09d0ad200e20f1c09d007215a40f1845d1f02026c0cc9087001e3d1401e843b013a14ec01c8223045618a487a820318fa156487384612712114c8818651216e0bf486390312039118604e803908ba156487390f51f02053e4b088f9029d117604e85710071078e04e803903c615c47c041e3801e3d1404e803903c615a487a414f801e3d140cc9087007a027429d81e32611026e0cc9087001e3d1401e809d0a7600e42ac85690ae2439c87a8f810b72078c8639543216e407488182ed2a3a527422a400f813a00e42b490f50ab2439c04f90c70b72026c86d809f218e003c23e90aa813f18a43169356801f027429d80390ab2439c0cc90870ae23e04020856921ea113c4ab8985025e146c32e843b12c2172404f845f0022024c3c886510cb23c0481f800f1d82187405180a1203a053c8818701060640920a7c95b13a225744d4814f0bfa17ec11d88492a51053e12386b92a51027e314862d1c49026e0cc9087007202742b88f81008215a487a853b089e255c4c289630ab2439c097809f0136431c2dc84bf0a361964252409b8332421c01c809d0ae23e04020856921ea14ec227809f12b225f44ab898512c2003c2e4817b0ab2439c097843b1d821874aa1901d04d6053c318865508c2117428d80110b7a026c4788247048613aa318c14f0332421c3148f2322061a34aa1901d0dde09ac44984df11021dec04e80390ab2439c2e485711f0201042b490f50a76113c04f857f12ba26a44ab800f02f604bc21d87ab1d82189c30e862d11b224543c886b70c6217f4736823b03ba03ac47846318c3a18a43168631137e279c400876109c216a473847618b523a8235bc6290c5a130c3b0414f8332421c3148f2322061a34aa1901d0dde09ac44984df11021dec04e80390ab2439c2e485711f0201042b490f50a76113c04f857f12b225f44ae89a912ae2614097843b1d82187431686b711b224543c887670c62053c43c87618ec239ba3b3c6270c3a18a42fd8e9b10921d8443c46b78afe195435b845d0a3616ec43c86310ece13a204fc96112ae003c2e4817b013a00e42b490f50ab2439c315862d21564ef47fc8269122216e446c90c70fbe027c4cd8588922318b431590ab277a3fe4134895d1352255c4c2896312c2003c2e4817b0332421c01c809d0ae23e04020856921ea1564873812f087614ec760861d0a3619643c8878f0b12266c4cc809f218e129425580eb098202844e188f10c6208ec2fe409f8c5a18ac9de8ff904d2003c2e4817b0332421c01c809d0ae23e04020855921ce04bc21d8ec10c3a550c80e848300c23c2c0cd805d11e2027c00848d98b92027401c856921ea15648738199210e10ec31485b90a1e431caa18f23203a440c377868d12291726314862d0b9253ba379c24711e2053a2e4c039013a15a487a855921ce18ac314933683cf189c314885f0c2d066604e856d0071027604e90870072066418f8f80838b218c3084199813a421c01c800f032a189c3158dd70b6a3c2c40b819d20c5027601c90ff21ce189c314809d03ce14f47c090f510c6430a04ec03903320274020804326aa3e020ccc6951f820e3401c409d807243fc873809d025e04cc7c0837d207d027604e8d76829f130c3188878813b114c4ab8bb9215600e487f90e70c4e18a404e814f0b7a171487a90c711b22104308414f801e2c9412380390c4e18ac0ca85b5102e418c87f90e71d8218740a785b9097e132486d8639092a26b4785819911c1053e0078247130a232401c90ff21ce1104760861d218e550c80e826b01d6053c28c865508d207143c880651221071601c862b0bd21f1c73f414f8882143c0a7409d88a6255c5928bb92156003c01c86270c5606542da881720c6256c4e889631192258487f90e7088218a43168e59162e05ec2bf809d1f020674785849521b6172446384670126194c35b81c5096a431a0e2c1c5001e091c01c90ff21ce1104760861d0b8616e474290f511e2497443c91030d7322ac45087188b9300e487f90e70c5a18ac72c857f0a1e003c0bd8b17048e1104760861d00c6118448a86e90d7223c410c89b9134a17242dc86ed21ea506488188a110be398a2e4c8291d82187486385c92a8618c480e86f313851ae6314862d0d71027601c90ff21ce18b43158e590a1e003c0bd8b1708a6255c5928bb92156091c2208ec10c3a18a40a5809d00c6017c23081a1122a) (q (ReplayFast.packedGroup 6 0x1994095801f00964dbc2438ed11ede3dd401984bf00be232c39c8fb0833300e405d82350c4e088c314862d03320dbc2b184610ade121c23b848f024211fc86a909f1dfe12fc0858bc9179e179c5e6447f807206641b78461090e11fc29f90df017608d41118477091e42d40908f17091712fc085848a88ff00e40cc836f08c215bcaa74461801e4344230857f08fe1ffc82a81b70ade4eb22bfd0d10ac642f429f8eb7017608d444086270c56088c30e888f0c5218b4410856f090e06dc85c8477091e425c77a812102162f245a98bd917ae2f54262817b105216f42bf86f288ff43442b190bd0a7e02ec11a86270c56088c316856f090e16d474490b9036a04845ee44618ac642f4868878b001e1a1429f84410b822224440856f090e2bcc487896b11ba11843508867219a212c71c4461a1723adc05d82350c4e18ac111861d0c52012c23b8ef50242425c019810b17aa017c7d885810afe13140418bd917ae16f42dd86f286df066401c800f18a611fc21d8687007a0dbc23090bd21a214f43c5845312ae170448a826704da3eb41bc90328b8318ac31686b50d663fa49de909688c300f400786870132170415d84608b8300f429e8da712de114a230c00f0d0e314c8788eff0a92120c229909f12ae258c32984a886df066401c847f007a003c3438c530c4e1874314862d0cb20dbc75d90bd21e21524229895712ba271c2308eff036a120c84f865d00c6019424a90d5097e38947138c450b8217a431988e125ae23ec0d3465d98a6120c84f88c9217a2594329c4bf092a4352230cc53056a0af47da838520b50dbe007846106de3bd415a82bd1f5a0e1482a45c98b5631321b7c03908c2434475b819908fe00f400786870a7a114c4ae89c712ae2614464865b0cb2194c21d861d00fa06d41b788290b7a120c84b85c90e861974288857f0b0203ac35c85e90f6e1ff44e18495043218cc85c46b98c4e18747198c4d0b52393c3ff87fd034a1ade48188788cbb1964329902c8c63144422f88c68b93120c84b81b500fa3adc313861d0c5a118c233858100c6125485c8e27188a18cca5681a086df00f4343853d08a625744e38957130a3c0481987b90ffe0dbc82a4461833200e423f803d001e1a1c29e845312ae26144b180990b72118425385c920920de47e682b51e2e120c24a90b5097e437a2e4c6590072066423f853d007a003c343845312ae26142dc851b0a2a05f44b18099094e25744e385c90c6219743dc4689802a0b7232ec7ff0cba06dc15a8ee28cbb1ffc328c6270c5239146f38c4a8c63189c314807d036a1ee43fd87ff1c8a312ca3b81a5097e23ec4c985888b9300e40cc847f0a7a196401e800f0d0e114c4ab898527ee003c3ff84610b923e5c1b78f9a8b930de41c2902688ff314c0079077212641f42dc847f0ffe413c31885c9070a3e82327c62b0c5a1ad43598fe3277a41c2318d0770c5218b4241849520e22f4c83c45c9801e0ad4774447fa126314c83e800f08fe0abc7d0447f8d0a11fc1bc902a88ff14fc3c58461130a277c3dc42778c5618b480093bd216906660cc81e398a6438a0ccc039033216a401c81992182003c87e81e30ade4204342853b08a6255c464814f1d7a189c315861d0c5218b413b87ff20ba06dc23f84950906436485284bf188a388c7128e2708ce05ec12381a30b8a018ca56447f88fe003a2b0c1010eba142213bc00f04ee11fe15d8f0484ef430431684950906436485284bf1c55078e01e856f210106660cc803d006600ec8408f051f761aa40254199a1fa435c871878b001e1a14860809903c609dc18f90810a8618ac314862d1c5e38c471084530a22127c0cc8956863f01549f641e3a1ae438c04c843f21fa003c44988810c5618a487c81e321b21dec3b18e471c7e143471a41e3a1ae438c342862b0c52121c24a90811e0a150c4f98e2f1c622bcc0f1895684ef099c1368fbb06f240ea0a7c62b0c5a1ad4359809d9fea4ef48524039801e09dc2b0831f029e00e404e908083c7144446381e3214a017c174c4951e09078e315862d277a3fd423f805d1e0906664b1843f033212a204ec03d001e1a1c87f90e3013210fc31586290c5a02747178e311c422bcc229850f0a22127c4ab8199918e245402d845f0331027601e800f21fe438c04c8893110218ac04e90f903c614343b2877d1c7d078e37686870956030e4b18ef0813b43fc871809d03c61eac05d870f05d21724061838b1f751726313862b0b86143471e8e43114221344ff89b527864964653840d1be1030e04e81e30602030c80b42e9a1fe438c11a8627044618a4316872d0b9214347228e2505d2391a2e4c2350c4e18ac111862d1c7a388c71f82e989c2436424a811f0a11078e31586291a2e143468a409d87223eec17a82e921f2026c80b4039829e026487f88890c621a1c01e864f03c611444b0895b11da0274875869f08ba03141c88fb505d200e480a445d8c4e18a42f7845c83c743fc0f185c921d5193e29e90028c6343fc44486270c5241f42dc90031c8a17cc2fa8e4b1952218420c908d1a2e0e4417a8fa0829f43fc85e90c120ee14f40a790cd0b93189c3148e311c6617a44308e38829f43fc85e90c120ee14f43138629029e38c47198d130bd217ac71c8419194902764b988e70139158687f80bb046a088c11586291efa) (ReplayFast.packedGroup 6 0x30401c8881111e20847c58f670ffe1a14230804f0bca189c31586290c5a4d5c7b9843f093e3e1c10083050c26036c29d80ab1eb6159c7b58e41195e393c226824103de16ac4ab890918a2053c4cb817b0f161e242c3449f8402189c31488e888bf07f431386290ad6184a1bec0c102fa07f4313862906fa184a220c2350446049a1bec56b018105f601c8f1b070a05f2165c1b5021d05f679582b9001d053e1358683112103061c580c0818b16e482a40c1818200e40078889110218ac314862d1e3611847c38f7d0d060e347c5886710964d5c7b9843f0dda2c4c58a8e4b0b723de49b38f610f1a197c4e8817c818300e41c593bb1e3502fe2ac90fe807300e485b80392a86003c22f8683017e11847ad826b0dde0314060853b0aaa15a42b38f791f163dac22085c08183550c7ad86832a6e3dac01e80c0818b02fc01c95431eb6117c0078f7d029e03147c5858305950316007845f017e00e4aa18f5b0ac63d4c0a78f7d018a0b2ea9b8f6a818b43fc7bc84410dde1184341853d0189053e7be86ef05da1184341853b029e3e2c2ac856d1ef23dac220938912b62744a90414f8dde0bb4135858310963dac2ab8f79088215da081c55d21fd03169c4810312ad02fe22f8563007202fc00795431f26053c7dd80c50afe3e82062c6ef05da025c341843b007a160c7e68c531f6a14f49c4895712c2256c4c288ed13a20df406287211f2e17c4780414faa863e4c2b9849f1f4102fe007845f007215fc0a781e12a8602fc1658561093e40522b0d5430f160dbc24f90228597078483e878b06de424a05fc1e10d06550c31386290c5a0b2c806864f20fa09ac04b82ed0dde15ac2208575124e238c4e69079092a18443098ee910820764019871b0ac202fa165d543093e0b2c2b587f9275a06dc80387ff0b75127e01e86830ad6030622886ef05da025c01e80c085971a0c2b582cb06de408a165c1e1202a10ec31386290a864e244ae89c72a921eda0a7c57f001e1a0caa182cb029e405c806843b18a6405429e938912ba271c2df878b093d16feaa185bb8722408a24fc84b0f6d053e176826b0afe003c341954318a6053c31885bb20fa11042ba89cd093d16ee007857f18a6053c31886830b7e16ec1c890f10f2a0de48244631801e1ad4359839104ed16ee01e843b0dde0bb4135865f122a4c8c47389572a3a17e49c4414f8dde09ac34185bb0876160c0a790e30a8617063c593b7271116ee37782ed04d61a0c83e864f0b764202165c57f001e1a0caa18c5307220b2c806907d0c9e4204849826b05da1bbc2ddc441109615de3c593228597550c24e82cb20461ffc1c29006859716ec2df86ef05da025c01e86830c4e1874314862d25fa15dc2288849108a1f5c4ab896112b6248c47689d105960b24a8e8f8d1db21c7421085f10bee03843af8e6d12f2521a2dfc39121f916ee176803d18a6160c871878b0aed160e21d854918624c5c9c445778dde09ac341843b08a2255c4ad891513a21b4438e445f8072003c7c3845f0d0e15fc846445f801e00e47c3950f21d6550c80f845f0c5218b425986e90afe423401e8ef104d615da2bfc56f2a6d117e315862d0d6a1acc22f4577888224543ca878b20860df488745758dde24543ca878b20560df484945738aea54da2b1c2af001d127e846900d0dde548223fc6a900ad019e25f80668183189c314896112b623b423f4039893e0304a928038893f00e42b580c088ff2744062872103b211a6420861488bf42c49de8ffc86df07fc31386290aee551216fc70105b907862af90d683331ad43598f8f277a3e9a098c1b7021d030601c8f73026203047ba84bf1eea02ec0078893046a2204111862d05bd040e1b9838d1ec23e2c1369484818306647b5803d001e1a1c228895b13a2258447680990c4e18a431681030c26184485381d910823e1c06086ed0ac21c62081c1991ed600f4007868708a22564466895d138e2584476809908c2179431386290c5a14ec2b485551f163de43c581030dae1edc3ae88410a12185c08081d90181040e7b5803d0d0e11444b088ed12ae232404c843f08c23aac313861d0ffe1ff424a8ed100be3ec423484c90b0216ac32886310b8a170c5808a45260a040a0ccc4870331071631386290ae607120cccf75097e3dd40cc848f1da1066605d8235044618b403e88ce82fb1d9438c4131801e18b4315817c8073003c315862d007206647be8f7306de04c40becf6f277a120c7ac82a91da104c67c58f7d1ed61524342803d08a6255c4b180990176088c115820308fe12ac37a86f10cb619642538461119210fc25f84c91eea05f4098846900be125476841318a921a1401e845312ae117c09888c682fb3e2c7be8f6b0a9218a4285857b1c6104c60be85490d0a00f4229895d1352271c755862b0c3a18a47bc844926ce3d8409881e10fb61ee20f0c5871336265c47889c103c218d42fe447f88c21524342803d08a625744e38957119210fc755862b0c3a18a42dc85bf1ef211249b38f6104da1e34a6e87fb0ffa2454378849f1386266423f85830b0e0194233447f8c4e18ac3168e670bd632ca230c62b0c5a1ad43598f59277a3dba1b7c00f06de3de42dc84871eea02ec11a82230c5218b423b848f1ede3b44090954686df110c04c843f0c5618a49b385571ec24ea4299826d0cda))))) (q (q (q (ReplayFast.packedGroup 6 0x122e05080570c4e17ac71941af8142015c0ef8fe30d9e0714343845312ba271c0ee8ff108c21e2c6d887b9032a15fa050c05703be3f8c36781c50d0e114c4ae89c712c223e40ee8ff101423fd42b490010f16189c7ca40a180ae06640ef8fe30d9e0714343845312c223b44ab898512c607747f884611d6218a431680a11fd2550c25a90b726ae3f440498ffd1e4a0bb40d740a18c4e1874314862d0b72145c722851b1c4a19643c885ab0b5212ac6258e490142091c453952883bf121c0ee8ff103be15b4800878b0d0a159c7fa8199087a065c314862d1fda122c7f49543013e3f44792826b096642dc3748ffd05da249a245c6290c5a12fc2dc8e2483bf07747f8846100ae0664314862d03be544c2438edb1fda00d4a9b8fe9097e122c72d86830b723ff48538ff48917017c21e81970c5618a431684bf162e396472d8fb10a1e25b439c80110946245a0efc1dd1fe2015c0cc843d032e18b480086850f16121c7f695371fd212fc58b848f1db6077c7d886e91115077e01a819900be07747f8878b0d0a118402b843d032e18a43168b171f62396c4b687390022245c04984a309763fa20eec05702960664118862b111e18a431686cf0892142c9b383b503ba3f8c243848f0aae3fb487f93a90a66077c3398025076e12ec7f484bf1cb236fc3f1817f2802161a0eec62b08c2015c0cc843d0c4e1b3c34381c503ba43fc9d490010f0e4fdc6d887f91f9d0776229895d138e258447c8957125a18ac314844926ce3f54136850b08c23ac430e85550ab23fd4800878d03b911863158629025e04b47f890d31fa90716020804301823e3a02bc2af00ae1b3c24581c50a76052c313862b0c52160c2dd854f2782118480045bb8a76189c31586291fc641f4230c5332752007c33684608b0714ec0a582310c56223c31485bb1fc6160c83e45bb8a76052c118862b111e18a42a793c12002160e22493672752077c1d8866d27550716245853b0296224c118822b111e43fc7da8ff104de1a9c1c38583009201b40e24583a0b60af477f448b80ae052c2a285471f423f8c849848b070e3ba415e904e89171a9c137850b112608c4115888f009201b41c381c586f603741d881490cfa4d3414640578332015c354853b0cca4ea435285bf02d2123c0e240578a76012c29d81990c5618a402b8583259e07146b98532838b122c77f8547038a3c5a245c53b2a6e08d411182b51e423eb47da84870242122c7d745838b76160c2a08fb5056a3bfa2dfc5bf21fa151c87145bf8a9a150487845bb8a7643fc2c1854d1f9a0ad478b45839f760ad478240578a76015a0efc8810c4e18ac4478c41104216d20eec9a327ee36c43dd835b03ba077c63285f71b5506660cc82bb0b7d15fe3fc93ac8aef1a94967456183f6529a0ccc48303320abc7d34277882e03620cccfe500da0664330804901ba09dc1bf857e84ef3f941db8897046a08c4447837305f20ec419141998d9e195c7f2827100da15dc0cc93cb0ac2160c2bf85bb1f4e030402493ab289a0c3c1bd82770ffe1e2c1b083630b821a142a387b920e2277c22186a9254e248c017867f05c2024c16786e90592403a2e0c78b0d0e01042a293f68b7715dc0cc85610c6115de32b8fe500da08c4447834f0aee16261d882928aef195c7f293ab0aee0abc7d3838704ee1a147f2878d0ca624c44af848f20e201046d945778d9e15da2b0c6570b810666315862d0b75065e35986b5032e193c24785bf0ca20662230c293079e0f442da4199856a06620cbc6b30d6a15840cb853b0a9e151413b90ff0b05065e2b086b30d6a11841db86b10c9a1954315862d0c6609dc40b8589277a120c2df819706e23f522c4c5610082193423086b30d6a18cc13b881708a6255c49683b70d6219543568fe50ca64eac2df819706e240ba0cbc04108a6255c4c2892d0c4e18ac0968db106b606540cb839b0b6a24ec2ac89990b06162428c4653872a0e74817812d06b518ce2b080410c6519461bf84608c6b01042298957125a04b41ad950d1b6118ce32686550c65158635986b508c2193432a86cf018205f40cc8c530ac2010c2c182770a8618ce36993f68b833f940368fa88b7740bc9de8fd488c31ad4359857f08c20af42df45838c5618b47f893bd213d11862e093cb0d6a1acc2bf864d0caa120c84f85bb08c218cc31a858304ee1ffc24793f70c9d160e2e086b30d6a15fc1bd85828c6b1acc35a853b0a8a151c3278dd704ed18ce020848f0c9d170635a86b30afe1ab4118888f076216ec23086351fca170401a93ab1ddd170635a86b30afe16ec23086351fca08c444783b10d5a4eac2dd84610d661ad42bf8635205e04b42df85c1033a1acc35a864d0caa14ec77d815b0c9e23dc2b689e31d9a09da2e0c5bb0c6606642e08881111e1b3ca9693ac8c6b1ad432686ad0c5618a431693bd26de120c7ea8edb08ee007c096819d0c9e36c42a2853b0a663fc2319c6b50d6618c6159857e8b8308c444783b10d661ad43568c4109064eac7f245bf8c5618b477793bd1db516ee35a86b30afe1b3c0a5837d0b070acc0cc457f8c5618b482993bd1fb915de1c0817c8aeb19cc3328736833318ac31681988ae702ac16d4571807243222b0c817036e15c49d6455d8086114224fc6290c5a02b425d417d8182158c7a940c1871a0dfc007837d02fa) (ReplayFast.packedGroup 6 0x3a8689780d922ee04245bc4e8b936e4e6c3b282b7226d15b69a781c10ad9396ea86935b086132de97887ff248926de9108765243d1da624b8105179e1bdc0798769196e26dc72d82570daa023c0938493243e0adc3af4e7f890e049a4dbccb7079648843b587652436124c90f476990fe22343e486e31041125e082838307020dac24b83d9079a0f5c3b483330696300c0f28b468ed326dc24c869b0d9e1a04745876b06660d2c7508769092644ca3b4c33306963aac3b48e7e9d57331c0f28b729d4333640f28b849d171b3c9159245236a484c89c8e850082153c3c6936b114a39fe1508a0c9b7f097c331866126da36fa24bc10507060e041b58e61103e1a6c3408bcf0dee03cc24b8e5b06af095c0478356892f06541ee83951d0a1dac7458497244646bc0208e7e9d1f140c9b64e8b8ed63a3c7458041006a44c2747c493235d3a2e3b58395092639fe91192351cfe4842742d22b248a46d490980411cff153c3c6812d1e1939c607589de9cc30e0c4dbc9b7248239843554e6f93ce27c449a89530736081c2184e6387de02cca3a4e618ed6121c9184b5387de0b724dbc6cf0d561d945a946d38e8a4cd2082c1051a350f8e218952f129d041636983e306fe241443f934504b208e46bb93cd0d3a1a9c44688210d520e2c1b983f508162f241f0810507961c461a58b46820b1c4433186810e764a2c93d91cd24e204143d6843b00824c44136812d136e0b744ab9253012624b448a88c7050e0d6a082d05f2516418493d91cd24e204149344e5b86923022724c0ab031d35ce10f81f725ea063a63ed40f0c7d2f261a58b848def0d241998cc88da70f8c3b2837f0d3a1a9c446887f1042351c15c82bb0da62e0c6bb8d0b065e335c07986f7182a16bc04782571a82049c12684df1ae51bde34e86a7111a21fc4108d4705720aec3698b831aee342c45482a3048a10c44a788ff12725434675837329e60ec2369c87f06620d1c66b8d0b0eb24f349a28d251a82096412988a709c63054640898928ee054c0bd8d310b3634e22bcc41101b110761268d7287c70f8c34e837f0d4e4b2c2bc8681083918d612980d8883b4a241c5837323da49d4020854f270d0f8e63e837f10fe39246bb8d0b0d3a1a9c44688211a8e22a420f8a9515321aa4340873b05460ae45e486d307160dcc833927d251a278c8e7927324d61e3431a812d0dee0f8c20e4e499bce221c449887f111a2f241b9891928b24ee26f3c2b9057645625eecbdd1baf08b408f4dbf824e36ce07a875a9b5749646d3d33f112135ce457943b112131f634e86a710fe22341bf882118fa35cc6bbc25d268935ce36a8cb78692343263ec69d0d4e223443f882118a531ae9a281f701b1319610080d898a70d2c36a8b8498630aec9c64c0186962d7a5eec6630cc22254592811f0cbe03cc3ad4bd78fba201a5e9c4e31a492f3e1a5834916ed24161a48cfe8fc34f1431f473da862063a1f0c34b170d0416096878d0dde09ac3b4876b0a9e010421d884b10864c444ab8961125a1cf448a88f909160d744d689050fc2268c0ad83e10c7a270c0bc81eb043204145c049d98ede201c4f589d8979b03cc0c74bcb9366275c3b74bc985460ae492a4bb981e609440934b698156035a5a9c76d090e48ca592c21b044e047a58bc48f0d552c4e02280d68ff705ec75346358f1a153c020936b0ff6531c31a4b018f1a04b41ae49e38cc619844f14af384a2047a522c12d091528161a38d0a93ff26fc4f3880293c70c6c148801d05b526de18d82d886ab02fc1aa49a78f4a4d324c4c247291920ee443883a92f30bb4983496b8d0a3b324aac89d18011a0e3418ed8926317a4a7f4927aa16541a21bc241086d247e45094cc923352dc8de465b8482196a2c1c5eb0b0520ce2148832922f099c81e4911807a114a46ac40b11a9243e12c94e4920703ec63548f78bde509a31dc61f0c7523ae4538a0c8abb1a542ae42c985da0b22474c8c12689239e3a6905091c7156c9d148dd84aa398246cc2412901233e21d9388919710ec502489784ce26da448c8af12a921260249364908b0c0ca70437d82960df2414c0f526f111be27b846e8fbf18a497140a181423fe23ebc21b044e04923c8c10d022244423c4c32f06522a023b3c01900364f223b0c68713e51d7e6f282ab057244da164c0970dde0b22390c5cd09711c6ea3a82d68e331af435f88988de7181c37943998fba0e6237ac0ab014e4bb2379c51f0de3073c2ef46d1911a221c3d493c88d73089410e820280e701cc11b46b584a203c411b46b18a92153c8f446ad87a20a3a33ed3a70526060c9ff465f8c5a03d411b465d848a068a32dc5eb2831194e4d389888ca31d4433f464f81560b72319c87f110e219a318c6292971170645e906a8b7f097c28381248b774b940de4583838615b22bfc24103d115b612081ea8a2f441479844bb914e53ea259c4bf1c5112ae86895432045122e3c6835a88c318ac31485eb1c75077e3158ca683bb264c4f341c5871a0abc15c83831f3506be453951081431b3c050817d01823e3c1c082b31fb9028602b846103be3f8c3438db103ba3fc40e287951faa06bc80080a1032a4eb440b8fdd05660dec7c741c5835e4004050805703be3f8c36781c50d0e114c4b088f912ae26140ee8ff108c2189c314851b02ba076424595451fe9)) (q (ReplayFast.packedGroup 6 0xab427e831d0cc619842b9944d24950c76022831d1d16031c5f6490d83862434a694c31a03a07ba27ed14f13c6451a0f7c1a90cc619845028c3103de32dc3ad41ef89fa07ba65bc4fd0cc20c7477844fd8cc6198406381f104022fb413084fd0eb530c643f8a05035235dc0828297055e30c46a083d707b20f3460a8d4711d633aa618c333140a06a40f28cca863b21fc12e8d77008a036c745808f01560c74a044bed84ba21fc6bb80f3063a2fb2600c1c1080233c2502c9051a35081e1f6839283df03d46df84fd008a3d6406d41ed83da08140f741a9820a281414b81a905e2463417789e3230d06a60d486b70eb218d4133887f1706349410393cd268a350412984e317a332045c18a9907ea102c67c94831a91081e0d48b830d6e1d6469280e30c4a18d439d8bd1190208f41eb83d9182a3d146a341a98d6e1d64187863510fe0cfc1a58b7b17a21cf40d493cd268a2e0411c84e107ea102c5ba83e10382209c2fb88d927aa26b44d7893f269e51fc4fa843683530cfc1a58b7b0c4a0a5c39d83d707b20f343888bc916e6229421187dd2a1a24e44e083f508162dd441383e0834b06a410381a483d3082c0f44bd1881218d218ec887112621fc4468eab06392f3e15582ad22a928167ee86348e7b0cfc60046b79ee63b045c1833119ad18d65058bcf140a2e0a2c4d3bd26c2063a08ec2e72405041631a86b7020a198c43f8589023a4d146bb821f04b23dcc39e849917a11cf602493b901220fd439e411d893204745e8c927057230c208eca0b10fe2234353882106e604745e883af011e280a5e8c88d10fe282c7b780f3110e224c48c83b1043a2f4208eca0b1ede03cc08e8bd1892a049208eca0b023a379a2c4c6350d6e21fc5e884990b112f4602293451aee09649b989aa8b13041435b86350b12282c08c902d17a230fe15c829f23f52f4624b8a0b13c62f440478c3f0f92386a5e8cbd110fe223441086ab1c3632dc3ff8feca05b488490f82e72406278c15191f28b13198443f888d205a4d146bb84090b123dca816c373111a21fc3538821008a199c33088951126282c7b78e1b0226045c816902f015202ac11b8bcd201e516419f8c3ea05f2254449888d205e398c1d7823725ca280a817c887112621fc446891900da547a816ca0b0232379e8128ff0936f22a47fe46358d6e041431a89b70d3a40b24dbc9b71bce40b688b82b71861379e43f8d771ee61d649e686a70a12223443f8d77268a09644108de7204a408e19e8bc29bcf0cfc19e8bef07962d624edc373076126de5058f6f17ba095c4db869d162e278c4ed8c310dc6280a618d509244126de5058bdd04ae3dbc6188b1713c6276c4db4c3194162f7412b887f111a1a9c4108e1b067e30fc6b989e318620bcc9c791129ae7379c17982e7231118d635b887f20464d146bb86348b13087402780d31ae60dcc00e8588a04b4b6494187652501408e80e8104a03f0134745501d867e3fc24dbc87f111a3fc44db901d1042280a80ec9b70f92280a61fc33b079630fa6f3cde72511403e03a8292a0034004801d157054644fa800c2bb0542494a618cc3125113f4615b829f22513f061ff80da9c370cec19f8e1a962f3f047e846b78d6e126458b4db38cc619849bd8db302493ff612294689d9b02a47664ff9848e24c27b9c33f1ee53a160228e8a962f1adc1bf8b168f2348cc17991788d6f04141bf86b71d0a1e427fac5f71b553a1634d86990dc6124c33186611d0a1d6c07a812704ba3dbe19f8f6e9d0b1a04443888d01e64d2c093821b043a095c12883dd072a0e041b58e85076a0b9c4f19205241e48041f991a90a9e1e34003841b10821eea730c1d707e51e4673086b706fe041433186610f221d6c7b784f901ea10cc09347919fe21e449a54ff1867637da5e8cbd124813fa603c82909fcb44a415191369d5701d47554e6186fe39823c8c4870f211ade1bf86b702091e461c186aa8d6f1e4435b4fd1a41a0b948bf4bd185ce482a3c8c383090e124c35546b78cc61cec19f8a0b1fca1b3c40f8f730eb20edc1e683f5081610241eb8ff10f222f445f78b9f174e2fc45b58b590c4a3fa421187dd02f2209c44e823b05421adc0d347918f2204443278fd09fe348cc7db82f30c9e45e27f6c2e7241d3fa61e6840b07ae2e7c5f8953b16b1392607b8e489fcb282c7ee8fd49fc70cf45ed4fdd881203627eac9270576445a7e8d1391f9f0b9c8954fc185e60b9c8ba4e5b9152091472d4fb7a4660b9c9034fa9848a0f8a7cace05083a3a1a7c0c7dd12a9398e1138e63031d3dce19e832917293dbe19d83291ad93d863b292989b7f13f46df4f5ba3ae1ac48f746d387ea102c67c86d31a913d66056848309ad3d161fa840b08120f3467c8d49190233ac21081c1104e2274786c7dd02f24e12785c723046d2c5e1c18b1680d701b403583b49e03229c123863e820b041468d4ef18a0636fa76dc34b17013b661a58b7c9d632254443889310fe19f475882929d9b07c40694ec186660d2c5b84ebb8666300a75bc825137d3ac60098e8a9d570e8c14944979d561dac24b4eaba4821db4919435781e60d5a745c0a903e2036a3b4c9391871125e3b29230820b041443f84970ed210249a28d7704b23a2a750c37707613a2e7458499136e539c3b58765092a48c2745c7111d163a841e586e31791) (q (ReplayFast.packedGroup 6 0x3b6e5c18d39010253d25e9d06317a51c463888c149db33b6c6a04bc99792351a3afc75f056e37926cfced91a6135d61948d7496ef0cbc667494d929a3eda073cd9f01ce04143a6874f16ed461e41387b3109d2dde8c38b770cc21b849098505011e169435093f9093603c423a520f867a0ca45cb51758a0a44ae04781229de321fc8614e1b8bee31d26cfc87f2186039a6b8c5f518e9353e2f98d1e991f0cc45be41a5834a0ca419d8d70834b336c1978d0e81cf069489580e7020a484c39483291a3d2c5e2f182250b2d069608286e1034925361788d4e90a74cb4a7e41a581ce0414908874f0efe1ca46bf40e7834a0ca4073439990a6323a073c1050732041437080e690a70bc490740e7834a0ca407385ad020a44ac0738853034a141c3bf870f25a617943a791030b4e35d43d9894d0b3a2c5a4a6c89d048a25341404b179ace0f2c58b4d75867635926acc17b1ff9214e07385ad020a1b844294d4fa4da0b8c9194c8f913a3bc44044853820a44ac07385070efe1a8c387887f1aee4b4c0d2874f0cc60e0c2ce85a710a60ca46be4853876e179420483f507020b64194889d1aea1ecc4298e1b13fa054c4f594fb191d2ace1948c2881cf041407381a506520e663a78c2086a7004c00e825101b50d46194833b1ad5039e07381a5020a0b0e194874f033d0a061e489f8833f0cec6b140e7820a45d48958105034a353c194887f1aee0edc3a6874f0d021cec6cf8d81156622743128409079a0fd46488d531aba08ec0e0842302f21f7441394a51382270c43c88fb127208644a3950d0732039ca3f82a106a60d44161819f02a20a026a7cd591a9d4816a4888509ab30ca40d24d4f90fe44ac6bb81050e9e1cec12388a10c3e0edc6be83cd07ea353c6ac8423240948ae41389c0a41f4b6c1738573241d307e19d8329183d488e2aa85e2a2070cec1948d6e834b041488181a50e9e48ac91185ad241948ae2d68c16a447440c2d6887f225635dc1db8105220619843a7825f0a0e481c0d2874d19b2349c21280ed0c4a1b84909859d0d4634ec8c6817b08120fd46418cfb047652ea906cd0d065e33628ffccd5065e34228fbc2af052e4512753c8a11d4d440e082874f2462488a87ad1f724190696082912b24261a8435186e10a0a22743a7866121ea47fc2ce85a7034a48ac1e58245231a0cbc6688ccf02f61f6c3d98a04834b041489586e124261c3c34f86a30cc21d3c350850521ea47fc2ce92d30bca169c881889d18123414681918d07961f6c3d9880313de266448083a9034a151495582af2459440e44e874d0e9e21fc39d8d77076e48d442989fd13d620241579102a46b0edc44e87b31a42333c69583cd07ea18946728cf5207b09fc413903ca3ff04143a791ff24630cbc665522b865e300a911ccff225647fc43f8d7707b23472909c5050dc21dfa908d12b0a0a04128ffd1ff19fd4836918829724bd481ea269412a3ff0414895887f23fe35da902c7dd2407209c5eb89c0a403070478651f7855e0a8c8fb51ff913a1d343a78d1119963464605842501da10241fa83cd18ea33cc67085f7038205e4982518d85760a8415691faa29f0b8c8a74b178f66227477894fa923f463458b486d848e25543d9886d123d47b61a0832d1ac5475e3049442a39f336c19a8d0e9de33bc442951c59b86200a8dec7dd294946be453863e9a2b34642ce8d14a313461c5bbcb7717170cec1948b8a96ef2ddc1978b70a30f0cf41a38331199146060a987b31c3545fe0c883b4a2f309fc50651758dbe45d2895c1050e9e44ac08291778e9e44168828b78a2eb1f2485551678bc6155430d512b867a0ca45c6510997ae070447751058662332a881c2a323fd43d6a268fe90935439e8f782af236d2e065c0833119a9426ea48909aa1b72e141988cd8a1af2d7c1988c6ca18f2e1c1988cda996f023c65b4c2b865230aa861c3d727293aee19f8eba8e230cfc38850b582fe161a858ce4928e92fc619e8bf097af05e447f89eb034e0aec5eb4bd1952a2f4c5e850ab90fe22341ec8820820b40c48248104a13f4f3c31e506389ce418a84bc3d51041421e90782e523012f4e5e98b8296d7320419e8b6aa0d72fac19e8d40a0c713845bd5061867e2f2282fd35128312fbe19e8bee86d30da41c95053a0a645dc1719188a0a70bbc1729202a0a32dac1968c92a093102c39a503d88461f8ca638c38a06340f4818833b1a3540fe45085f3283140f68188df6a0674cb40d35031867e24124ecc7db13b140be1de8bd6a05b142c0a5857a9fdb48a4156916098c7318c15d82af2265319e2f085db03a64e7a631d231055a459a576caed187113f645784fc97ff319c5ff951118c532f64538cbc9eb350a432e4ef1939227a265ec24719793b06455863e91fb08ec47e81a29c37471417191b693b322944ec4de78c0217826dfce6f1005335e7b786f71a160cbc66b4db38086114a6d3c7dd0786201a5e5c8ab179618fa082c669020932de07a84f927f130c60e094ad03452f760a18236929b4c6c4a645bb8cd2199c2dd4a05834e4bfc40149e383220eca3e6c7cd0d5507be3d9880883534bdc61c4105835207bc082825d17ba36ca082c1ef020a2814178918d05de278c14b918697bb12545ee4bed847e27e227ecda70c790c764cf894c83df06a4082866103de0bc41718c31052e) (ReplayFast.packedGroup 6 0x1b4a4c7c40b131d29ee2808260931f1b4c548874b0e9a4f340d0873b079a0fd41c1838106fe0a3c4c792d30bca29ec63b8c8518f231bc6388a998c4a22743d987dd248929ee1db823b14f6336c6948d3519de33f4212862501da054c53ec179186129ee1db889d14f608ec6678d2119ca33d4212862514f9263e86b898f218e29ee0a987b314f52a4e0bc87dd23892a4620586f70da64f3469880e70d7a32040a98d490f660e0c1c0837f21cd14ce0c485328da71b4c0d0923119fd2a3e9ac80dd0092048a544c6f71a3529ce0c88b7e94771e245394a3987620ebc0c6829094370cbc63649e796ee340a369c40b1436305c60988a70c3e039c51d86f7182a28dc9e481a1180621fc3698d77076e1cec60c8a39180a1f744f383f506d6314c603903d1821279e60b8c13114e187c60789551d8209044f38e6317e5286e50d8a890816352a544ca1b147233b40bc8d430c3e039c54f86f71a8e2a749e481a119b221fc3698d77076e1cec4508a891a660fd41b58c5319f640f469d4a8991422a3a50dc6d30dee06840738a1b1a8228e42058ce90e9a348c3128a9315224f2466a887f1aee0edc39d8d45113a2a241fa836b18a633dc81e8d36951708b40934a89913a33a43ee873b1a5e3b044f394a5151529ee8db82972381286e43f86d31aee0edc37b81a10e76187c12388a7147229ec3a6840908160fd41b58a89143633bc6428cdb1a5233f42118a7d82f203b48844a1b914e091c0d080e714fa286c70d941894fb1d346378cc719c6337453e85f7084a03b40e08c5329f24c12544c8a71f6e2a246478c8495131f7421188a7048e187c4368bd7245633d253eca7d14f24f2253dc8a7048e0edc675840b081235246408a778bee2f5c4d89418947321fc7e186d2946b08b409246d3834246240d090db03421b4c5c04a1382f21f7475746d38dee21fc4539283268a08e412986d3182a2d1c51a8a3917e61d341fa840b181a301c60c84e30e8a18fa369d28310fe4d141298239114e187c37b81a1111a1b4c5c18b7116be1d3421283f508162dec5ba8b8701da070441385f728324c144d6817929462dca369d28310fe4d14129821d0472229c37b80e70da61d3454c83c3142631bc53b8a7b19c60fd420584e319ba48446774a13914e1b4c3a5874d0e92223493983b115420fd41b18a892792138c21c8a1314aa29fc908c745235d2a8644692730762102c1b18aa127912a6637b88a710fe4d1411c82530da608740d080e7111a435c908924b25022a565bf93c88da72a5454c86d319014a0e20481a11816435c12383b7114e187c0d086b70e9a0f341fa928116e22dcc5ba8b7b250610940bc81c101da23ba940c1a12502102c863528397ae2dca940c8a7048e17dca0c89b106622f5c663524b866229d2908c33114e53b6e23e8596991f33bc69a81791209263e6478cce8def068437b875d19ad1bde0d08edb0dee21fc6bb83d71d751bde0d086f7131e21fc76d91e187b235da8adc22507e5418e12389549f6f33a4672886d19dd263e4c792109e8b054c8e2498f83423edc204840b20c621fc76d8d770eba0684073838107061af4925898f22b6169c7a2515b8f66054c8f05063881206847db887f1db635dc1db906303422294205915b2496263c12385f7283226c45eb8333198d49d637d8730a4e709c413a83aea4db1c142b9525fa78a201292ec23b283226c44d788ff269e07a60f481a2a4970ccc636498f8666336a2a9c3a90aa6263c4ca5245a94a209c91ac9f7109d48ce31188f7104a267c4e2521390fe3f0a8f0d1ef0a061db48f046bd8d7a1b9a908c1a10ded45a64a8890b27b5456e1998cd4a0c73b6c0d0887f20c5448637d8732a0c71d7466b8fc3879a35da7dbc33319b13d161998cce8ca31d543284edb83421d7435b4ed9838223c2760c89d0f66200a758c01b0052036a731c73b07f2104460394a51831367e4f581ef0f5653ea692c07d2605314e443888d0a421f143d44bd3981e17cc60c4bd195022a0c33f4bcf84ea11243d3867e951f24142048c8295170fd467b4a8995122a2c33f4a8d951a2a3c33f4b7f86c60ec20f7c7e302fe221c4468997127207ba54dc36328b1287612391af14372f5c4d841a18e9e068468d4905848e054ca0793c28343068448248099d62398c7e1471184e609c45e641ef8b0e52fc285834f0f5106860f28ef1034216b43a781a1279a1c443ac873b179207bc5c18d25048618940718f44900b2024434880483df1d3c3888bc9279a286c1b588a506964f341db8887111a16745e88b7f13de1f6c0bd89990b0e142c1c187a8834306842d481a10e9e314c76c41a18e9e1c4476c875917a61d5c0738d9f03de1b9c0d08b8301021264249848d102a207c5e7915b226645a42a7838b224106863888d9f10fe091c76089b111fe0d2c455881f0b464d145bf825302f61cf40a981a1056e31f250dc74f0ea61d5c0738a1b06962a5c54d93969437287450d867e98a71d3c3888759048e2f4c5e491af136227ac45383cb0b363b6c5e8c34b18a62dfc1f0c7db100d07be205874f0e223b643ac8bd310fe07bc2d183e1170634e46a4808102f63a9c1db934504a62f421f0c7530eae039c1a58a1d143619fc3e090aa83df1d3c3888ed91b3e091c3ac8bd31792229c8d789b113d60f2c0f7886d1a9107be1f08c5303dd)))) (q (q (ReplayFast.packedGroup 6 0x91c9014a5790fe15b46bb83b710f224ac073873b14ae1d3490983f507060dac53b8ab1156a36846c08d531aba4f24368889d0c4a108c3ee8a1b104e142c6c389c118a6265c1d48d9094ef08ec453890514ee355c55d8ab91b1a4f243688bd70a4626c432d8d9a94ef229c11d873b0bee50644d889ad132e267453b8a9515222f5c5514a95914e187c55391bd15492a469e486d118a6142c29183a92a0a363a53bcbd71aa1295e11d83b71b3a369445385f728320f344d88bd71aa915b643c892b0342039c43f888d14ee0edc1e19345043a094c2b68c8720a2296452b8a948adb21fc9a2821d043608e40d080e70ada2a446a98b891aae229c05e83f5086e07046a64a918e922254443889310fe223493983b107664e9c5e78b7f2792111c50f85e3017a2abc0d78ab494ef24ac0d08a7708122a2253bca9103421cec11d86b70e9a0fd453b8b931b4236046a98d5d113a209c31280e30846480221bc5f720be10da53bc8a704760cf45cc8a7717112a4635b84090342039c43f888d07ea0f34540934524e608741d88b7f06e61d9c9e4802901a6414a546c33d173115b66ce8da5172a229c2fb80bd28320fd44d7856d1abd2a2619e8b60920b229c4824a8385ce462a540c70505b129ce0a985ef03d1290e00e80fb28e928ee6e188069437227411d81530f662a4a4f3c3cd27991fee3fd8e109257068449588790e9e3fc24cdd509232d263e17882e323852416482820b131d24ae0f2892a931f054c9e8493b8bee4c12495c87903421d3c8114879867e06823dfca4307862af239ed1af0fb6522a37bc33f06762ba2369c27304e209d4a6b45338e7a2daa1f2d06117dd0c5e19f8bf083df0cfc7f141a18a6616cc0d086f703de21fc29985ad23c247fa0f7c5330b52302c54485330dca1bdc282877f0e1e1d2c3a481a101ce21fc446824703de35dc41089e7131e1eac3df81a5114217cc84d41ef8dee266c1238a890a66187c3a5874d0e920684073873b076e28ec4f3898f0f82168c36994f914e6109450d83ff065e340466f8cf101da1f8c0f7827f11de24ac61c8317038e24ec49e83e51a0e266443c85871142142c3ef81a49437091c1978a1b19be054c13f8aec94e706849188cc894770f64299499b951214cc372874b0e920684073887f111a266c6bb882114721e744c7499b87a214ca4c7c99b17a11bde8bb8a888da734141978cd08a6714cc2d586d30b5e14ca369c6f70da6068490646d38dee06848ff85330da61bdc68981a101ce263c53983bd034222345408913147529f60b181bc94e7039c0d085330da61bdc689898f14e629f40d0824d14761f744aa841703492a063a587490342039c4cd4a7d8e961d240d080e7111a244c4cd4a7381ce06844c78d711b5528ee1978cc69337266c51d867e93370cbc53a498f8e961d244468a81150619fc4898cdf07822234540874b0e922a0c33f89130c3e1cec4c783ff1336105c687499b8f66266a4c7c88d15021d2c3a48a830cfe244c66f88a718e64f0c4d88d9f0b4a3412489c3cf15351d6e29487a88def3bc429946d38a66068443f90c319ad14ce2998c0a8c1b08fc4fc89131d8114ce36985a7034214cc90684090da61bdc2998d47279a0edc69981a119b21d3469380ed0c4a1094641823b02a60f341fa8ced14fa33ea299c6d30a661d6c544850701ce1d24969860d0e6e263a3adc75b14e5266e44e8cc919e2337c21288270fba27fa4c7c2010efe1f0e24c81228eb7102429945538cda19cc3ad45338da6169c4c781a101ce221c4468a890e9a154c29983b707923bac9398cc9150631cc68093c9084a03b411d86250f860d8c5bf93130f5205cc682850b08020ea46788ed9133514ce2a986d3131e2a240d080e714e614cc63a92d30c0217943a68a8d02a62a7c5484a8d84761d2c3a687491a06333c6908a8d19ca34b420f88a901da18940bc81c311de367c2ce8d2a8a67263c544855314e6068450d86d30a0e2a740d08a3b25a618042f2825f01ce054c2998a9f915207a2299c74b110e223454193c90f860d8c90387a9076a06442994a9d8342279a0f4c23b03d210c2548c23b1992340466f842501da18940bc81a311f630044704a73834246222a9c98f15121d340d080e7110e1cec4468a73076e0f247758cc915022a0c6398d031a1e10949e481530bf21ecc44e8b7f06c608940c88d050fb648cc2a98d070a16106c2f1878507e529ce0d0898f14362a8444380e70342263c3698a890e921d2c3a6823b14e62a4412f850729be106c54f8d0f1a6a33bc454843102a62a7254fc23b153e054c6818ccf1a422a34672841f13f203b4312836502f225441f981bf04312a7e11d8a9f1a0633944fc8a9d82f23d62548ca91153a054c54f4a738e921b4c0d080e714762d1c12f92d30a0e1794a6f81a50e961d244468a7302a6340c5468b7f02e608b4a3989b694e708ec3a58749110e22345398a8d16be2dfc1b1915a94e7227411d888d14e52d7e6818cf522d227e25a3c88d034228ec11d80e715222a7444e815314e71ecc4858e071506341453993c89437286c6394aa1910e06844c786d315121d248c4825f25a6141ca6f841b06d60fcc0eb8618953f227411d87b312162a4c66f4a9d9a06333c19a8b7c9523473c5c3490b82a609142fc89f903d3253c4a888ff121607a24c7c98f0b4e) (ReplayFast.packedGroup 6 0x1f3c1b886ac8637105418d46ad87ba45fc2da41e982a607a218dc31b0dee048c0f5849317dd0c6e1bf8c250926041437b86ad06361c14565431b820a1bdc690831b0342445c17882f318f11ab661284931a46041466d86c70d5a07aa691c1051a420c6c66d4d21820a1bdc5654d0190f236ac7264cdb99b6498c920829b22e1336e66d9139053a451a66dc2b519b533f62c5814893db27b489a4cf7814636d2678d46f1e3904160829120991f152429e916c98f345f4154917293db44ec8989111223227b48964c2582461bde20a86f70a0a2a2c53b874d03d61b942d4877f292e168c24d8c8f15711bde6788c250816223420b8401082a07ac66b81a117de1d4c3ab80f30e2242c437b84930cfe2a2c5bf8c7899eb46348fb8fe499e3102c20b8401082a07ac66b83d10eae03cc63c90b099cf1a44a014ce3825e1a442a18db099bb1a449214cdba3fa0aa49204cd1a38e47442a191c8992b0f1ca9a4c8f912a224c35a94e8991304bc2a28db0924b271c4924c79a9d20a4a159cc89056644dc89482a7225d0ace63c82b30532451263ccc7922ad322664482bd054a0ac48fd4c89991247cc154921e99130ad414d9252990f03cc9034c858d8e0a4263cc29d227d31de01b936a98e3156c55e4c5398a6153c2a2928498a749fc2a39276986330c488f91230a86449a618cc310a9e15148b64c31a2c6151c8ae4c2f8b2e16d2616c04d0abe2af2615c0171ec5309e3c587ba92df25bc2544c25882a04124ecc6d513b1308e05480da98430f741b5917e92131d449a08ab28e0b1c144844a9586362a525afc27516bd1e9e020854f26d5051e3d38146983b1a349b447918f220bc48cf82ef0f212b2e48f81a095132b2c5444c1b910e21fc98c4c11848251c2607c5eb1c6130361e18a92980338d42fa8cac95132a7c5444339848a0f2419c4bf78fb6339a529c019004e036a3dfc7bf14a52fd68f18bf18a864752520c1c30bd615fa3dfca4107921efa5f7c87f111a2f8e3e3882097a32af43d44baf843a08b40904acb953e091411f8bfc9547074c5514a539596294a291c5230c352e4e36784df0efd1f8645387e109752e463d985f31b912e268c8810922a92e1e2fc943e9707227499a4b818c06510a575c8a915d528063878a0096fb525c24d4b7b939221325afcb5f005d2dde24a877e8e7b1dac5004537914e1cf20a3c1470a6d2dd60b393a486d30ff41b44b738fba0ef41f1434d8436192a19cc7db07c50cd619a8b7317210cd61a68339066a383a1a6cd67069a364a5b9cbaf066e2f8a5b8d345043a0eca58bc887111a2c5a520c7bf077a2902575c89d1c312b2e57583bb15952dae2fb920496c31a7c3974b5f912a224c09f8bdc9297209ca51894a968f22a42184aed8bd637ca574d4cf1cad2af609e817095731b1423a4aa39546178a559c0f509ad0f8e45483e295471784292861a954322a47d44a9f849a09041238bf6953b0944067811e953708746eb418d81e2063403d4a9984ea19fc1b3945e951708745454a89987a08ec6504a7d84e609bc18648799bee37d42708dec8e071c0c25b42c38c2e15ea053c0a9014e08da0f5c1eb058621e43a781a11de2282a43cc2c303d621fc86191888af315e439b42c383420cec43c82c29013453c89c42c390fe039c0f5808f05862a2435e8a7d0ebe095c079811f0eae22544498df707a6202253ec87f14fa335a54ac70505b50b0e0f5887f14fa0b0c0d0419f8652067a546c49b0b4a11d2544c25726b229f408f80f319ad29f61eb8d76947b02cc11b49c18652359a495d2e514fa00ba195c7db248907ae0d0892b03d60cac75d8c2a86570cac4e081a103d624ac60f887f1aee4b4c2f28a890e9a1cec1fa840b079a169c1948c23185e309460e8a99183527060d0892b03d62a241958ab310fe068460f8d7713820edc60f840908160f341948c2f17ea309460d82411f01270643f81a1183e35dc1db83f508160f341b581a101ce0ca451e8a3f2792314c4e04a89865230b24e0c61f0342039c39d88a7065228f451f8c2f184e307460d93c90fb610844138d9f138107ae0d0832903d529de10d948e94371d2439b490988020b62402c4df024d15b61e18a1a83d721e44958d7b03d62a221ccc1530bf2228492e41eb94ee102c1958a770ada21fc6bb92d3070624ac3a485070342039c0f585a70e6e1dfc36785e5076e10241bf8c95191a1ecc1cc41eb94ee15b42d381d9065629dc2b685070e92039c39b877f10fe35dc96983830bca097449594df03420e041bf81eb123e1d9c75880db004e4f220f5c23b0d9e0edc0d08887111a0fd41bf836b151a247c3d4859d038202ec28581eb1212265c4f583a9100a36543d98d82951b35848c08d5a946b087451a4a779256067c0d04a73879229ca196c3c912150cae19581a114ee0cb45a74a7792563084195c32b1256462453b81a1151a0cb45e24a8d92560cac8c48a77151324ac6be432b92560684205832b15120d046b14a89865624ac5c6432b8342102c195832d175529de0d0832914ed2a0606c891e94ef1024495856d279a068454483f507060e041bf8a81151a46042d38a768adb0684194856c952317ac0e193048adb102c2b64a77867a2e3a52bd1a905ce46d22b6c92b10fe1cec2b68d77076e295c20483f5079a321c64a8c911912108c3ee889d0c3e)) (q (ReplayFast.packedGroup 6 0x19943128621008e157c09e93b5005e173404984a7218941862a190b29f7f418488086a31f7d197e080865f00b601bc31286230c3e3ac4275897b119211945f7d0a90d3a3e9232fc1010cca1894311861f219e153c2a18bef1d6213ac4bd897d119225649bb80010cbe119434e8fa51ea2238c7d94bef82021a04312861f210e2fbc22850cf82021a0443450b388a6508428a5091a1ee3d1c8658ae521d1145631086230f161452843c0430cbe418634b869d1f8921a6312861f09d6381c226465f808200f402186690cce18747618fbf1e863dfc351811702264404434933d026e1dac80d945f05ce346a0d8c78b1d6a19a433386210c46147428a812b025e14ec7b4804d03fa00bc06a8171030606c432f46538c42188c3c5853f20c2194c28a50618c42187c425853f0bf511e631086230a861e2c23c8454a0bf010c33286630d02417c79982f51e3a24bc48d853b0a92153c84a90a31eaa3db282fc6210c3e3d2c22a895712ba258c4d4847b212a2b948518fcb909617ea7a5c5490a9e428c7b68f15836a30b223cd4210a290026004847888f7189431086ed094911e623c8f4b220d002623c910712f6232448e90b3001211dc848447988f63c54312861f08f2259c4bf8f89822213aa23cc47b1e2a002484886250c4611e223dc009212211ec248910688f73e244bd88c90012424448e847b21652476312862312393e267a58499220d3d2e30f8625063d00260048f8900821894311861f20c215749bb84511f9644343268687220e120424c90b31e2a4eec2318f4b12ce042c82f50618c4a188c30f895712b223244be84e90eda441c2408499210d15be04c84a688f311e4830431f8eda13a2004c00921220154312861f063e44342b793e90d36441c3b184e912f62324311848f08ee3c54a8b90b2a18f0f248e2456f801215bc84850879e2a4186859904780be119218fc009212215bc18f502183f650b2758c6250c3e15745f7ce0709d500260048fcb0c4a187c2ae879512b225f41a584ea8f2b189430f8eb08013189431086230c3e09bc02990611e962fbc883868720423c543b684e912f625f44648963130a25642288003000a002425390b3219e111403780ad005e04f409d90ef208e1e5428e502197de0aec8834befa0c23d2c02993650c4a187c17082fb0612408488686ef0ed61a3438e8bef09d14186029810d007a189430f84eb130625f4476895926ee443469182e105fa3e34810505f92fe13aa828c79506b513f612684fc9bc310ac3f588989b231c9ca304c1b917e50cc2838d911bc24cbc970936d0dea306c3808736a07b039c9704fe9a10e0bbc171918e852b4b4414a43f187e2535276cc74f25f63b641904a7b94f61d3c46086410f0240f49e6874f0c4e2304213866b0dfa1c0444c832125da0e947f4503d94f61d3c46086410f02219497084070e6d3c2e78592fa9fe30c849768fe981f60a4a7f2c01d01ee0a4c97d4ef18f0a3bc425b4fe385fe03623cfc7a30f3e22627dbc7ed11321e8c2cb4fa98a7e48927b1c5491eb3150c91b4c6586163192778c0f725d93bae28087829db303dc16e4eb18aba381c2744e638d860a4a70dc23b047a2d3a708d2dd07d5383e44e882728fe4b744274e0792fe256a3cbc7990f2e22626f3c0810b56317a6f0d433117e141ca4d8d908fcf1cb43bf47e58fce1f9433f4dd788b6538a6e1c2ff286536f645f87829b6b22f46bb4dad869237826cfc8b707b22f8a6cdc74d09fe22cc128944a9b2b09fc1cd4d9381ea20a427f9448986b23043a684ff01ea4b843c08c35139514be29785e29b2303cc2df46c98d9222626c7c53d0a924b126c6c7a5005e4f9c03683249b130a5c1559252864f09c41934d838bda14349614d81830a06f26b8c6610cd61cc26b3c5ed0f6649826b0c88710f61e026aec6df0db220ba6adc5e50c75057e0e2800e82b3057c00281589aaf1a5c33586fd10361b9a6aac8ab1142387265fce9b1d4a17c465f4d538bce4be2616c1fd185930763878c1c95d7229c5754d519062379a5bfc7ef16fd244e3f789129a9b20c48eb49e38fea278a69ac6cd1fd13406312952882eb05e40ba4c519a0231446fc4d0187720f1c6de4c51878236a260dc0450232234406d4bf198362fc46fc4c1b878e0f2c61d4bef92fa273a18dc25f0c95041620a831b020a07ac24c8bee97e30f14628486982321dfa356c0491a45041620a86ad020a141418d870589321dfa356c31b011e04143a78d2d0816223438287c710be4b4c35647058636123c082808f0e9e102c1db807d10ca105c1c092d3151207ac2d485a307a206846ba8351183e1c142fa833b193d1c161a88dab13821c140bd88fb11fe264c4d89419193e21a40a9858717e247aa082c415020a1d642058cd6966f0cec43c4105882a0412595cb31166e14345954105820a16b40f54105820a0c6c24c837f092a306c1db81eb07b20f44443887f112624642f290f51a020d2443c4d3190f20d245844d29865e35ea693cd271a5134b60368c849a57221c4468597044a177a694d2c50a8a47ba693c5430a9e349c14e91e49a4f150c2a791b08f7b1a44020854f27ea1ef2082c4150209348e35180dc8def0cbc1a48d8886370c6c37b8d218a0a048a66dc97d139e1c7a63cc36b07693096079811e95971b1c1474705834e05e40bd8dac8d5b) (q (ReplayFast.packedGroup 6 0x1a8435486818d023f1234dc01f02e11a0624782b51e1d197e23b90ae8c1325ec464891d08ee3e922b7c6250c3e1d8c274898312424c7a0d8c0110d361a8488084df0efe187c3b586231c7e1674726407f8eda13c2008c011036201fa298c6230c3e34520d8c6a31f3e1a5c157908480ff01fc00880090c4a187c8458531036225ec76241b18cc6258c4c2847b20ea02b45729349097241ec2e981b08a63004479780112116189430f810d09d6260c49085310d3a4c7c7cf45318022422c004861f0c4a0434275897b12c611ec83a898311da2614464807f0cc64214355891d20de120c77389e5201602dc390907b0a2a151c1c58f6880ff0044004807f210a1a5c845869d1f3e41fc42585308abf0b8406c45318c4a187c3b582f119b613a223cc04d1ed101fe008807f00110d66026902081271674719407f8cca41fc03f908b0d460abc7cf407f8c4a187c3b1865309d241ec4bd8981119226a448e8c7120de15344718f68802300243408011012601fc1ac804108f215242268957068a261428a44798cca1a0487b8f7b02b225ec4be88c912b2247422690a30a86238c870435980fe1a048308451068b255c4ac88c912fa24740ac90f721d242bc2a4858b042d0566312861f0ec613a203fc6a30d0202944ab88c9123a01fa052c55d089a15247dc407f8d46029403f8fa4814b1a0435180a500fe3d8c0ac8fb2814b1a04312861f014a27cc4ac897d1f110bae15a8f1e842f188c10b8e2e814b162c10b80a48563169c74842678c4a188c30f85a71ccd085e311861f0b4e38f2052c58b0c46120c71785491e05024e00880090cca1a04312861f014a024c01e906108a2255c4ac88c912c625f448e805b09d21d8c13386a31f663e9410b8faa84cf43a485790cb042f17342c585550a61024e00486810126150c0acc5151316257422640938012004405281590cca198c34086250c42024c3518fb315ca3eac2aa82171f4a24744b388c912e6255c253800308a1085e31188e30b163d442a78e2e8127002400880a502b2179431286230c3e085c48e80930a9e4c444ac897d09d21d8c87490af0b16155471742178cc61a0431286210c3e259c464897f12e6255c27484510ec6000c253909081271994312861f012613a43b190e91f0a238c85740938cca198c34086250c4225ec4be896312b21d842288003094e024c10b90bb11c6425210bc66315ca42740fac4831df9056633286810c4a187c78f86a31e8e1d8c274897b12fa23244ac8135923a4c44226854315790296008807f8eda1e5202dc6250c4215ba008c0090cca198c02d81f50d2e1a74434895712c218244b1892100223c3c76a847b008611e47798efd0b9a2b942af8ec9122e3b3a008c95912fa255c4b186630d02189430f803720c2197c23d84eb09d2042c0088f1f1f662b947d5401180fe0042049cf7115ca3dda008c9611242179447c8875041e08244358011112e0ac438b80810f7a3d3c0ac40118c46255c464862508ca04044b1847b0d0200dc83089611242199400882b10536024c3c683451d623c741708ec317de02b405590108127250c31188c90c4a11944908267125a10ec340887710ea21c4107821501263c74175871307d624541ac86bb127a0e6a049c62311921894232892112c611ec340906108763c74133887710ea083c10a821705d61c4c0528915118e04d44dd40118202188c464862508ca099c4b1847b0d0200dc83089210876199443b8875041e0854158829b137a3c741708713122a1e3446b801101263ac45f78ec39e763d5479b4eb19eda3d947af935f1ead2fbe0fe94a6957b3cec78c88e31e650d164b08921068905662a7815886b31e341ac48698d0227cc7878ed500864dda304c95d135218247878f030a9231c2304c9571192199434086250c4600dc83086090a92153c8708f7b11c6411c85146098d02182232fcfbf02223ac20fac6811e1207d487985490c13044443441f58d0200dc83090e50cca06ac2af8f7f0a9e15542fe41ab8c4a188430f85cd218a27cc4ab895912c625f423d84a709d613a48808099014604043ae8f4320360c0c06c86090e69016e00486650d02187432f81ab0e1e016c76186ab00922fbc29d85490a9e150c8798f7f21ca06d49da8abd0b9e07d4a494bef8c4a187c7e5844c8bfb1884311861f1cf21674740405b8356199434086250c46421c02d806f17de11344ab895d1192258c4c289a908ca11ec28a8c71213a42548518f550bf9157e2af93b497df421c037805b0d3a06ac31286230a92153c2a190b312ae23242328bef20be4272859c55d26ee3ee47a88fb3007a06d46168f1ea10f197c2fe8047036a02427aac55f1ea917f60d5869d0c4a187c2fe8f5126223f2e4ac897d1d8b1dac2744c718c42187c7e545fd83561dac3ca434585d63c720d5c65f0d023efc02190611d6215743ca895712c2258c49088c90bfa1a5c8748c7103560d147c241ab9d8a19a433386250c421874023813d005e024c25390cb016a02c40d5809098e31894311805b00de119485745fd9f7e15744ab88c912c224843128623068a3dfc2fe805b00de119485445fd8d02010c83090e5027a011c761855d12ba26a44ab89630cd2199c31286210c3a187c843802f21e6024c25390c5016a02c42a485fd035607646384345868a225a843c6690cce) (ReplayFast.packedGroup 6 0x123c84286910a86418428a80010589099687282b121521894311849b1e12099402f8515058b3fac23242b188ee120c2408f09210a4394142c0370d2241820fac0310c42188c71d404b888e189430e86231c462be47178e43194e12bc3d98e410fca16c462481530096194426d82331131012e10486230f520d3c1b294d11bb900c6025803082b302d425c40a590ea082410a886b2601024e44684cd0b2d01fe1e193131b8d012e2ce859b00fe12c400480110006024c02585cd09be04f42a785431eee43940fa8f3b088e187c58180a509be0a14235849902b10a1630f937509323bf20fac1fd009a186c06a80f508d6041426d413d8c3e38ca051c30b0361012e2ce8009009604f400480110006173405182650126111c0fa4265a836123487285471efd07d623585a30006004400486250c42188c26f908520f641bc24c878b1dce017c232896913161474099902904ea02942cb822d0d7a136a0accbaf0b2d04f605180930006004400484df0b4a168c025853b0ba617442e6844710d6188c30f846b1f22538c473822d0b2e1fb43f893bf0cfe006413282751682285c5278ab1158a11641f987b50f5e2834805906f15ae0a1499882c51115028e2e6859d0b36028a052c6bf0fda19fa051c5a30c4a187c72e800310d6137c74485a508d6316c7c894e31b8245e46c34093806212bc03fc0090097189430f8e270b3218042cf8e211c5a1ecc71540318b3a188430f8e448007024c03f804b0012000c01886210c46028c83a815912f62614052907b0f16145428e854702663da41ba9028814b162c15840a38ec611ea049c477009501fe02584770012000c018907f0012000c018884b00961d8c00886250c3e13a44c0897d090626a44e78ee7056a31c438f8f9f0a9a0b847b4806f80a60372025c009000600c43b186250c3e012c03f906e8097000c3b1806f00120044312861f0126012c274897b130223244d4891d21463bb4638854d056a3db41c58fa48127000c3b180090c4a187c29d8557012625ec274406f8012000c0188011014641bc2b3806f08fe15bc7d240a380061d8c312861f00ff24744b3897f09d101be02592cf08fe028a018c7630d0a056423d897b12fa23244ac891d262211349bb89f30a92150c018803d0bf613c4226854313e601fc0fa80ad088e11342a489f32622162c15880a51ef63c0c137813d00de00ba158c6210c46173471d407f8a8642747a58eec80b71884311861f056239e2001c00300fe016a061c65109aa136c05680fd005d024e4648985123a145484e407f802201fc29d847f292e012c04980a385d63b22049c07f0a7611dc008804b08fe189430f82af1daa3e94085891d09d625fc4b3407f8022188c30f807f27d2169c2cd8e3c80ff115c049405b80060044004805b21ee028c03f89870e72247432f40a38a7615349f480551f0901fe004851521d2155c049405b8006159c23f86808007002434286210c4601fc00180c3007a016c8308451219643a44ab80a3119243dc48e85cd215e162c71d40c380fe000c00486850186150c8308515006e261c7878739123a120c85740c39e8e43a405190f70aaa024c2a78f85185a06dc0da9067057a3c3a049c61f0126085a051c6850bca15241a2844c8007028c0048003094a1bfc312861f018600dc021803d063e0c243b684e912f6232448e85fa863f1a14312861f1e3e1db4274897d12b21134052854315ca3eca061c0090d0a189430f80c280071a14312861f0006030e18f845080071894310861f0006129c0618970863f2564061c97d063d016e01e80c300b51296342830b1e6e00f425681359c0e1142051c01100121894311861f09be14c405184d909d613a4080875d0e66448437486730dfe129406c8135017a328ca4a8ca6894b188430f88d11a9a391209ac6850c4a188479b84a512e2258c39c89570269136634286250c4225ec4be88c912c6256448e845113e64c442268031000600f42a48543094e136439984f10bf650b405693491b36035a2fdcf3309063b22278cf37217e42ec7798f151ee1136633986ff217642544718f708147002434280110c4a188430f87370e6a1ba433986ff0eba13a44bd897d1192258c4ac891d094a4c4422690951ee2150c47190ba80ff0044004908b00fe3cbc05182af095a3e7c4c089a90a620b948058ffb1082188430f838b10ca3da483f854d0bf512b6312861f0eda043427840a3855e0c1c7cf407f86161b3c00884df09b201fc39987371166028c9b186250c42187c9a48d4d1cd9028e3ae86cf0c4a187c26f80d9020213c44bd8963282a211480580a320ea50b4022804f1dce0ad47cf40a38c4a188405186f9095901fe31286210c3e1ba437f870120ea402c05184ad12e21ce44be891d20de17f406c810100fd17f63048d4d0bf9182631286210c46187c748846b1cd917f6312861f0e6a1d7427444d98022002431286210c46137c30486e90cd61bf437d86ff0e0241d480580a3095a25c439c891d20de13644688b810b4e17f42ce85ad1d2e1ecc74a44d981b253a426c859d08e9182631286210c461ccc39b88d101b24b4c2ce86011cca3c8c3a684d883631ccc39b874d116620c444c87ed1fb1004600886a90362182435d447b8c4a187c23d84e912fa25c2304c7630c4a187c24782af1daa044430484f08d77)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb14034861f1c66099430e84df0a3e177c1128229012622642c884da858b1674132c21700d3137c034826506b223441a284df00d20b1413283590a76000c3d5831b110e116432582610436096c23694c30bbe1e6c9cf802b0ca21a9434c833488db21d43108209042a21ac31184631e8a3172232c5af08c718843118e0b0792317219ac0030d4e0cd218dc31b06b2000c35386990d4a0cd634f87cc86370d64132800309be0c6c43182608637000c26f806904ca187431184590c960c6c10f82211396136c23684810f060cd43cb93bf284511661ac826500d2188431186011c75115e1de860c86b3099403486210c46137c1ac88dd1c750d66034834504ca16bc03486231c86000c3d58871041e08244358623056231221a6cdf11c860cb462443458c46329a175c7990f361bc2132c06904c90b16034826500d2188c2d68e4080d30b14034859d0c42187c2d18e9c80d3187c3108069058a167423580f517ce169429d80030f5621d43108209042a21ac30f8c6105d6371c1e1811114090bae3d58f91028e4c4c1db808114090b162ce806905d60c7c2c682eb09be01a418f834509aa12bc22387f10fd21fd444282330c3a000c3cb80f5044e14ec30f85df1ffe16941628b030cfd0b1600187ab10ea082410a886b0c3e137c35286990ef6126ca6d807d1b760b146264345910a1654002431f846608b430e84df113211ac2cb85d709a90c264e68ef685d7168c4468069045a134c2cb80030f36112407a859d0e9a1d443aa800310ea082410a886b0c3e137ca6d81ab8b4a1eac5818309189901a600187ab10ea21c4104821510d6187c26f81ab00d216742d285a308d6135c26d8447095e2c0c6268e4f05d61e6c184c67f0d4a1a6424d807d07962812175cf911a5636ec2f283c31526200c0a989e9195627243ef884f1ca10b161e18a04856317e4a548b86850b054c86341ab8eaa11cc26d40698c42187c26f859d08d6538c4738d9706663a6a02dc6e50f0500260e9802e800b089c26785e28007002431286210c46187c26f800500b601a40018e911cda4bbc6cb81ab0b1613543a68e9b0b463a743d983371d3e102c70941ab89be001402d86250c42187c0018e6d0c463a44304804b89aa135c4468011845a165a001c0050006002426f804b00220ac426a84d7110e089c2f140118096001426f81ab09aa012c224805b0022187c1328529160619420d5c0690006002424084770906421478486910a9206ac87942658c46187c71e41f59062178a0d8c4d509ae221ca4f40c38bb6177444394b0809701a402d80090c4a188c30f8e67009639d43d985a31ce5028e48d931e8107075ca33404b80b6000c00280690c3e18946a68cb50c46399c2d286230c3e18947338c5702a6168c739804b0792102c6ff406980b6001400884df042e1894310861f0b3639745938e81165211ac0348b170a52194202dc5ad0b3a000c00486210c46137c2d780831d2a016c62e87b31d2e234465d815300960f242058e0a8107169c2ce80050012188c26f80a3116a020a051ce411c861ecc71740838c020d346a8406989aa272c2c58473044e178c02ac835107219fa002c1f50b3a07d400280030012187c03490f300aa42142a4808280ab0014001806921e60044004861f014643942ab8e3327d2153402a8f7e8147187c002800300d243cc0fa80090a7e020a034c48d0022111c0fa861f000a002426f80a3018601a40d840838b3638ca034c6250c3e389c3108e4509622c0c0fa8005088e0044004861d09be162c29585d90a3e14a471986510106152426d8f7b1d7e3cfc10f80f526ea01a478140c38c4a187c71386211c8a2c0c132858b0a56147c2948e330186020c2a4804d1ef5099630f81b18b3638cc2a1854921c1028e0fa8005088e004400484df20fe06c4797826520f6028c329908a84cb189430f8e270c423914581858b0a56147c2948e330186020c23c41b18012111c00281f50c4a187c71386211c8a12bc83f81b12116212c728883110ce22cc3b58e4c83633ad4312861f1c4e18847228b03002218740d882e1060e0c047cf9423201600ec0868d791f1a2394199897d09dd028e0568fd31e461bfc75a84470c3a187c83d853f014615ec185835881472c9c05141f58c46187c71e84df000a098400180090c4616b42d78df1042e390462483c900961534041848d21e50296311861f0c4a16b473340838a9e153483f404b90ea082410a886b147500c607a84da800b00c400180110012188c30f84df03ea173415882650106001441486e500960a142ff85ab17c23a6462f8de701490a16311861f1cf62f5473e85af050a3162025c6230c3e38f429d85cd056217442f286430c02180c0254285810202961e580a481071894311861f1cce099c2d686011cb239a43d98e6a800b137c0048011000607d42e682650932123415886250c46001483d8efd213a1a4401b805f1fde1192002c4df0012000c0fa85cd0562538c257801104ca126424685d10062111c310861d0c461e2c14282c512da25a446f898b0a2a147429d8543000a00340998eb51dce40a40888083032a0bac36e87190c8616d2175c27509323b9c33f86e705d6207c7f082a520990bae1b1828e850b41bc1428eec858b1894311846308ca1934000805f20c23b9a132c2b10c4a188c85490e504ca) (ReplayFast.packedGroup 6 0x115e3f7836307690f7e6b8939886e323046bb435d8a0a1e021adcacb273a1e0a1acc0f3179a4bb411b8757201d0d5616b80af147900ee347803a869b314c668434595c62b7c01743379492291c01743358a1a0ea2099c13320a10c9e4468d2d07650c7e37f84b8863719dc3348736862b0c546b183331bed0c561a48d28858f0b1c53e42f58d0e337209ac697061a1cba051c13509e500ee01d82f501450c3633586630dcd0bae33786670dcd0ba633886690dcd0b1e33b86690e5d0b1633a86670e5d0a1667f8d1d0792302a124c273064d085e21688bf0e9e226210ac42b03122f74107c7eb0761078e1b083ac82af4f243be409d82ae3cb404e80e5052e0c147ce415783c602740ab80e501760c3414f88d283c70274072829705f23e7204ec09d1e26412a04ec1e3065e078c0ab9089013a549c79682f301ca10ac213827f19bd078e0ab9089013a549c79682f3085a332a04ec15720120274844837f1f3a27d4141415781ca055c1508ee482af03940ab81e310920a5c7ce41e3860e3b7c7ce415781ca0a8c841409d81ca0c44804409b848a09245ab405d994a38e42fb8e32807f055c02e809d001e1db4449888109be1e0c0f1809b1e0a00fc7dd862d26b219843318657093e429425990c083c700fc7dd830502af017404e800f0eda224c44084df0f0608d41118f41024a36e204ec09b09323c1204dc03f1f760adc1bf905c80bb436402e803f1f76124c0608487210214ec04d8545013a43f202ed0d900ba0ba2074c2fd1a45017686c84872102124c0078687007e3eec060804108a2255c107843b00ba03a48609543013e405c7a0809784d6025c46340e9a1b2121c8408493001e1a1c01f8fbb01820104228815f00ba2564466895d138e258447c8957130a23242439081007e3eec24980c10082083c00781970d0e0df475e86270c5643f410a80e91346055c81d819503364f2c871857b0a3614642e185c50b6a11f43fc90a50dae1edc233889f1a0103a602e90fd042a25744e38957125a232401f8fbb09260304107800f032e121c840868706fa3af4313862b0c3a36c43dc87bb032a08ec3fc87fd0b6a15ec23e93cb214a40ec23384c709921e4c1ad920106b9027687f90e2807f158c01f848d210100fe34a8043007e03a204dc54f0a86078c7be405d8c5618b402e805f013900fe10b8285013600fc142c2e3202d09964b7855c807f00fc1778f40807f00fc15782ad001e1244782403f81560b84840803f20760fb416f8216807f099487e820f042a0b8410b854f007e1a4c16f83df1d660d72132c2e11efa0bbc7a080ab009a0c5210bc2f121f1083e097812d041d08563c6878b041f40ec9e590e28413228484d41d58f16146a0d5c8c10ef9051e2fb82411b9104f62f68a06818717bca5040a5843a4d12049c99f132901fe2168757113101a69e48782800b0904a1a40038c4a000c002862100d2188c2ce8e64800701a42d38093014a01a4002800309be01fc12a88d111ba073c175887b0bc21f4c3319349071e080a03fc093014a137c0348261000a000c3d588750c4a082410a886b00fe22d4325825b194631147108ded050a38aa03fc069000a000c3d588710c4a083c104886b0c4601fa052c069000a167c052409380d2001400187ab10e21894107820910d6188c2ff86030c0201fe2ce85af1cd632cc72c82b118a900260ea800880d30014312861f1c4d004645c88b30fa500160018069102604f403f80c310fe21ec43e86230c3e137c71e80050022162ca718d7901261f4c45b88b31bea0cdc726409380d221fc26f86230c3e04f471e80110b1601fc26a84af0006204c7278b05018621d4104821510d619840d540118c3e04f426f800300d221f443d887f018601fc40986231c7a00142d28092800b2c0c5828559000a004425784730fa219fa049c0930b6904f609e853b0b32085a09ec07f00d2137c32194b50962192446188b51176030c441887b000616743118e411c5e04f41a281cf0de215949cf83550406005c07a841301ad04f631185af069901fe034807f1186099409e859d08c901fe26f8069027a0994310861f0c463a441db887f10fa11ac2cd85a5002231840a3807e84cb04f4034887f00061eac43a86210412085443586230c3e137c1328e9108d6169426d8c6101ea28140888be684cb04f43118069117e18842ce8e9311861dac45a87f90186000c3d585a704ca1f4c1b8869f20cd04f6034813d0c42188c30f8e9111763a5209ec59d00d2000c310861f10263a72061c06910fe21f400187ab09be1e743cd80c3027a22ec461809304cb21f443a8621041221ac3118e0b1d2a0b1c31186211c160edc23183bd28b2371209ec61f0186188426f806910fa21fc001879b0c46024c74840c3827a01a426f887b10fe000c3cd80c30bbe089c26d86230c3e11ac71e413d80d2137c43d887f00061e6c06186f10bbe04f411384db117622d4461846b10ea188c7178e431c82329c6f8834d08ae244c6db413d8f8a000a061c6230c3e030c71e864300d1001626a80051395030e03480030f3621fc43e84df012711ac008c01109b501a616280690006024c2b4813c81271884162861f01260994034859b1d01024e13284df0126030c2c581b081270994049822709a20c7c442858d0bbd024e13284df0126221c23584da8127)) (q (ReplayFast.packedGroup 6 0x1ec43d68807132e10e4083820d29fa068c10983a915f5084e01a86af025e4c2c47988c9130a245428c87431f6237a2106c17b15f5041e4508247283226c44f58807100626b44ce8997136a187c10681070942069c109817b0945041e12388a1283226b430f81a3020e084c251ceb7165908361d48b2d104a507c10689c2894300d43d689b1132e26d421c8443088e04bc98588f311ea23244c2895d03aa146446588251bd2270c02f8fb120e6128446340eb848e228429d8439088611142248a110fea299c0bd94fd034601f40a580350af61794a0c89b1135a265c4f589771bd20ea43c78803100e1acc02f812f0f624c2c36788f3093623244c28915118e137c4b281d5094603ac3a184ca85530aa41e188710f7d0aa612388a108861124469857b0bca50644d889eb055219dc56048d3829605bc0d1817914b50aa6450893915820aa46d3478f8f1e1eb440142a98552543225dc08315b5051e0a38b148503229c2228449100612ec0dfc7dd11a5051e3d582810ad206fc16288f714c2111c2248ff50bee051c1e48823104a176c52648f7888e112453785f7028e208c41285db167106fe14085690f5618bc2238449037e176c3f8893d068a2a7c92c89af137227244a9896f13f223dc1e48a4c927b1eac49e41bf8f5618bc41181bf29861fc40a347f5888a11243ed87dd0fe906fe4438823110a228430f8445088e11240df8225044e165c26e89710bee28cc5378a5914ce298c123842502f61f6c4b6497190461eac0a3496d8e8e3aba49ec4470892051c4118827104a176c1fa8ad485031eac2b48755127a0a0492c886885031d5445089af137227244a9896d048e21a4140896f91ee2ce24b6c755149a25a6412884e92cf2dec4d7493d8bd22bfa0a3c1471b92091c519491d85260c9248dc0f509b9245e20f8425058a2ad2489cb3501062b6246bc0e301c2235a488c02d004600a400d8336921b0b1455248f7904a228c42748e58d2a2442471c7eb075d0c26491830891bf18042d092d491bb020c30c474191422a4221bc8a1086d1cfe3a0873f11af2aac3ca8af091a72b347c88b329177108c2128aa491171114223888a83eb111c22481f48ec311142238760911713e455944fb888a111c3a684fb09a921de3a78c1a90eb0bfca1b47f18fa21fc453846018c021fb2162c2c503ca0d1601680230052006c1a248718812296a435c40714a921a62048ae290c70e94149465384b20f4c0c286530761216e446832090af076430b485388162b8a41ccac71f222cba418cf91158118de4538636858b289c571840905891ff616e8320858b0b1457147f18fe22d0a3faca5b1f22299a3f8c5eb16751fb6223844920311fa6413851e858b1fa438787950cce19d45788a6108161cdc1628b1507ee29ec5688b05104e138c28f47e994c21fa41a58b088fd3285421c875d14f623049978b0509be1fa417083f715a2103ca418b148fd30cf454347d18fa217c42fb8b348fa329ac2f48a688f9b1f342fc85f716511f3653285f314d51ede8d2810922dd1ed6997849327f91ebe0b7857a8c07180c3aa42eb8886111424d85b305d51e563ac87948f334f949fe82fd26511e56222844701fe13723c9c347065e287a3b5c5050dca126a3b0c74d09a91d560e794c28ea30d7c107473987aa1fac1d8821d268d055e330866d0db2055a390c82511ee22743d9899d24691c7e19e833b17551c4e5dd83471bdd1c1e12c88c107a64d1237ccbc1068e37d237bc85b10ae226236ec25d268d151e2a38d6306622eaa35ec4ff0efd1aee2f5909e8d5306ec27846a58a0e36f2349cccb0666346a28fc5f704824f52278c4f1187e147a347d1f10546482a295c68f052e14aa347d185055e45ca340c6fb0dfa226232bc65719ad19de0bc83c329f919a64cb8de88cbf198476e46578c6a07ac25745158e9e14521f2c3e51791194e43e93448ca30d245d6464d976a0cec5c240118d3e1e6c00846498396094411b8125018e4b9a2e6c5cd0c29183637d8701286d17f6a6087030bf918261a48347178515662ac8baa8bff0fc421a88988bfb1e1419045fb8bf61db47b045fba52e1dac95445dd84be04922ebcbdb068e38122e9c42d01ee02d411b45d18ba20a8c15791fc8ba3490414b92628b8b0dcc93845c38dee35941998e048b6322e4034459f8b3e0cc41978bac8b3f35941a38b8e8b3353dc30d45959546185a2b7c2e50add164607392748adf00f42b744d98e0213622b7c10d1f1915962b291f5054648a22b2c2af052e496a295c2a322f914a64fd852b0a511576573834b144515661a58df68a8f0d1c1978b8c8a6303dc4ba452b86620cbc5d94529972a0d1c6b6451f89e247cc151921e8a3b1dfc0f587370a2b22cc3c144f399fe0d1c5bc44f1855e3622051c03d021a028a277c6f501b513ae43e888d0f05136616f82d9015e0c92269c55d067e33c2268c6f51b19133e27190f4899b05ec8198de889730f2c0bd88531bd112c63a68ab8895f03cc19244ad8d86127a181c7010606193a252c50511721b94a0a449f830a403a248c7f522fd122e23584f9006111f612c8d8088f71a9c06e44798e0e174425c447385264e7403892ec862317c4486428786220b22134c92d04d21e340968915118e0a1c245446d8c565222232c6650e5d118e62695331889116607282a11da5) (q (ReplayFast.packedGroup 6 0x2c44158889d104e19e433380e101861f4c2108445089208140d1860315ee2bfc3d986210bda07d47c88afb0fb6360c09e89a1133a2524320864313d627dc32d89c310022134584873b0d9e1c3c3bd41f581c22bdc158820503462c443018aff15821f740fa8afb0b4217b444e891107863b044f489c9230d068e0d18a60840b0cac0d18b11056229ac0708a650f661f3444e882705822e4442782051c210b060d18b11056229ac0708a6505520b1452c8345058221aa195c0e116220ac457b8b05055221a2189c3c320c50aa6413824d172107d62de80930279068e0ec86790cce038406187d3162200b4221801b08920aa40d186190562209c57f8af703ea359c39081710b422bea158c0c31629068e06181a3104e2c52154cb150bf22bda0d1c2a903b200a400d8445088e112418981a30faa221444685e30bb6089c2f282b109ba19043eb80db066a030c58880e1162a2bdc5788b09113a1ecc312873f24890c4e223844910f6190c2ed41a38552030c2108b1101c2111422384490626530c2f185e5110e0ac40d18b1515ee2bc444e87b30c4a383c42782bf139250dc5558747065627147c88512866b0c2c3c042b1838203840618b11005a008c014801b162a2bdc513889d0f6608f415885af066d0c4e15481d90cf2199c07080c30fa62c44014801b04360c4c06a83350c962c5457b8a270bf21ecc24a87b6866b111422482250b2e08a431483348627111422482250b2e08a43148313066b17942ea88990e760cae0618b1101c22c5457b8afb113a1ecc311832a8627086ca1582a9818603842878823055107d658880e103e90aa607080c3162207d65828af704822e4458a40c3818611243ef8029003607d420a80da83eb0c4c06182a903e90c4e513840b068a0d0420a8a8684b7167457d40c381862bfc415860508422c440708af70a02188401680230052006c584865b0b5e16744cc8337066a2bea0f4c4f515e1030e57f8605116a234406182610c960d1412d81e882ef22a40bb41e9962222a4070802d004600a400d8af714c229cc19b4177879207a2061c60511a22bfc45a8b110bca030c32e8b0914c213ec578817715561d1c0768313068a103c43281eb0f010c4e0e3882b0c42108401680230052006c2228449115208fc1898afb1f2216845608f0d066d05de162887702ee289c1a08a86862722a40e3882b0c4210843ed8a07134a25244a389c306260faa32ec0e115ed030e0708af70c0a2344530860515fe2c441a482c5114a17940e3882b0c42108401680230052006c222844708921cfc555865b1292281c0618afb11be3e44025833715822bc411d8a128cb7229422284490e7e270c307c7db0fba20c457d460595fe2c1442980e10c162c44222844915ee354c57d8f910c0a2b02305c5e715ed18161de8daa8b7b143485a45138fba2b02288c49313c1143e22384490bc63ef42ed44c5888a111c22491dd23be12fc8ed40e181c22c42250c3b7268910e61238c7c81c3166c57d85ab01c1068e222844712350386070891081d7229c32d40e181d603843028afe81c303ac0bd80e110a6038e1e489b681c31f6c07580e1120227bc28980e3115210e2070c0e101d61f3c0bd84430892144c071865d029615ec3058b0481c7214c07540e181d61f3c0bd860f0fb6110c22488a7048e038444580e30a26069c0d1814b0af6179431d89b113d610e615d880681c7091c453817b0c4623ec47f899313620ea46f4863b1e02196c2de850f14c6131447740e18c1e03ac12388a702f6188c071814b08723c0407081c30d7510e621c84a1143110e612388a702f6196c4d888ff0a26068a071c247114e1f3c0bd8623088611242bd85e50c7626c44cb8de901c210e43a184df088a111c06f84c509ae2bc2070c9ad1432143c28888e101c60384531879514b114460e3840114b9143e20f8425058a296221cc24708861f3c224857b0bca18ec4d889970752144428788a702f610e43a1ca91083e108421282c5068a0fd45534439848e110c3e784490af6179431d89b1132e37a442088d7141e10e4289c3c910a510e6031824702f61f6c29d84390e861f8429b81510d0a144c73887ba8a271a1428989648c0b18143f647ab916e35da307c0eb0c1e110c22487cf0f5d1e3e12880cf18491d0e2218449114e091c8e281a30f5623fc2bd89b11ab5128626f84e709c6128453641bf888a11243ed81be8d5f111c22489bf294a209448945b7838224ea261c17b0cb9128e2238449137e52944128aa701062aba250c76114c50b0e1e38ff481d716ac07542a9964a12543eb420d888a11243ed87dd1071051e3118621165903ae07585a71609041e45f85070f0103ae4888b1501d617dc4508241283226b449f8147088e1124083820d058a0d145558aff01062b4449b8213880e2a1a106cff507922c42083c1d90c5e110c22485b7020e052c16141b1888a11245618f911631041e2fb88a1048250644d7934f148103ae01680230052006c19b8b11048e2c5445081470c5e187c2218445088e112407588fb11fe264c4d88f012832137c2f2857b02de1fd43e880832986176c0d88a5d044a221453194a50b2e130c6f48a6681d72c540a3853b0886111422482a91f220f2c075816f0af6179430381070fb62bea083c44508923e4450a88a1048e50644d889eb1006) (ReplayFast.packedGroup 6 0x356304855880971a5c397402987fe0b7200dc029068a0d2400d40298052084a016c69108a500a619f801a804722e49fe401b81aa03ac025801b0052008c5648a3102e607a444585ad1662294459f817f048e069c47d88ff126a26c461c827f156e0b1421788af1a6218fa011c04b117205cc37280e1005a07a4282802323c20d12011c04b11721e0c39d80230cde0a4c9f088bb01d60cbc19d81f5154a2ad45568a7502f253f430f88af0fc61f9c47d84a3157500b602586e51172008c3378293144200b43c9874f0f321e0c0dfc49519e900b6075804b058a0d1450f85c104fe4ecc1ec913e8053040401481e9276500a600d802301aa19bc14980eb009600b43728029200500b6016804b0b6616b40b9801b01d62cc459f8a510fc605fc1a394fd058a23ec55b89351b2900b606a8331068e2432014c04b068e0f641a2401b809616cc03e801b037e2c2200dc02d004600a400d83370102289a106d1bb0aca0a8c69340d580960f44584820d03d2012c3f580eb117203549d9825b041e1b94410837b1bc9096e11682312766012c45c87eb085603ac33386750cde096c44c86e510421df442a87371bca0dec17e94251471096e3a7879281ab012c25286e50a0a4f8c3bf80d5146a4eec278425585fe0fc2106c04b068a22f416293e3014a0352102c7e30b7907d61978a3e81d703ac025802d004600a400d85b3066d07a62d9804a837f012c22184450ed503ae07583b7009636d494d41b1911a50da0b9c5a3009505c64588be281d703ac203929a828f0dcc39c40eb832a012c1e293b327ca0b149f18cf50dca1ada070c5ad009503563f583b281872284a0c404b809605cc530404b81862b4401680e10096065400d81d902e203541238b11114e051c2218445088e11240418af70c26054c2fa91e323aa16d42a18f91181a2b0206ac1471609012e0a3804b0186038401680230052006c223844915a22c1412a83370106182c2d281b101d6289c0b98a610c2603548d080bd03e903ae075817381862b44202804a81d7008c00d802d00520cdc04781011622169457d87db036203840a38b0504aa182c4538449088e030c568808308861114530861301d64ac494e916b1362017c46d89eb0d221a1c40041478b3a012c0b988d10362051c57885af14c2038457b802d004600a400d833702e2054c2624147809605cc12a88d114c2070c0d88afb0c02051c588802d004600a400d8445088e1e5455984d71556289c06f8425047a16bc19b817b097905ce0b981b181c2081457b41738096030c5688173080a29820b9c64101c22bdc12a85ef03b200b40118029003611242d7833702e2054c8f1404b962a012c32e85ed04a9012e0f486790cce03843e981b10cba2c443d98173041a0ac402581bf098e227431284450892213c4fb860f137d083687d864121b906fe22292b50c824aba0b9c65d16221ecc44e817300961894061844708922b6448b820d01062cd4412884f13fa27dc4f586af1d821d1c55a83c7058905ce0b981bf03d3209412a41bf962205cc0d8865d0be618dc45381e9299105ce0f48b1103621974224844701862b6c0418b3b0bce18dc4d889eb05020edc4cb81bf0c5e19e433380e10fa6111412d8acd1f222ccc28692c3257e161c30a84950b6a05cc5ba425b877a0fd41a241e99622137432e404b8cba2c4426e804b160a2c540f482558186111c2248ad101062bfa0f4cb11036219742f98637135e27244538968809707a42228447089209540258af084ab197458884dd0cba06c433c866701c21f4c22492bf040b0cd496a41b181c22bdc12a82c11622137412a832b0cf2199c07087d3040a096c22481b12585096e06180e1088e11243f887cd097506c626f832b04aa096c33c866701c21f4c18984bf040a030c588802d0886006c22384490a7a49840b882eb15a6020c0d842eb8886112493081b50ec20baa102c6790cce03843e9802d0886006c22484c109aa14f4102926089ab00b400d84492586152c10291e689830384016801b089215242a1854f040a478a189c44508920c4c2a4854325610c4e222844909f50956195825b09be19e433380e10fa611142238449062613d426082550c9621fc26a8af1097e13ee959853d256913065828313162a13d43aa825b09be19e433380e10fa62c442228447089217cc95a92c3097e06c43b08ab300962cac2738a26836306c42868b1a86270cd426041b196462c7c0d88b190626169452544c184b6000c26f86790cce03843e98b11088a111c2248b150c222bfc44e87b3104a13ec2868afb1f22012c2d08ac115e2244421187dd078613044ff44fb8006137c5888445088e112495990ed097e2bc427d804b0b5e2c2457d89110cb626641d4432b8186111c224832b1622137426f86790cce03843e98443088a111c224928f25422bfc2868af100962bea160c0c301c2111c22488dd15a1096e33c866701c21f4c5888443088e096c26e929284b7030c2238449065619e433380e10fa6112422384f525760b0457f850d04b50b0633c866701c21f4c22384f508924aec29e861105810c4e3ee831289eb2c4426ec7b316290cd6061844708920cae0418ad08583110c223844925224ae42a192bc8563111c95b8641257908162d7817083eb030c200841514fd068e0828780827b21449e992588187)))) (q (q (ReplayFast.packedGroup 6 0x15da05fc1df03b218dc05f814b1102088c314865b08c217ac7238d17189622ac21c83b706864d146f941df817e077c2dc816f0bcf189c31484a11c8a39442f68e328b73105c0ef44a1894217cc2f38e4a894338e42f48e30887305ec21c41df817e052c31386290c6e11746558c75195a196c0ef85ab17f1077e3138cab1156077c0bd843909420d0c64f40bf8bca088c11580bf040616e463a833f195912864408223094116e62f2822b044602fc10186290b7217ac7238d170aee0d0c2058df28b7317941158223017e080c2bb86271a323934205865c8aef189c31484e18252394472285f1195504a62dc8cb10bd232a205fc5e5111222043138623017e3e1c0948867071a3d4c27082f11a3113860948417017e05f431486370cb61892094c623017e3e1c0be86270c5218b49c881290c921c5c71684e10c4902fe31186290bca189c2bb80bf2722192c7288d191c8a17c465584090cbb0d0c6fa464b8c4e18a42f286230aee02fc9c886290c9218a42dc864b0bd232a420483431be5192e6588409068637ea2dcc5eb0bee392a05fc889110202fc43345778c4618a431693570bca222444085770b72433433386290c5a4d5c31381292722192438b8e2d09c2192c85c45b98c4615dc32e86290b72391c19f8d168cbb1794444888121d61974333c7cf10cd197631386290c5a04a49c886490e2e38b427090d50c971d94249800e8c93345c2f48d1e8aef188c314864b0c9243ac2bb90eb0bca2224440886721e2212c2a68e388aef18a4324838d1f6a19742a5857720f919761788d128c971174314862d26ae189c85e85411c62344c7198e350bd238e420883431bdd188e39a84170c4519262dc85411c61188e32586490bca18ac3148c2b0a7211742bd848d08ba19242f28c2b0c5218ac32585390af6123c29d80d90c5a4d5c11a8223100a188a32dc4e1195a17ac723445d8c521174328c6510bea303a328cca90bce3292325c6730cca1cca311c17d001e17942bd848f090e3be431190b88c93218439a46378c4e18a43168e251c4e17ac651462589263dd2311d0df21aa16e4097878b03aa26144ef82b512d63ebc1bf90588c4312343c1461f8f161e3483e93cb205511763138cab0c4e1174719446188c2077a26dc0f509f2512426d460f808a524a1a9d20706a60a42305c7c90f82110a304c42711821e7a302c3b706e2280a301c2ff03ee4bd2300c12f0a8a14622fec6950086150c7ae433180320cc4512441984ea09c453c93c7146d01de20c82c680e701dc03942db816e1c2c16d40fd81fa00ba2f7d4e9023d175e1f982370632504218ec0c7019611120adc1c3283e0c745f64001800200340ad407b8ce21b0c360807b005d17562fc8e508b7b330464c81bf915206fc1de87dd1cdd16c6446887f1041168638484428b131b14364450d8fb6179c28695030c75024e04982048037006c2d84587803619220abc01b02ad157600d94c480ab006c02a400980360022034c01b00d1156600d8d8c8397006c0e5452f80363572289c01b0fc9143e00d8d9089f7006c5af44f5803624aa273c01b1531139600d86d089bb006c66144d78036269a26ac01b1989134600d951e898f006c99e44c580364e5a260c01b107512f600d945e8977006c9f544a380364f2223ec01b2599116600d93708893006c417444780364b9a222c01b25c9062e00d818a805f006c0174443803619fa05cc7d7017110de00d808b09a204921f0c27504e20f4447143c987ba280c82943c3910e1e0a09ec8a302790b1612082c4875f090421b426d914e09b21bdc3d10ea10d1676f845885eb1a5417a433791824cba19ac3d308f9026e126809a842f189c10b41e38312078a0e9c1d30a5d0cae4578d5486271e2400c425581560952001c00320ad0bf600d830f00324f9a175c3bf17ad0b164508b6a84db0f0c50e417584da05d2160c909006109ce11d8b8684930f24550424384762e0a11ec3bb1cb506fe454902e82ff508c2c4402780320cbc1998ae68043192c10e83b480332aa41388273179a009c55480210032142413882732651009e554827104e64ca455480210e2205fc0df8027145e138c59041bf955209cc138818f043e09bc87a82e9192e2aa438881bf145e0d1c57341bf95521c441a4855c82ff2aa43888019167a0d2c516402780322aa4010817f004e28b20bfc0191552008427384e51639009e2708a2a804303fc3ac824880332aa413a802b0042009c138827300321c443d294c12652063c446873b110e037c11386d307e605fc0df8b810b5e16b45778acf144a2c1c55f8afd066e2c3431284211056071c12188a51e1906fe13880270bf905fe5548271004e17f455487a504e209cc0c7821f10fe05fc0df40938126281a0bfcaa90e221e9413894c104e6063c06f888d0da6169c11388870bca09d413983f315de297c5678a25157e18940e0823d02fe167457c417f84ea09cc1f98acf08422bd433d802b0afa05fc9cf88f10bc626945038afc837f09bc138864b092606fa158c483105102961d783ad10fa0292042c01b04ae0ac40428cc328be5112158c01b02464fe4078945e850309045c1425b8d864eaa003c78d000e1ee2109c0412a6107d607a952283bb0f840ee8de883d3202c409889882e71dcc3bc879681d7090411f823d176103862eb834b0ca1) (ReplayFast.packedGroup 6 0x20542468fcd1f42071c2a18c76805b059c76b8033076e02f401f82310c4e18a404b800f09023e9c02f80c51ea60af42b5810f091a06547d084931f5e00b47e680350d1a3f1c42f8b750c2900d62028034805b00dc05e803f0c4e18a42a18691005a10144ae8f21138e07f42348c26818b025c00781671dae00cc1db80bd007e08c4313862b0446052c0ce81bd018a16d47e685670aaa3e846718fb4812f059c76b8033076e02f401f82310c4e18ac111803b037a3d4c2da819d0ace172201dc1670d9e052c01c803588be3c82019c167007600cc7d0848d001e0aec76b4033806a059c01d8f211dae071401987f9103e205c01c8fcd038e153c63b4033806a059c01d8f211dae07140988577001e12047d3805f0066113c34883831f9900ce0b3803b1dae071401a8f210aee003c2408fa700be04c47a9843b00663ab405e803f046a088c316853b0ad215547e68fb50d22071c016812f19121e9c4ab896112ba025c0cd898511f2271c7c986010a364c2c61395430926070c412889d1f5a3ebc09080991a02042c51488c68aef04c47a9844b006617240ca85e6889f4eb42498195080a11847ba44058216236a01dc2ad006a02f401f8ecb080a3ba42b395371dea15dc788803b090e3be2202c44f006a3b2c20288e512c224841778f1c889f00d476581c5017a00fc7688039036e207c0874035806a02f401f81690aaa3bfc2b48f170f16397c77481671dae17f405e803f0c4e18a442082010c2d05a605e8169007d101605e803f0a9e151478b81031dfd00d60b381c5080a113c00780bd007e397c2e5845f006a05f415a85e7817a00fc31386291f421a1c2f3853b0ad215544658fcd1f6a25844ae81c7025e23e44e387bb1d4605722f3c0bd007e189c31586290b6a18443fc881710821ef47e6445f817a117c01f45cb801e07140b38195036e05f415a85c9817a00fc7d0868719123ed408193cb1f9a12847cb444f855a113a098c0bd026200fa230c0bd007e322486a81032796437c2509034880b101404f8ef502ce0ab47d6440589be02f401f8e5f02ce18ac31684050883126c9de8cf4880b02f401f8e5f02ce101477482ad1f4110162408167080a3b5c7778695008612fc228896112b224844be8f1d083f134c19e84ec880b059c2028111090218b41568fe71f4d101626f84408777091c3ed952a857b02f401f8fb503c23d4a0e2c1671f360ab47714167838a059c05e8555007d07161bf82bd20b602f401f86290c4e07141bf82bd20da059c29d878b0ace413c348856b006a00b44ae89c70f7621042e48f66857b107c23083bb057a003a1ddc40506fe224c11888810446223c34e849307764eec9a2878114064e041d943bb838a059c29d80bd007e159c2aa856b077610142f3846106fe08d41188223111e04842e5810b16b60f044ed8b4a8b973c6c7988f4d25e6172a2f3cf7521be435467390788777059c05e803f0ad6159c01a855508c214ec0e2837f033a0eec7b58f790f160f2c9b54461838a3c5c0b3853b017a00fc2b385550ad600d47748eff1da21a44097878b1b620f2c23045cb8d223bea20fc5a902cd10160b3837f017a00fc2b58c4082cf0dfc11886270c56088c2028167037a16d20b3c405017a00fc313862902ce4eb2202c37f038a223c44088210c4e1b9424980bd007e18a430881c5111e0dfc44088210d3a08d4111840b082a4d64090863482cf059c30941c5883e0714007837f08091726097896111f2215c0ae45b9aa7e309a2bbc0bd214e00fa250c6911fe51186774936b1e2d117621d843d20e1113e2498fae84071a7c101441f817a15a401f40c5817a00fc2b480c4880b031405e836f007d0ef69e59026877741b47c5819d1e2d00d601a8041006e3b4201acf6b006a3ba2115c04102ba4e0c22742038e022184180873083bf0cf41948b98838f1e2c3c681c71f69076631586292086434c87541c7a7963e5a0b7c5a90b560f720b6c4e31bf903161188223102a4eb424c81bc817f1e1c3c5878d275240e205ec0bd082a104c2bb40bd8c4e076468c80bd08160cec6fa40bd83b2189c05f80bd2796142c3148e450aee394420483ff1bea377c0e385c9083e189c3148e45104a18b4713862b1c7a08c430e888f02f6091406289f9076e0eec1d88dba818b253c4a88997129208642c284c90b9502fe22e84170bcd02f606281d90c4e18a47228d190c5638f405f85e5111208c4440888f03be105c205845d195637d43e7886702de052c0b6838106ea02f462683b102f623f41dd8dba82df03142f280bf082e11743e78404818b076431386291c8a02fc2f28231044608ac447862d0aee179c0b78409040637d49ab840506ee1f2c1c18e4f076236ec1de80c520b5101644988810af6121c31041df8386071c65584051bbd02f601c8777046a189c11180bb017a04945e041d983be118431481d9276205ec2bb8637046a088c20584a1115e0f147fe841d00fa137c27185b9024e2efa2dcc1df0c6e15dc314840b094211840ec93b1078a107427184df115e05ec7fe807d046a088c2f5812716c912865768c9e83bf10240ef4439978e17a45df41df83be18a420b833b0c91077e314841703bd07662d5862903b211721a1cec70525077e6f985e91bf5076620b84a0817f077c0ec845d0b56189c05f8d191c9a19740ef81d90816)) (q (ReplayFast.packedGroup 6 0x45ea004c0090bbd08d642c8066846308841198124845701542ed422390fa22343c04215910e1ea426241ff85e20b9c90441a98fba06a20fec8c1218507a602a85e083cf025ca744189831205220d4c27f078206a20bac21f28d905462158185000d05360b1816b05f904ce12b80f3000d02661e78b7480c320ac120863b135a26744ee843f0386171c4d7934f127e26c449c8421114e160c2bf83eb07d240dc04c8151029a05d4a8a9305131a0184499950d0265078603a8071000d07660ec81e123ce15248e941e18a7a14fc8ec41d997ea47aa07fc0ff11cd07564538da725fe19da0e3c8590e6d071621383a50746053c0598006834f1fac84b419b884e1ce4050805f0b41000600085d6833300043044073800201ca0cbc0010c1d05f6000858882e700040b94169800207a20b3c0010ba5057e000868082bb000437b414f800217fa0a0c0010b0d04de00092ea826300047e4412f80020d52090c00106b101fe000807e821f000410a410b80023eda081c0011e15029e00080a6820300043cf40e980021e5a060c001052902f60008d56814300046f0409f800219f204bc0010d69019e000871880cb0004419405f80021e8202bc0011ced010e00084c6807f00040a0403b80024e9a01cc001123100d6000881a8067000422c402d80024c32007c0012675003600081368017000444c4007846e00060008007007600e2003c001012e112c05e803f000e00cc78d81e10a2e017c7a64007800e00ec00782af0002025c005868d0d2200347a993bb1f0d003605e803f03fa00349dd8391221d003605e803f1f8e079c7e6400b813e000401a8097005a02f401f800d001e05f40608fad089a255c4ae88c912c6271c02b819902be12fc7e6800b00861ee202bc097006a003400080c1089a255c464809f1f5a00b403380a0801b00b4242809f008a000401a80971126003412d80c5072a015c7d38fad1ea60af422684bf12ae24b44b1813319ee3e5c7c9813b0156156202bc02d018a224c11a935d25d90036016848500ca003402b8fa680cb015c7c7400d813e00b40068035012e3eb4226932700cd015e016800d860a2122003c001012e00b405e803f0462223c78d800d1e420df41c28f2b07220de47a683b11e4e1a4412d8f25072e001c021c7f9059500360008035012e00b4314862d0d2a00347a490ad0ae23ce42428f35125e36cc25f895912fa107a006c09700861a5405e803f00023c6c0f08f3d0c4e18a422a895d138e0dbc0ff85b91e99002e32c86550952002c23340018076025c020800f2956256c4e88001093a550c85b809f00ae0a9c14e80650a9e0032032c0970d0e00d4074810100ca443c83483871f8d04067908f2b070e3d32074c4ab200e0e1c7c940578002027c85b849d006a025c020800f2956256c4e8868702be015c8878f4d095601963b1931c80af003c02b800d012e010400794ab12ba271c3ff896b0f1603a2006c001013e42dcaa180970082003ca55895b13a200b400680e900ca06540dd84a1077a416a074c001216e00d404b8041001e52ac4ac88cd0d0e065c36b87a70ec61e340ec4065812e1a1c05e803f0ff21b549d685551e7a405498e90ea801b000424e80970082003ca55895d138e258447c8957130a1a1c016807d01d1000601a80970082003ca558959119a25744e3896111f2255c4c28687032e00b403e80bd007e003400090cd0ec61b5c3fc806502be015c86887ff20aa06ec9d68555217a03a6097878b261607546138c890c0208eca20817b1bb10196151800e8003003c016800100ca066414e80a189063e9a032c00d000201944498881006a137c3bd862d0965019601a80970082003ca5589571192065c3b186d51f8e0a740cc815f097e443c23387a7001619641324001806a025c020800f295625644be896111f2255c4648197005a1db415181990142015c25f846709da000408081952771003601680e9001a018e18386ac801b158c00782a31d5a00d404b8041001e52ac4ac897d12ba271c4ab896311921a1c0cb819902be015c25f8fcd08ce071c005800d00ca018c3d387bb094e08ac36a874109d103a604b8041001e52ac4b088ed01d2158c7d640e9806a025c0168049277603a4864856f202500d604b802d017a00fc24a810b0ff216a408790d5020607849e590df006a3dd2087c02d09321254087815f21bd043e08587f9005a126424a80970a861e2c3d3936b0182010c7d7410b812e00b424c800f0d0e120c24a90991d7201f405e803f0c4e18ac30e82cb1eea010423081950b6a14ec2b4855508a6437c86a895712c225743c5812f1192261447c89c70a3207540ae896b184e16040e1823b034e23ec4ce88e12882018c2648964818b01b4a2340bf9c562f142718e4e812f025c247802c812f00b424a9079005a120c838809720ee12fc05f862d005a38a43b68499001d02fe01688931102526204bd079005a120c22e805f2126187caa190b7013e40348468f3105da1bbc24c800f032e053c4e6868280bf057c01dc499005900ce29d8168805b00b41558032806b02fc3d3402d82ce3b5c01983b7017a00fc11a8231044618b40168035029606740de803b08ee159c72f9537090e3e9c79081211f5a2d447d7403b8ff23e842e4800f102a3f340e387a6806b00b43fc81671dae3d4c15e803b001e) (q (ReplayFast.packedGroup 6 0x5f626f833d067e117a090c42d01e62f3412e933901cf0c8c090801303e20faa03ac71f01120c3c00c842d05c203cca1b8bcd0646221c073801300ea13140be8183012e07c45794183820a106a0bec17d039a0faa0bec36507e50226170848b02fa02242e0825903d6060c1e98653268a21f4a28831902a202cc0a1808d0ab1060e0be82e1091602242e081eb011a08dc2048182846f4f7c06e83f50a620c92044c17d091602241708237062e07ac15f81e5012201140248927079a0cd21d7c33d067e2d621b7c28b061e006421683ed05a60fbc2238000846f08dc204848a857f00741b7423785c2122c0be818327be01240f283f5148602420c1c2bf02fa122c0448183117a4ff41ec8236866b0ae44cd418385c2122c044818303d606ac0be8495091e125c8114183857e05f4a76848a82fb122c0be81830ca60dd419a4183891605f42e082e103d60ebc1c5814d07ea243c192818305261984335868901b90ebe0448fd505c202ac2e4856104aa122c0be85c103d6096421682bf07f207c4327866b0ce616943fb800b029e240c0ba891c857f0b842e480d882fb122c04482e102fa0c5c0f581ab091605f415f8317917a1ce41bb81a6857f05f4245855f26720afc17083e50816102418b82e10a660cf419f8b59075e279c83543af848626b449f83f528fe2e9a0bec48b0abe4ce4044817d09be0ebc45e93fd08160c5c20482e10a660cf419f8b59173e0efc2d485ad03de0e6483543af85c207ac0d583e51faa0dfc9e6833d067e41ac5cf826d16b105f6245855f26720224170877f1faa4a9c24d92df2982172c45e85a3075e0c9407b83f102f90ebe95380e709120eba2e5d2df05c207ac1f2832501ee102c1f883170bce22742048533067a0cfc8358b9f16b2091c2e5455f8b92157c24541c5886607122afc4090abd179e461859d02f90ebe1d7849a8baf0fd432745c983ca122a2c0cc790765136620d861b0c2e155404144a186760cf45db448b89161c7a0a6c14d06fe05d2245d01d01124caa227c30f003207c4065844e875f168c55c41718fd60f440b840a191620282188c3d10746231412f800686070c3c00c842d00160c9427486cb05250bde2d287f684171d3c1878019085a22e4289800a81130b8438080890802217442c840b05be007417b820b0c690bde1878019085a1d3c39485c91db1082e170840105be007442c840b10ba1c041878019085a041426c800b00760a4c27487292039022638082e10e6a1cdc76386a3011207941fa88c105be430c00a801d1fca02440f6c3cd0ebd07761e7945881131c7c17087350a0a03cc1708461061e00640ee81ed08360b4c1058089089d082e17080f303da106c169873503ba120c414878527c201b43a7878310f6226c43b870f15120cec1878019011600bc5518dfb1bea04a406189af1392534c6f941ed87fe0944181812483bb0b8439a874f10ee03cc38087370d3e1a8c2c08461057e2ee49fc8123083613bc1f6804d07260edc19d812301762a2417087350f0622e443d889b0e1e126c22d8dfb03da328461e8e170622384c1048e0d099a0aec0ee420989164284a2e41ed8676327c2fb9343075e08244d889af041623fc9a7892903da0bdc15782ad22c253f425091508ba700ec14945cb85020bac4d845c9801600ec2748292897f098c1ee83a3000d12ae90d9217097e48620ffc1ff0a9a152c95682f1245907fe0ff84ab2591171e2a581d88b7307642a792608b430dac1f945938dfa162641b844286df004c1b74587871e2f422c1cb67175a2f647fa8bde89c7138c6f645818d423fea28ed4bd277911a68d681d905de1474234919a8aff22fc7754577820215ea2b8c1291b5515a62cd817f0935158ea1b887f1aed05f6216817d26c115160e0800480ab01543ad453b809e2da21a6c1d9186206741a6451d8a8a153c8d1451b807e4e7a1d5c1f90c8a098a09cc3ab027114661f781f1083504e609c85178a2e152c2a6927e8a2f49e42a79286827304e48e38549239513b693382e5232513a63f987ef088508de4cd8927279a102c2d484950f221db41558e4d0c36300411b44d3a26a0b8c8a644c9931e295a22ac3f108a9131e187801907da0b54305839289673a3465c8e87035e3a0a24bc49709a617ea255c54f0a9a4a92254c57b0b69129e37e8168893b13641904025804a064a242d20b05ca45f2234c54d2331119e90a921d0a9646aa22fcb9f16b232f45f5418b861e006421682dd0316117a098c42d25da04c4230c3ef01660b7a22fc3ef000d1176113822d05fa33f49b0445990b2217400544559022207400544538d46183439b444f885a111409940298ea600a2225c2210466049a21fc737105a110a0aec15f02ba1cda210c5930935107e6d28c931abe3674202c1c1075d0fae6118b2487d31fdc0af43bd8d96218a1d5c1d9033a30c21cbc27d01ca017c1d5815f08850e468f68b8a870f185c30d80552445072e14981cb088e001a1b7c01f0ab1035e028874f0dea0dbc06b8bb901b50df6a11850886f31ccc28a873686df14141ae40338a2600ca1aec05101ad0d6622b83dc86ab1984335866d00361472176c7770245019614886cb00ca3b1a165c25d02490a56170829523110af634b8fde854f0b8439a429d91660d7209dc13b005d0a562828f6e84cb088c1d94237a47a) (ReplayFast.packedGroup 6 0xc4173849903390b9e34e935885cb137426a93f885c7229c44e8ea481831b0c060416b82d613d216cc123092600c216bc25501562a5409b42a784aa04da14ac3b1038f0d7c20d41a781563f04a8c419d81ee04740ce84c8832f0dac1c0814882af0a0c01f41398852002c007858880e322140384089805a057c0e340718e1a13a2032c83d1cc100c6044807105c200c40328b770d6d047608e926b05c6488208ec2f102390196032840b0062122a032c2a700ca22e404482e1092a117a032c065092a0222097c0451d9a065a032c03100e20a9c17081eb28f20e42018c065265604e40388f6f04ba325c0448495011201c47b7812f1aee21ec9e6815701160a5416584d501de0b840f584830062019420483f505ae247c0d380dd0cc612dc5518595067e0ae419a84ec825f01c47b78295146a0b8412e842700ca0dfc48f83f5025d0a5604480711ede021c032829508120b9214ac37f00e20f3416c828d01560a52172c0711ede4f3405d83f5067e0ca420f42d985c20dfc03883f5079a0b5c14682958ba20bc4173868e80cb019442e82e500ca04e6038840b1edd019603282e1054e141445c845e80cb0b840f5806510ba102c09c41ab814e036a0abc329003104e603883c31edd0196170813900ca0dc439a406580e2022414a80870272023c17081eb1ede1e0c0ab8a3510fa1ab40d5870105b2019427841ab80e2440c1778ea10791055e038808905c21ab4763835309e104e617081eb02720f94153413985c207ac044808b010e023c0388f6f06260a541ee81ed0f060dac43e8121076a0d54a264121885608941168a35028221142594089811204841a18331027222e40ab877d0e92182c038834305c2022445c81210efa42ac8c4413980e20d0c1708089024207ac0d5839082430b8409080710686102c8c4412182421a7c038834305c246242998089084e122439b8773094d0486170808900e20d0c8c4848909be14cc2e088c10e1e14042d1812107161a8c69192a706fe1cdc2048017268a16a433986fd0dfe186c9cf823918ce04e2090c2e100e20d0c8c48533024214c676385308abf102484744698c3611a2012c01d004914ce2998383071a1d7a299c2e10abe4a9c04482e103d615fc038834323122304299934504a651e42af86a30e6e1bfc37e821b1d8e19cc213815f043a0dcc691801305220eb43fb945d0c2e0e2c12c823909be1c3c2c6859b02730cf409c455f811201c41a182e123122304299934504a6036490783f528f60bbe7f482ef0ffe414a17bc2f702bd14ce1708071068646241bf8ec7079a14c61478cf482732eec09c8b5d16ae24c45aa448582024e7a177c48505c60bbc8c544b387e6106a245c07107210d0e044932b011234841a182e10196348c04485050915117e22f878289170d0c20b82e100e23b1c1a98cf489132304a3c845fa07a286a1a1c089265602241a18d2087d70884119811e86870224170834304ba325c0f583e58a0a51e21a1c07101120d0c459810507870a543c1434385c253a403893bb1d8e0bce1488cf485cb0414a7541ed90f60f0a056c3291af502260388f7305c20224205873507ea02b4213807104ba2a6c097891f034e0dfc15c8d72834f069c54191a6834f0b94179926e815b022417080ad1fb9048645e81a6815b0b8403880ad01120f346bb887d02420dcc9ac86611471048604481ed015b0b84090808904ba1024056805105c2294c61584d51cfd0cd60948cbe835f04a46bc40ad85c202b4090cfdd011102b6044840b05c2048402780891d16109c19a80d30a0609741c680bb00e2102464b837f29d230ac06d8d77015a226c43d83430b56186c2f0833f065236746498d99035e368a1a1c37f07160224204819328ba185c2cd858f067e0d0a1b2cd87191a362c0d78d84868712cc09c8bfe866b013c12e84271516029c64e431980263b340f0412181121024090414d83c20a32090c07105c253a41468cf48237126c69a8cf481ef20241788fce81a7046c08a800681133dbc038c07101a61d3c044849528f10226044814d01a7407420582e101124074069812103d5034e170808900e240740698321054e03dc9ef93b906e6194a07bd2ed01ee0b840698b13123d034ea1b8bcd04ba07ac3ab9347275501c6044807101a60c64a12821f079a23a218cc0d30816034c0448121054e022417081eb25da08b410f943700e2034c20483cd268a21f41d8837315010c5e0af8074846f1d3c1878019085a1c94459872910b2060e274800a81a70224069814da8661c7a073c33b067a2ec2069c07101120c3c00c82e10c6a50dc446887f03d61d5c3a9807587a2182c410407181120b8406980750b8207ac19092ed00e2039c46081ab046e060a073c2e101a6022403a85c103d64bb40a680f7045a039c0e6891f0ac2243a0e6c2e1039a22dc11bc85903dd039e21680f3179a095c073945a81a7022403a812101a507be216832125da01c42e941cd9ae216447f8417d80e20a4a090c30f0032325c10f818f25da1b1c3a9860b2155034e170808900ea04840f5832125da09f496f807108160a4c0c183e51ae2034c48f92a706fe126c9e6817c83070d0c0d540d380ea102404482e103d64bb407b8075024215841908071052619849ac840b1ae213241f283af25be09f4069853300a2054c24d81ef0b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x1284073833b067a2eb45cd8b6301d63e02059c0b316a5081e00082e1067a1932100c49902e9051e097800100620b841bf869d10924d941c58175002a051c7b98a0b0b820fd49c09474828f21241bf838b06e605d40fe91890e9e4bec9ee9459092621f43c0412f8062081c40f82e10062080414a8207028e04bc4cd8499056e445a0a3c8bd06fe4d949a283f5028e005410f93dd28e9081e0978207000200c424c9117054e124c3c882d582220cfc5e142a7852a080416a8030853b0b7476c86c31fc9081e17081eb052a0804018869d26ca0fd400a82d5061a4e043fe4201800200c417086b70dca0a720cec001067a0ca45a4412f8062080440f8207085a0804170803105ce000415388bd268a087c0cd83af05b21584097819d05ae0fd438d42d9800200c41008207054e22f49a2819b075e087c216801d01563924177832306ea1ce20cdc21f117a0cc436f86d90e9e509497d819b0c06004c73142a784020b8401880010dca18d2103c2010062207c103420185c200c400081eb052a109c14e820108660a9c1908319079a398a153c29505c20a7401882a705ab124c19b420185c200040f5829d0dea158414a803109320b9c10092ed033a087c47483ae840300c414a82e100020804153c30d0bad0a76000803105c207ac35b8511052b000438f412f935604ba11ac33d00020cec5a6420785c2000435b9189040323046354035885a00d412a832083ff10b415383208397153ca0241c781d215da0e2c221045e06f20d7c5a1083500a634b83df2702217432b842700510006018849900020b6207bc5050f8502260ba945a805303dc1ef4001811200a41eb800080a30ab415091f88003022412b802905c200c40288f6f103e10b40f5830d0cae50dc32786c30e4609541f783ed000101460448031035e1ddc37281c7006206bc3bb869705c20c4c0448029076e1b3c8818051040207c4a3e83510db632dc2d588a70b4a42846ba834303d21f6c40389ef13e226d44cc89530a1a22441948d6880a306bc01887710eea1ddc1708313011200a417381c510c2219461594e9288e0e0436d808f289e12ec22584d5020201442d58d75237630c414d91ac838b06bc42280310eee1a5c17083130052106c1b586db0b2607120d7c08904ae00a401882e1035e10b4079943302061464459940a835f00c437282e103d60a741708089005200c417381af040207ec06581a7099216ac2468d75070607fa0d7c2e103d6041c18980290062106c1b581af0db6141426081c585e20fca0d7c2e1185600a41c08383034a0d4488180890ae6069c33980510b56186c6ba85a50be61ecc9cf926081130b840188029011207140d7881f03d60c34a1b86f51fed071604481e505c206bc04480290062207c079842d03d6195c1ee9437074a095428c8311001506be044842d01e61c449f09433015600c436180290e46071412a874f05c253a40d783bd1166002a0e2c25103e2032c04b81ca835f0224216802900621d3ca198255006a4f8436188770e2203cc1db82e129d20a4c82283bd038a002c544841b0a32226c1c182d50dc2110c3d4850b035e1204414934903d20cec6fa81292832081c4d88521132e37c46fc83a91875081e19d8df9193e30ec4828dee835f148c30b40f7846a4e62056c08728ad0226044833f0159022601886e501ee00a404480310eea1a5c1708409082e307c1ee91030e6e10ac0af87d5066904762c9813907420fca044c0310932022420582e1006203dc3ba842704ba3b1c34b87370ce600a41e6815f0fee16743b886fd0eee0bc41048617273a0e041c1884505ce02ec54581ab00a216342cd8329035e0d9426982a12375022601880f70eea1ddc422869700520b8418983dd06d610ac17894e9288e1b6c08e83a7011104761da8457110a12ec25940f78a0a00a4170803101ee278440f81ea81ef358408e802900620b8410381eb01ee1e041b586c3289a481c4598a7704a212ca103c029103e00c207bcc1f05c207ac083878106d60d4444d887d048e03da08ec02900620b8412a95270ae6546493680350cd60fb4083850513c21e041a8889b10fa0ffc54f835301ef307c88183dd076e00c43678c21076a0d0c6928a8a805300a40f2803109320b8401880291b6a0dc43d583df05ce0c342b9811d056e03da014c031033e0d5c01441c781e6513a014c19f01e610b417083130062071c12880c703e2032c1e1832500522f320e3c031038e1a5c0cf82e1040e50dca199120840f067c0e3860d00621a5c170873305c2071c12a819f0c1a00c434b80f30e9e1dd4a748302838f00c4249803109320a540cf82e100620b9c9b681c728462cdc4a641c785c253a4545829500620b9c12a80ab01b601341b786c3152a0a4c10380a1038e083a103c03105c21b9c1868699040e0b721b7c19f01e60b8401882e7064a42c432b8757098d0a560cf803105c24f8436d850506de004c022829505250dbe170819f0a0a4cbc459841b2866095401886db27c20b9c1e4811706de4eaa1e4c0310dc21b6c17083132866141499788b308360b5422183ed10fa1b9443b93e1052a2a2c96f83c907261ea42ad858687931e6c3e28c2e87871b0c0f081ca852b4cbc545887d11660a521c8c0f101de05ac0ba43438676270219ac0310d9e09241948d6285e33a1453b42ef85c2) (ReplayFast.packedGroup 6 0x34ba094c001034a06fc094953c8487126402b423d9812337c6868d0911d60a840ea41bf9832301c2028bf2834b000460b8c8319da352c4838cfa80af096c0f5805b000214142bf94790f0634246048cdf07ba343444d88b3048e0bbc68782eb00ae26c41218c72833b00040d0405b8a0a000416c842f04b60f7402d819d116640f454781eb0f020cbc36786db05e21264414812314ee2a2c22590a103ce0a4c9f08cd9198e300c66688a9141a0a5c255419d916614541ad80c080b714140ce800105b2016c12d8877085e00042d382a5065e06946368c03065a333a0cec23d00b610bc544800104b60b640ce93e104fa0c0c36781bf0b3636ac14a82bd0bee352a0dfc42f054a36ac0df829517a62414672430380020b64217825b07ba06749f087112656114c6f2835527550676217800104b60672178d2df0902030211ec25b04790bbe28280c1a65613c43518a8e80af141412880ad051a030402b932a84b7141417740579d8e0944a1980f327c23f94807805705bd030612d80c085df22e400086e503421e0a02dc00100b60b661e283b9180908de11b8daa80b710bc000805b10ee16b40ce405b80b608f46d582ef083a137c00082d9085e166c60594f91ffa01f45dc819c85df000411b423d8002304c6a18ce9047a09f413f93e119a9016e00081a1065e016c2528cd480b722e420e84df00b5081666c8d331a7633b469f827f28020812152c2a51a650b760e0896c85b322a44518d4a85af05ec261902d0b090b561c4931c857b08fc1f18b7317ed0a966868c171906242c6a5429ba9e2304a14cc0e505360a9414c8ed2854f3254a9c8d0c853b49f4497922085370394770829b1f3100166d5800518e506766658cff1a3a33840ce8c0a852b320c5b98c6e851f342466a8ce91a8609fc0df427784fa0a3c072803a801f19ac33987f7001d096612c85711a8a304c6a18d2f065a31fa130cc0b19fe092468e42599a1234346048d0f10da340a11bcd4f1a2508d66848d051a1a0eec60442258856111c017800702860ed20e9c02f1fa6074a10dc7eb062d081e450941c83ff22e4275801b0d3e20820eec35f03b907a62d5949683bf23047e141cd81ea11d2071c17b01c5071e3a78d2c835f13ec017803f09c9048622381410dea106c1af8120834738e46f78ca51c6e0b0c71940eb84de03aa0cfc3b306da0ed20cec27f0479066e11281af018e032c0ccc447088a0f720b5c6610cda1f4a038c3dd00e216020a3c133240d04e65dc835282630974903412f88360dac032411d8856110c274805f1471040e35f87f681d7095c0b593a0818329dc13e80e504a22ee406040e98e4a1ca42248182815f216437e8736806b22cc0d14031876204c443e888d25c100061708031000204bc34b80351ee6282c01480af01d20f5489081cc81d302bc000803505c200c4097802914163dcc45e9345043e4bb42058590815f04bc01882e1057a00d60188499006a07f414a4035815e0a54213812f00621dd434b82e101d200d4a12932901f60ef4731815f046e1cda01ac0e9015e00d4018837f0dca0a54000920f0206102c07583830b4e3fa416a87b303bd040e1e6829481d700c4074812f05c20dfc14a869708160e04204838326a600c424686db0dca0a542138035025e1dd434b80010662110c0af87f70b1a166c23482d481d302bc14a8035006204bc3ba8001268a087ca12819d0dca483c07483cb20a503a6018812f0eea0a549a2821f015e50940ce848111ce123437286db0d2e0b842059353052a0b840188373015e04bc3ba9345043e50949b28013288e029400a838d08160e2c129821b279a109c34b80010662110c7e9815f070e1fdc2c6834d0af60b52057c12f00620a5434b82e1084e047407584610866040c05780e905bd0476075812f0e020a5421380310ee21dd434b8001066223a410e821f25f61b0c221805f023a04c627483b0823b0a54075803105c204bc34b870101d20a72075c12f05c20a54018869728f603a61fd8ffa81cf13a4a2c407f8d2e1cda01ac12f00621dc43ba869700020b840cf86f506ba158403f80e7028e00d407482590e0e23a409880fb1cc612741fc908e81d31ddc2408c6504c21dd403f842d0ee21a5c198819b054e509499488e9044e08b407d81e91cc60ef411b811d005a057c074883e80ff1afc361807e81cf0b84000812f00621ddc3b8819f038e066437a856101ce5094994820101f603aa073c2e1000204bc01886970eee1dd43b8819f038e06640ff85ab0932081c37a856106621c0416f844302721fbc11a83b704ee0ffc073423584aa080416b83030026180a0e3cc6505b1066601882e10002067c21684810db61b9409787710dea15841ae8c650eea1a5c198819b284a08b411a815f0886071c0cc4235800200c43728207046a1b3c3ea8249067a2eaa0cdc70104aa110c23681c70b6901fe0cd807e85b351f4847419f825e067c000855e81d303a40ccc10b0b6903a6213819901d215ea0cdc255265100d6213819b11d24d1c01a83191cc50b5619e8329171d0a9e129908e828f1bfc2bc412f800200c40a382a7025e124c24c879105aa445a097c031054e04bc0008a0b0b820b840f582591ee61bd42b0849907ae0b5e10081bd095a0c920ffc74f085a1bd42b0881f03fe080416b942481d70f3c73140e78002)) (q (ReplayFast.packedGroup 6 0xecc193800b1a6a226c26883fd06ea0ddc20980ef01722fc403e848f04a2098612d82371bf6327c1628dcc846f36ac11b94f084b738f46fa8d59189909467c8859b0b9a068c2338517055e473211bc8911ffa25440bd89b51c8639041408ca6840f06fc1cf839d000a1cac13a872709d216020a1c143097906fe0df80051b86081a0dfc1bf004a0dc411b8c50837f00141038305037e4e74012825084b3050c00342518932040a121c0e505423b82103c2071a4108f600282d1286508de37281be846b30ec1dc8c3282bb05740724207893206fa102c8b9104106fe9958005061606fc99541f59c9e10746fc41bf800a0c1c6908005004a13c4a578301286500960128415000900960128235103e16bc0df41a9840a327a012c005080e08d4103881f07ba00140fa80cf004a0bfc18294330d9e4e742d585a5046e385c6b58daf1c1a2bac0d442378c3608dc0288e510bf2068a11bcc99192209fc2de4235a656001418581f4841331341008df4840f06ec40f81be83eb07d42838123037616b40df4205865e322a0fad17503e908067288cab121638ca0fac005080e06fc00285a9094a00940efc3b70826070e6fa81f50402077c48581c284030cbc61441f5865e32420f4c82705b9056e6348bfd18c22fec0ad41e7800a0c2c17641df865e361a0e1c32f1b4106fe0c98004835f310c61b88a110a1069e0a38daa834b17cc6fd419f848e30ea012c005082a009202dc32f191635f41618d7e804b00940cf86db00b600148ba80cf011e0dfc31785ab0c36051c02841a1a4c216e49eb81d8828f18bc0a3419f833e1414a328004833f06ec012c005004a064e20383dc804b14140124189a2ce185a0a3c05d028b17cc2fa8cb082770aec06bc2ad247500ae103851f048e2fe2012c0050dca4caca31807d000a00941db85a90056101c053cdfb1876327c6f788a1281900ae2098004804b0edc00286e52656205ca3186e50b52168c995807d010e022c0128251115e36ac31794f100ba50340a2402591721e0c002872b004a00ac197801880571e0c3a68895000a1cac0f6841300d215c450481d2804b22541168193004a00ac0d740618bd6018202bc6e50efd014e13e80e500da29dc0f0401d885604940a081aa800b015c12b818901ae00140298299014e1b0c00e8d810276407c592413b893e095c0f081330521029e0c4800500ae035c029829906e2096c0ca800102060a9c1ca841904ae14148ba944f04022a2c05680a7009a04ec1d64103833644bc15091f2800b035c02b80050d86016a057c27d01ca095c53b814680b7095c2828c87289d007613880d700ae398c009801d003e14141724005800a0f3c02b400581ae015c00282e722e9001600293e10002141402d81a113c1016e28280570b5e0edc06b86cf04b6000401a85ab0b4a02bc6868aeb00b502be11b828e80b7337c6648d0d03523412002c00503fa015a002c3b701ae015c2d78257031207d43bb812321420d1405d8a770eea1dc434b93e104b600042d585a5000a02bc0164005868a1b3c4428103020215d42f18417040a0a3c4538651000a36ac02d81c311a9035e0c4805727f6035c69a818900ae14148ba932b03d2126a029c2e726ca2a6c029419b852e0ab4155913e81af062467a850501ad014e02993a08313023c02b41378a5e04da0aec2971f3104e605a84b482430784148405b9a0e0cbc669405780b6015c0828505116610ac00087830f021b6c54280e880b7016c3a785050242048c545874b00ae0d4c3a58749111a0ed40cf845704ea33d43708442825328d409283b501de09d41b0802e8243016c43f80571f8612642828121146a022c02d874f1a5a221c446812905dd048602d874f1a5a22342c08056818315542b5818880b7141402b81df0002016c0ae8107027203045dc81208183057411180c10db604e4545812300ae10ac53b81e705221602028c05122860a5c89a415d81821b8402b80c10eea10ac39b815f00b61f5400086cf04c104e624c80c08253016c9f080570b02069c189819a8243347468c8cff1a3e0b0c63a40d78efe4eec09140c18182015c21585052656048c53b8a8b277633d4090849b01ae3b1c0f3829082430304282932b02464eec67a805b28f200041428de50f06226c3528a7703da116c366847702720e0c09082090b360962090ca89050a16d409085e5053633fc218894f11fe265c0948d431bd234da094c2d718f634f41618d3a82432a241428121181234246868d05046a0aec25c4121886236ac4a78d43182619a469b40c18a0a1dfc763800128f20c4c02d828500ae03040458087085651340798141286651e420d82d3005e1dfc3068783113651e40f6807d0d4a00041588ef1154609642cd81211a12304c6ac8d36824315c467f40c18efe51e4045808709d607b402b842b0b0208b40908a3480b7141445c86e50f061d3499585a90b46016c09193bb292e110202dc0570a0a129437288b90f0634b41e880c080af096c0f580570a0a1b8402d92d3117e167408384990896057408188650ae9016e02b86cf04b6016c000823d0816000402d825b00ae1b3c11e88c108120fd428281eb13c209742138605186a090c09190a10a0a048c05d8a770db61b8436780010e6e02bc18d857502be0e1c3ea81030bc2166c0948d43182633a46a28c7f0ada) (q (ReplayFast.packedGroup 6 0x18d466b84af275635c445894b700da0ef49d594af02be19841bc42139b6a4eac148837b01e6050420d4205802241220fac4c5064904960928011080e41220f5cbcd286e06a45bf84c483a7536426b412583a6071c3878301082610540088bf1024907a69d584f0824b125409241dfa55615349514125862a03cca1b9423024a177439d823903be079c1a48879179637d20f3c1e91959077e0ef81e703d337dc7268ff51ca9079e3b686d503e9077e65686d5195d074e0089030838f004406a41c3892216d20dfc5d9097d06a6a5b806d295e03cc191418d8ce611920c4c017275d05fe69a86cd02fd061668d86d51a39004624a801082bb031c227414f8a9e084a0a2c7a50ab9050e05e847c82673c4c12141319e260572094c8a505c5047617d853a820f09049a140ff885a04ca04cc185013103161808460817b1c4419840a7914a0f9a051c427029d021637d80bc80d749cc268401189321c1400886ad000601aca3c874d038e028c2d680010109028e24c806b28f200440f540859a322de42678d1080d70044001805b800213ca00dcbab09c637d2008c01b11721b943c18011102e42ac382801b0e561c9c37281ed041600442d4872d0b5a01f41db841303be069c053401b880e006a02bd0f50aca14ac17a80a28037000c008849909d607b424183b70e0a1c9c39682e1002a01f41fe841300ae12dc00d82170a8d00d66fc8dfb0f6637ba00dc0030a8e1cb4209830103da1c3c001874f284a1e0c113889b031200d42f0859b00361be202bc75d0e9a03fc2bf87831512226c02d859b04b608dc6fc8dcd193e37ec5708add01ee1d1431d40118e0a0c1c2038011008f000c2a340118e0a1cac396874f00223fec19040118e9e12643c1889b28f21c1439381ed0e56082c27582170e5a1c3c03e801117e200d620980c4802300d4a12822d00061d3c15f8091008e005c24c87830e0a1c9c241872b09d6166c2cb801100ae4eac336836880af4c4c1458bce806b1c14395872d1ff5005600a9372804b23049ca4005a332043494a40038006009400285070e5a00d2012c0030a0e097c2ce85a7015a015c2bf877f0e9a2ae40128b7d0245009600280030a0e015c3bf830b000621dc12f80570afe1d2c283920725a61dfc04580050e561d340f680ad117e16fc077806b004a13c413780690826074c783406b8006141c02b857f10ee097c3a59207011613ac056812880af000c283825f015a169c2d785ad10ee4b4c00286db0dc2364c24c9207024e048c53b8a8b01de033c78381e7020e358403587490e06178c0128bcf185a550402b406b8006141c002810704461d2427383b480af0c141c94053a66608d201dc06b0449000e0df803b0fd6000c02980570a0a1294042812315160ed42d48d3516f90216029850500ae001418581bf00761fac45c80030f0628d40e383b480af4cac029c6e50077141402b8257037e061401d8003000a0c2c17f877f044650cc1da8053288d015e01d80050616015a03dce191c2e227403d4057810a00ec00280cf05fe50cc99586db0a0a06fc111800300ae2a2c1da813107620edc20a86cf023a393c71e8df50672313208ec59b0385021601d8005019e0bfca19932b0db614140df82230006015c54583b502620ec41db8d6114ee0fcc20a8381070602ec04240eda2ca0ab4917408581da166c08e8dab010904762f294f1031a142c07b8891129e265c0d48ff51c860ea472b40f79bf617dc64f40ed828e069c042c26515d6228470f405780760464002830b0e0900ee690803b000a015c3958727037e000c042827103764f1a042c1bb01cd015e01d81bf01ee000c6f581bb28b100ee07b8003037e001402b8505265628d427587e703da0ec41da81c728f2104c215944d0076226c1db870f00fa0212062c3fd04c102161fe805b0b36098202dc20900b6029a03dca89187a38346b58e171ba237fc6508e190fb605ec21281e880af03dc00294330a0a4cac3f3872b1ff5006e2b880a680071414001801b00ad000e28281bf000609d400283610109017e2a085c72541000e0028003105206fc3a6801b0d7a13fc111805f00f634d411e80790d820814062407b8766087426d405f873a0e7c2c040038a0a0014062830504ea006c0628005019e033406481bf088e050c1b88223082a0ecc1b084bd0512000408e805f09aa01ec1b186e109461e0444d875d06c609d422186e917e20d7c54480bb000612341ba837701da09940a2829d183a1c744e989d512be248422691c724fe225c90a42659b56327c2a28dcc81db37d47288d791956389c6ef843101da07044a54207a2aa0ab490d418d891a12a202fc005019209d406684470856046402f8264828700140628275037e0e7408e814306c212f4240818c840b1b842734143837e0e741d08005019209d406681170232044c0568224823b006c99540c58a0a0dac00d8275037e001451a812304461dfc1d980c500da50cc167808b09a1006e002830b003502e63b887750d86047202fc275022e044c0368143000d006e8ba80050e5606fc13a872709d2081c02f80b9040a1e74282801a80bf001439582750e4e13a421587710eea1ddc02f8a350a1e1b0c1d942518a9e1134a4e856e81733484002830128660c1c10383710e5606fc13a872709d21cb4387842b0a0a021c0458a3503da) (ReplayFast.packedGroup 6 0x44e16a81b0813704fc15b809a82070c04994409b853e446c89e814f229101ae04d806b080e2fc2052c309050d01ae04d8bf100d6026c00082b306e60294089406b82061dd4387809b17e24d14129800108160fd40718373014a01ac08b8c1317e60b1460341038926088c04d8001050a23045b8806b1815026e800809b020606620cdd1130542460a081c3070205066604d87770352026c9dd8102813740040cd86cf0332000c24981c901562eac5a78bc5013609245b987db173a278c5de41c985fe4ca402341b1a2960a84923419b8926066c0d4c003015600045bc419b85ce040a0ccd0010317101c4608493033a1e020b6d31708a102c60588006805f01cc01741698a4a1bc20abc24b04822d120a0c74f03a504fe14f82b7228104e615582b7226504968ac82a124a904668a982a1249d045e60c83bf19dd044e68e83c119c1041e3a28106821f34741e58c0a81c7040c0cd8fd081574e4c5c440918d8611ca043c6a726b101f6343868d251100de01b8041223901b628e8d3480af0804626404582be012a01ccbad02da380a013c7591571007697793bc803307e40f98006801b1264006401180020062006c205003a00340088117192d003624782050022000c01380870072010c25e801d0226045c2d48045000600342168314808b00440218045060a13c2022c0110086205c18280110006009c02184bd0226045c05d815705fe2f3410685c28087000c66b819d095d00ee0fb81f1000d00e600e8011008a01b40488117007622f49a3803904aa06a201dc01d0022011403680910226045c138803b097a015c087804280af0044022806d01220f44021c2ff035100ee008804500da024408981170232000ca5b801d19ae067421b92ed001a04fc021810f27be00ea021c011008a01b40488113296e000c66b819d25da1bd422a403b872609540b4401d891e007200cc01906662a5a00ec05700220814043801d008652bc01d807c8087044c08b842d0086072203ec38b09e1015e00e8011040a044c08b8087000610ac0068057080e009c25e4057840a000c02b81e50305015e008801d040a044c08b80870856010c001819d25da335a01dc381003b004410280870232000c00e803b00ae52bc03e8407062901f600080030176335c0f3840b08124f341fa84f1277601ac8128c811a9235042028cf880d70f2c1df8cec80af00440898117008a10b405e81c9015600bc09f82ff0022072405581e51406000408981170232000c022807d033a195c02b93ab072619ac101818b204a038a01dc01d002208140438003008a00ec0ef80c9080e01ac01387f3097a51340f1403b803a08140438011008a00ec064806b05fe06c201dc205010e004408c8045022610ac05e8141033a13ba00ec01d0076064a038c041280d00ee1028011003a044c215811700060f3401380450192066400384830232021c25e8631058204e40e8813f007e076417f837f082a0e0c355812503ea084c01d888d00e1084e1de944d1a5a4df400541f5918a169c32181eb80be170a092c125286e0ef410a41e780023aec60a401d8022081408c8113022e021c022801d07ba07940efc00303050766008830b040a021c0088113022e04640018045003a41241ee401d80060f3400e8656827f04fc12c401d84e20e8c00e41a18c6a4bec8c4405f834207642a6805e839306a45e641c78856111c31880070392185a06fcf5b01be077a0c4c3670769060e000869282e300040b8412583ca0d640fa40df9eb61ac42a592c6811710ac0c1405799ae4f7c257401588f2002a008c48f00ae071c9e6801100fa12540008125009200546da80871aee0b2c43e840701de01ac0454015824a01240e38011002a062420380de824b000424a8499038e04940088407092e346a0c2c1851bdd071e1188057002212540f38049038e021c51a8213206209e4013831503d60b3c11b805283cf12542478499024a004424b823503cd08de3f5806a83cf123c24a81250932125c11885ad002240c4209841503cd08d662783c51bed08c65f8821380ae126424a8125204a071c0089031062a104c20a80f30bba079a06fc19d0ab21ada02bc48f024a004402b80df07b2125420985ad103e0edc20a81e706fe125a0c2c3491c69037e1ec90308117061468e8c0b1a3207546704057891e022c1c1837f024a00441098315079a1024203840b07ea1254a57800100220b2c06f8499092e33ac6a38c151902352467c842300ae05e444e85b684271adc20385288117123c04540e39a16351c60a80e31a71022e24a820503ca0f74079808b010e02f4216837f076e049400885dd028240c420a81e70932125a102c0010022071c203817196f20d2c68d412582e2049400882050932125411a8231046e084c20385b1095e0c52109c80b0f8e084a11bc12502e208142038495002208d451a8499060206a410783770b6250dc18a4235802205c4112c40701a9084e409815f16c10816102808b0425087672683491be9086e6d58878842704941ec83d102e20044109831502e20c04a044213860206a2102c12507b2071a0b8c49509320494008819d043a05c41028db5095e335a102c011040a18d20b8c21d04261f1c0b888b127de4eaa109c06d296e09c410e80111ae24eac10d88bd0c6a28d40458212843b067400883d107b2)))) (q (q (ReplayFast.packedGroup 6 0xc1c3af4005803600541fe84070e4e1cb41858301060e0b843878393005607b43af808d0b5e0cc42d585a5091e186c29a800900be138409e8005125e48fc917920922f6055c8d9402b860e005424a875e8037005418381c8802b104c00a802b00960e0c19880150db6143c3b88775003600ac1808307036e16bc1e780910b56186c2468499068a0144080805f00b900560158413002900ae396802c802b00ac00d80d5086a0f4c1ed8427002a1a840c6865f05ee1cba015c38300361c9c395830b06020c1c2d9806b03da16bc1db85ab0b4a06ec30d840707fa0f3c02a874f284a508c77882270bc213840158bc50b0606a40494055836e06ec203861b079e0dac02a816f0026015c67a406b803606ec00d84070b5e0c1c17085ab090e546c03581470df1012e06a84270095006e00d8224805b103c06a401b80361b9401680b50b520c1c00686a10e4e07b410588b90f061d2c9f4801305e5006e016848d003502d6243802c8037104c05a8331005a1a84393819309d2101c1b5814327d2004c00d88bf0a0215fc010874f1909006e0a18383080e104c05a81930e4e1cb401683b706160c04183848703da003423b85b502223e44015850b0b06318c0d381b102925094a118227003602fc0bb874f1de217842b8815a829307443d98b99065e2eda0a1c02d0326101c1b58383090e00341838cf503da0cc4350872709d2155c3d4850f0516151a05ac02d06621a843968307016a4fa430d8013028615fc336874f052203ee0068cf4816b159c016c0150e5a00341db830b06020c1c1708331080e104c1c0836b00b202d4016874f284a05b4113822d029203ec37285ad0c36044403540fb86020054994942501f60ef40c9828b0a1e1e8c29682170b6900b605a838306d60e042098407002a1cb4006830b060e00b437285ad0c360152016c0b507060dac1c08413080e0054006830b060e064c215802d0336078c3ba87710202017c2cf41e3801a01520cdc30b060e0cc428786db00ab066c2cf402d86621cac39384e908561cb430d8619117e14040a1866d106a015401687a90116126c2e784b1075601ca0a1c501117e1cac28786db00d102d6185800d060e0e0402c80150e560c0419885a9032602d40a1942502820a2c1d182270a1e149c0cb40b5880e151a004c5df0012176c05a846f096d077e21c8bc0827b2e945ec8bad027a2f7a088c147041100ae088802a83b315fc2ce84b083a70114216852883a32ed41978b9680430f74010810281d310ac074407587c201d207ec62f01f905a6303816882af1a4412840af893e02ba074c8b301d104fe0ff877e80eb1fac03a411984ea0e5a089c49b25be33d2088c111021a4452042c0850232044c09f40b1848e055a041c08301620c7a0e6c4c525d90726006875e838706d400640e38ebe4e0407141b196da1ecc5b741af891a33d20b7c16f27d106a63d981a7a47e0abc963409397522f945d0809317d1066632388c4802b00540b3c1bb00190426047800c802b105400a881f02690056203801480d701ac06bc2bb055e44d2035c0d700d501ee8af892f226900ae8ce810922c9005601585af07061054015865f00f60c1c67a8529082a197c755830b060e00ac1c0836b0b5a169c1ee80e1074a0a2400a819a82530aec157913080f7097c28180ad093616740e68126804f097c61240158c8a190413e80e50b3a126c00e802702ce190c00a401d803a126a015c3010055015e1e7828c80570c2c18381a902521054209802b0246546c1b5838107061c3c02b819901be170a02bca890246137c1db94370e76015c6fa832b028e18e44d989d70332037c3b78f9480af0edc0d38056805710541fe8413035204a409184df0e1e0edc2d484f90b36099c0e481c300f62a24195863f01ee06bc437802b036238720e1c3b70385072638783b7286e1cec0d7ca89038606bc70b8e0d13b238520d7c32b0c7e26bc4e480f7035e072470e88511ba5072631f8bcb014e0aec3fd41c3883a0d2472641a982520c1c0d441b18666029c6b741a987d606e45928a9b01fe0f3c0d0c14d19e904a61c18129060e1054209836b0702186c0d0417f82fe33d20d0c0e10337037c0ccc2af057627b2094c4130b56098c20a865f0a5204a42b4414390b6050a0c4cff9188d05b617e92ec82b31354a2d41438286063c116818905f904a6612837c81fb04a445088ab1d5103e607c80fc80d701ac89b406780ce4e62092c44707690216092808502b1044e15a811282334dfc09282b5023104fe6c7813e82b33ea4916413fa53e14fc9554125a47e3d649134119a58e4a8c2a192c08227323c8ae853f22c5040e0e183dc814f1b54053409b80261a6a042c5490a7a48e2025c0850095020e37f815880df0f3c006406b9baa4582032c16d0e39009603585b300de009403282b280df0094800406587160e341b9809a806f186c30b855500c90096249806b004a00dc037808318a101be03780e2806f038c037830701c6040c037838b0232049434682e101561d7401b82f90226066a037c69d00d60094001806f02ea0682081c0e3060a0b9a041c003066251443f786bf0a1e088a032c06505b6020a035c06b027e4f34001805b0206151a09fc06b027e140445f932f008d04fe9e6806b80d6400415b829f0572451208bc8a112ce030a035c6e500d5) (ReplayFast.packedGroup 6 0x9bc071401f804a00849fc8019019616942d5801f00524fa433080af19e900a607a8440803f03d40788019019e16ac23f8029151d004600f801902c20594001801102b1007e00c816102ca007a012c021022a00640d6803a80430dfc00c825715e62c9407980990341007e00c8003019e01dc0ac401b8692327a00cc08f0032112c00c8487011e007c1f580bb060a0a0a00cc019011e16ac00d848d08fe1d7a00dc0190b4a16cc047801f04ae000c01080c9019a0c1417f8025015a006c17484f4804b007c1828019011e00ba010c019011e007c20a82570006047c1638390803306b400f808f0032121c53b80ff0b56095c01281210042198406693e8804b16ac00c808f08fe06ba010c08f282e00660d6808f003229dc07f800307ae0c5200dc08f02fe126a00cc493003e06dc1db85b30b5e023c2d5825706fe0f3c1eb8383082a186c016811505fe00840c7827d003600940a3801915d200ac02e854911521f746df402581ae037c0124021803e095c04785af0006124c27c837f079e0f5c2d584150c3600b40d680d30b6606641c181b70b4a0082016ccf5184a2c940a6402183d608a41138020803f023c2d98257003e00dc0168127151603bc07880ea805b004c01b93590cca021c953801f0b5600e49e687ab07164e840c081870c364e7c02f802c8073004c08a803726b21984173804f003e095c00094e901b602a40a88293054e400201bc01f0026095c01b812708962a2c0ba804d035500de00f802f89261d7a00fc3d704ae007c1bf8493002604540d680bb090e53a414180d319ea0f3c19182930cd602ca016c0011a25004e091849304ae047c07880ef1536004c075875e802706dc091849304ae047c07980f125d20a340094021807e0082015cdcb1b8217e464c40298cc22a32010c51b0aa6121200fc00304f6335a00ece1b016232aa00dc1291fd900666f78017834a37d2005cc0b1a3a338465e8d18800f001c40f80070b66002a009c37f19e9002e005800707a2003424d837f25be03ea005c00707b2002c002863480171dcc003800507b2002c00983310e4a1ca428984588017001c1ec83d111720014408800b002710b48c4400b9d8e00343b9800b00263f941f88015a84a05f4190401382be1cdc3518530800f001c002819c800f059c003800500520054009800706fe2174205885907ba10ac033802b0015004e00f80078706059c003833100261b6c3b880e9002e0f740dc8019000e0014200801c802f102c0034013800e1ca4459801b000a0cc424d85150f06046c691836d00260112007c1b30019001e0b380070b4a001400380170db61dc41e783d70372006400783ff003b12748c4400f800a001c1e780170eea0f5c20d800f00fd006613e82930122039406281e0802f001c00ac01b079e0dfc0894007800e1dc43ba86db06620e041b58015003212441ee840907ea16742138697000a0cc403f86ff02be15f42cd858d0c3608ac02f8e311c6632946238ddb00c238da00ac005000e1b6c00b83cd002a1a5c7fd93292311005e3ba83dd00fe15d400b40158ee21dd400a807e80331a5c13e8eab002a039422184810215005e21383cd07d1005613e80e50e02057c1d28090800f0e0400d8007002a51f401b849b000a005c2da846b0b16017ca3e870f03da1bc401c8d1306822eea00bc0070af6006c2cd8015006e0f7424d80051d8e005c1ff801919ea10ac1d18d3526c200ea00cc3dd0d72006427585808033166c036849a802b001c01b801b0936005400c83850136076424d85b50b1602140d14019802a001c01b801b06d6006408188bf09d6008200cc037002a001c00d849b00f207642da858b00be068a00ac007006e0dfc1c0857b000a3b1c00a8cf4802f15d47638d230d46004c00b87670e6e11d429c86ff0dfa52ca00ac01b0b4e098c2cd83dd0856126c1d18d35003a4d840df8082800f00dc1ee842b0036126c1bf838106d60eac6328059002a07cc039800703b20f74215849b0b6a040c23884211a6a117400c40078856006c24d8073000a0cc42cd80c11d8e11d407c8007074633d200ac01b07560f7424d8005002a186c783841b0856075c03981d8802b0014632837f00b2006c1d583dd09360cc42d3841b08563b1c00a8f0709b200b422e81d7016e071c01740399c1200e470181891c010116272858b096100de002857500362304198947900d21d3c351811a805b04bc30b401f800a1cd200dc01b003d0096000813b00f5006e2af801b000a009431a402b874a33d200dc01b092a124c002833111661dcc3928729004a0dfc42c808b07ba06e4200802b04ee33d2015c42d03de1274062809e804b102c00dc0050e6a0dfc24a84930ee6006c00fc00500b5006e0028ec707020fd41e680590a623f9424e82df0526007c0b64015806e106a002c4150009002609c8206800b001400a83010662002409a880d1032011421381d28013124c24c848d0d2e1c9c36d87750ee2009404880b9023250941168030800b105400280090b660032002c413080e00240068005002a0c1c2d585af0b4a123c0da8fa30c360e4c29a805f01c10016209801b060e0054396800506ee1c9c395833101ce00b4015875f0b5605ac0f4402d802a0014395801b071e1cb424a81c502e616ac2d987d280571f0409f4005803600140da8009802a)) (q (ReplayFast.packedGroup 6 0x4400e802b0066087400a802300721d6423185a900b900e60018031206221d40134023847e004401880bd11b213f44d689b900a624fc4a98447004500ce2d6801c805700742d68003021200c40799031153a006c0088c3b047637dc01380bb001e0064022830f043a00541fe8dcd0e7a00aa013c00f00060064084803101e640c454e801b008a004400e830f005a009c54d84df0052087400a863d135a26e449f8953004637dc61d83fd005718f44d789c9269e26b449f8dcd104e07043f49321193650bc98a938b04e60b2449294dc804700440018431076e014c107837b069e326c6d64019803237ea00ac21d003600542fb80198692395200ac0f71be9003e00a8105001e00540018013003240c400e8031017a50dc25782d10d861b8c0194019802600540848003003a00c42078db526720674038880f0dea028a00ac019003a004c01880bd00b603543a786df0db214bc10580a105a2005200cc01d002600c400c800f017a1d3c09b401d8002347400e804d00062f141a38048803b00c40158e57000234740188bc506960d1c7298df914f623040fe83f7081a393c5748de3195e0074450802309be0434500932e804732bc6f18e57161e2c2ca4140138062000400980231a3a395c0208bc506960d1c7298df90e9e51e401c8a7b07ee103426f870f1c9e378c3f48cae8083008c018802b8006394c1a481e51bf1008e00980310046000c00880f3001a00ac02080570b5a16a402f80590296026c0f2821d0052051c00d805d1bde37ec03389af269e4f646e69455059a21fc3ab875300ea01a202ec01b06920f1472a83991c69006e00d8cac80b3000c0188059195a0d240f28c9e80b3186c02c806b00ba051c2ea405f8022000c0188c4f0692079461d4059800600c40a981e50309015e009805700450106008800d0062000c000878f0081015e0018031008f0004020cd1b0692079467f4023808208940208031000a008a020c0310002067402d8d1f02e200e4a3c870f09be011c000803114f634643f483f519e5004e01880bd00020104009800311661df439687250e52016c68e85131b3d004e020804d0026035400cc40f02e1004e00788b10062000400884af001a105468d834919fe104412e93390dba006400985d2809f0be43af404d8002347472983490093103c6fc4041882a0672018c031080e010400180012209011e2048c74808300c42038182807f166c6f8403d993e3734608945328fd00c60238314805700ac00681bb0056123c0158041001a013c14f8031036a46fa018c041005613c40318057009e0a7c92d868d0062461401e845112ae248c024800d002201342038547061e0b2401f404d832a067423d804d028a499409581ca809f010401584f10092003493d804f033a11ec02681452516058c02c91cc809f01049298031232a00ac278806300ae49ec03e804e80b313c4020802b001a06540e5812d0b89015e944829f24c5013e01e845112ae248c14382f924d100c601584f1009e0c14018404f801a004408e4041805600340dd802b001a1aa402b804f05460ae400080112306495402f87652372123c927804100861bbc08e924680af018c015404f8056013c031802b0d520032027c02b001a1aa415182b90056120c000838d00ae495c92a92511fb63f5c3428765009e491c17c92a707160dcc92791b900da4932027c6b3087a0e3492b868504d60e3492b8373249a1e34027405782ce00aa01fc2f9249100ae01f8cf500ae0ae4015405799ea451414f802a807f33d415b802b86fe4002007c00f046608842168427007e121c01580610a5100fe246800f813a0394007800100ee0dfc01f806500ae0c1c17c80590eba0dcc03d807f071a01e434680a480ff0dfc7898f2880f70dfc789900480f33e0c832910b029e410203bc42d050602ec03284270a8d00fe072827d085a109c182803e80e30674a1b818280db153c020843b0f1a04b403688cf039601c4423884312ae257411d81db125a271c5228b0129ba05e4a3f87dd128625144a08939043227141cd80950dd609a2039c0fd0c7901be1a38ba280db1a2c3dd93f3119d01ae8f482bb2249019e2f9806680d30a4c33682710cc2073414640218f0600843be4067848e030a028c50300a1019608483ea808b011445688a31ca901166fb889f1bf500c6024819d001a013406e86630cc20044137832102da4f7c24f804506c2194c24a80310c69018644188950f05017e0fd830501b1003e0078385038604ca007c345001e04c202cc42d084e14a202bc0e504fa10b4213803e80ab04941da80cd15350146079802a809f1bbc9928ef6809b00448c481fd0d6d012e37e843e808b01bc9d540438d1a019201fc0432311001e001848d000d00ee92f8f00807323049fe403782f600be04083cb1d4d00b6008800d024500ae008800d024d00a60148df5048a3132014c24d033d00963d9925f207d00862438006803f3b6c2da401981e217ba009c88704aa50da008c013036a0064009801103f60faa009c08f002208bc00c93a5002602ec1bf8283090e112a008c0110042124c0478025003207ec00f40258022006401080cf035a07c40ae8097288e0f5c0214021a256124c008c08f0b66004200fc17527f1004600c801f03f6004400fc257003e006400181bd0112032c063831d0b76) (q (ReplayFast.packedGroup 5 0x37ba004c00100621e3c20680d480070024003800d0006124c027400b801e1fe45f88001000a107410e4009800e137c00680050006000401894230a1203cc54e8563082a003c3fc8bf10002001410e801b00620c3c00c8015083a23646fb8ae11876373405386d50e2a00eca9e8c1126421eb43ec8978800f101c00080d5005a003401880f3153a003c3fc8bf1000a0874001830505fe0c2ca11943700121d7c071821b0d3217943198014800b000c0008031279a035412f805080070004018800301aa00440068e8f0002000c818803101aa03cc008800d153a003c3fc837f076e087401483fd000a137c20a8019002a01cc20e89ad1bee24fc053870f007900160018001206200c406a802d000a0bfca1140058006000481884150002000c818803101aa03cc008800d153a005400787f907ba001414480bd005a12f453b83a3043a0dfc1db81970b32086c0764005801e1fe4001800101aa00448188031001a0f7405e84af179a2234167836b00a9000e000803103ca101c0b84001800a101c01880051182001c9a2821f0016000c12994251fc607f4006800f0ff200045bc810f092602aa005c031000a23040039345043e4bec13e942503fa003400e874f001e1fe405e800127fa1e0c3af804f0e02137c351840b1d8e002c025808a800f001446080310e9e000c010800703160016013800f00260f1c0024013916621f46fd8013000b000c02d801d001e005c002401395c22b74001801d0df2016c3ae800f0ff200045f88c5103ba004c0838dce802f000c015801707fa004a00bc8b31bf6000c37c88270066000c37c8bab049622cc6fd887d11361d743fc80010e2600d400b802512aa40fc08b86cf057621cc3ed89b1135a1c3c6f8899112ee1dfc0c885a509be13dc00f8c3b005e26246f6850b0422055426585510dda010a019c8b31bf6000c5d580310b5630ec040803f049600dc26684df1bae138a015c0030df222cc43d8031049a0f1c1a38bc705862d942018013055236ac5a387130bca077c4a786f102d2073c37989970a1605045de83a901a2093c5a740058006016c00e800f0ff23144459887b00061be4002802b049a0d1c5e38b9d177a0b0c7c08b650e261bcc0ef8daa80572eac6fd8da91be2092c7c0859b0e25001645980030fb600ac5d58dfb1b52092c4aa8713000a16ac61d808103aa2e4c136402b849a0d1c5ce8b4716e6253c1518768804f000c02d80050f6a00c200ec003006222fc53d805b000a51aa009c06f1b99003e00e80130dca003c011c22502e1003e00e8013001e207c6da400f800640c401380c9019a003c00c8109006203cc54e801b008a) (ReplayFast.packedGroup 1 0x400180110045000e00080310006011c0b84003801a0014000800f0ff2001c26f800900060fdc10e802917e2006c0058df718761b544828537007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36658 : (runProg 6 (evenMask 217) (s36658,get4 s36658 0) p36658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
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
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h38 h88 h90 h94 h100 h102 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3092 u44 44),Z6292,(R u1 Z3 1)⟩,⟨(R u94 Z717 94),Z3879,Z7189,(R u94 Z717 94)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z4920,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨Z2377,Z5733,Z2377,Z2377⟩⟩,⟨⟨(R u20 Z158 20),(R u127 Z3251 127),Z6556,(R u20 Z158 20)⟩,⟨(R u20 Z925 20),Z4270,Z7670,(R u20 Z925 20)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5085,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2541,Z5843,Z2541,Z2541⟩⟩,⟨⟨Z353,Z3437,Z6703,Z353⟩,⟨(R u94 Z1111 94),(R (R Z4605 u38 38) u102 102),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u100 Z2073 100),Z5365,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u113 Z2733 113),Z6014,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3692,Z6916,(R u79 Z539 79)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z4795,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2204,Z5484,Z2204,Z2204⟩,⟨(R Z2909 u88 88),Z6160,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3119,Z6347,(R u65 Z26 65)⟩,⟨(R u79 Z745 79),Z4000,Z7236,(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4957 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5789 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u1 Z212 1),(R u63 Z3267 63),Z6586,(R u1 Z212 1)⟩,⟨(R u24 (R u20 Z976 20) 24),Z4312,Z7758,(R u24 (R u20 Z976 20) 24)⟩,⟨Z1886,Z5144,Z1886,Z1886⟩,⟨(R u113 Z2573 113),Z5866,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z401,Z3496,Z6741,Z401⟩,⟨(R Z1177 u88 88),Z4638,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2112,Z5390,Z2112,Z2112⟩,⟨(R Z2778 u38 38),Z6036,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z587 u44 44),Z3737,Z7023,(R Z587 u44 44)⟩,⟨Z1371,Z4837,Z1371,Z1371⟩,⟨(R u108 Z2275 108),Z5505,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u113 Z2953 113),Z6196,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3177,Z6442,(R u1 Z44 1)⟩,⟨(R u15 Z762 15),Z4072,Z7290,(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5010,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u108 Z2491 108),(R (R Z5805 u38 38) u102 102),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R Z269 u38 38),(R u127 Z3299 127),Z6616,(R Z269 u38 38)⟩,⟨Z1025,(R (R Z4436 u38 38) u102 102),Z7837,Z1025⟩,⟨Z1980,Z5188,Z1980,Z1980⟩,⟨(R u113 Z2623 113),Z5942,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3591,Z6769,(R u65 Z447 65)⟩,⟨(R u24 Z1196 24),Z4714,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2143,Z5412,Z2143,Z2143⟩,⟨(R u63 Z2815 63),Z6088,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z621 15),Z3773,Z7067,(R u15 Z621 15)⟩,⟨(R u20 Z1403 20),(R (R Z4872 u38 38) u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2304,Z5634,Z2304,Z2304⟩,⟨(R u90 Z2995 90),Z6224,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u94 Z3221 94),Z6483,(R u1 Z100 1)⟩,⟨(R u79 Z794 79),(R (R Z4156 u38 38) u102 102),Z7387,(R u79 Z794 79)⟩,⟨Z1785,Z5047,Z1785,Z1785⟩,⟨(R u113 Z2525 113),Z5821,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3365,Z6659,(R u15 Z308 15)⟩,⟨Z1076,(R (R Z4519 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2038,(R (R Z5343 u38 38) u102 102),Z2038,Z2038⟩,⟨(R u100 Z2685 100),Z5982,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z486,Z3641,Z6845,Z486⟩,⟨(R u90 Z1264 90),Z4753,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2170,Z5453,Z2170,Z2170⟩,⟨Z2862,Z6120,Z2862,Z2862⟩⟩,⟨⟨Z686,Z3847,Z7157,Z686⟩,⟨Z1464,Z4890,Z1464,Z1464⟩,⟨Z2345,(R (R Z5677 u38 38) u102 102),Z2345,Z2345⟩,⟨(R u63 Z3036 63),Z6255,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3097 u44 44),Z6310,(R u1 Z7 1)⟩,⟨(R u15 Z730 15),Z3883,Z7198,(R u15 Z730 15)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z4941,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨Z2384,Z5737,Z2384,Z2384⟩⟩,⟨⟨Z178,(R u127 Z3255 127),Z6562,Z178⟩,⟨Z960,Z4282,Z7685,Z960⟩,⟨(R u100 Z1856 100),Z5090,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2545 49),Z5848,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3454,Z6708,(R u24 Z365 24)⟩,⟨Z1121,(R (R Z4612 u38 38) u102 102),Z1121,Z1121⟩,⟨(R Z2080 u102 102),Z5369,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u113 Z2744 113),Z6019,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3701,Z6934,(R u79 Z550 79)⟩,⟨(R u90 Z1330 90),Z4800,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2214 u44 44),Z5491,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u49 Z2914 49),Z6167,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3138 63),Z6411,(R u65 Z30 65)⟩,⟨(R u79 Z749 79),Z4017,Z7254,(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4962,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5793 u38 38) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u65 Z225 65),(R u63 Z3271 63),Z6591,(R u65 Z225 65)⟩,⟨(R u20 Z980 20),(R (R Z4334 u38 38) u102 102),Z7766,(R u20 Z980 20)⟩,⟨(R Z1894 u38 38),(R (R Z5160 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2577 113),Z5872,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3528,Z6748,(R Z405 u88 88)⟩,⟨(R u24 (R u20 Z1183 20) 24),Z4660,(R u24 (R u20 Z1183 20) 24),(R u24 (R u20 Z1183 20) 24)⟩,⟨Z2121,Z5396,Z2121,Z2121⟩,⟨Z2790,Z6054,Z2790,Z2790⟩⟩,⟨⟨(R Z591 u44 44),Z3746,Z7038,(R Z591 u44 44)⟩,⟨Z1381,Z4848,Z1381,Z1381⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z5599 u38 38) u102 102),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z2961,Z6202,Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3191,Z6448,(R u65 Z64 65)⟩,⟨(R u15 Z766 15),(R (R Z4088 u38 38) u102 102),Z7304,(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5023 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u108 Z2499 108),(R (R Z5809 u38 38) u102 102),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨Z276,Z3318,Z6622,Z276⟩,⟨Z1046,Z4460,Z7851,Z1046⟩,⟨Z1990,Z5316,Z1990,Z1990⟩,⟨(R u113 Z2634 113),Z5955,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z455,Z3613,Z6778,Z455⟩,⟨(R u24 (R u20 Z1200 20) 24),Z4736,(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨Z2153,Z5416,Z2153,Z2153⟩,⟨(R u127 Z2834 127),Z6096,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z645 79),Z3792,Z7112,(R u79 Z645 79)⟩,⟨Z1413,Z4876,Z1413,Z1413⟩,⟨Z2319,Z5647,Z2319,Z2319⟩,⟨(R u90 Z3006 90),Z6230,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 Z3233 63),Z6488,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4172,Z7431,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1789 u36 36),Z5053,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2529 113),Z5826,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3376,Z6667,(R u15 Z317 15)⟩,⟨Z1082,Z4544,Z1082,Z1082⟩,⟨(R (R Z2051 u36 36) u38 38),Z5348,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2700,Z5992,Z2700,Z2700⟩⟩,⟨⟨Z498,Z3647,Z6868,Z498⟩,⟨Z1287,Z4763,Z1287,Z1287⟩,⟨(R u108 Z2174 108),Z5459,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u24 Z2874 24),Z6131,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R Z694 u30 30),Z3859,Z7167,(R Z694 u30 30)⟩,⟨(R Z1470 u30 30),Z4897,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2351,Z5703,Z2351,Z2351⟩,⟨(R u127 Z3050 127),Z6264,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u108 Z3107 108),Z6319,(R u1 Z18 1)⟩,⟨(R u15 Z735 15),Z3902,Z7220,(R u15 Z735 15)⟩,⟨(R u94 Z1542 94),Z4946,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2395 u102 102),Z5741,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R Z188 u84 84),(R u127 Z3259 127),Z6567,(R Z188 u84 84)⟩,⟨(R Z966 u84 84),Z4298,Z7744,(R Z966 u84 84)⟩,⟨(R u100 Z1860 100),Z5098,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2549 49),Z5853,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3462,Z6714,(R u24 Z372 24)⟩,⟨(R u24 Z1130 24),(R (R Z4616 u38 38) u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2096,(R (R Z5382 u38 38) u102 102),Z2096,Z2096⟩,⟨Z2755,Z6024,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z557 79),Z3710,Z6975,(R u79 Z557 79)⟩,⟨(R u90 Z1334 90),Z4807,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u108 Z2223 108),Z5495,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u49 Z2929 49),Z6174,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3153 127),Z6418,Z35⟩,⟨(R u79 Z753 79),Z4040,Z7275,(R u79 Z753 79)⟩,⟨(R Z1629 u30 30),Z4980,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2468,(R (R Z5797 u38 38) u102 102),Z2468,Z2468⟩⟩,⟨⟨(R u65 Z233 65),(R u127 Z3291 127),Z6596,(R u65 Z233 65)⟩,⟨(R u20 Z984 20),Z4354,Z7783,(R u20 Z984 20)⟩,⟨Z1912,(R (R Z5164 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u49 Z2596 49),Z5890,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3560,Z6754,(R u1 Z423 1)⟩,⟨(R u24 (R u20 Z1188 20) 24),Z4684,(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨Z2130,Z5400,Z2130,Z2130⟩,⟨Z2801,Z6064,Z2801,Z2801⟩⟩,⟨⟨(R u108 Z604 108),Z3760,Z7047,(R u108 Z604 108)⟩,⟨Z1390,Z4855,Z1390,Z1390⟩,⟨(R u108 Z2287 108),Z5606,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z2976,Z6210,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3201 u30 30),Z6458,(R u65 Z68 65)⟩,⟨(R u79 Z786 79),Z4112,Z7334,(R u79 Z786 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5027 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2511 49),(R (R Z5813 u38 38) u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z290,Z3323,Z6628,Z290⟩,⟨Z1053,(R (R Z4480 u38 38) u102 102),Z1053,Z1053⟩,⟨Z2019,Z5321,Z2019,Z2019⟩,⟨Z2652,Z5960,Z2652,Z2652⟩⟩,⟨⟨Z470,Z3618,Z6815,Z470⟩,⟨Z1247,Z4743,Z1247,Z1247⟩,⟨(R Z2157 u44 44),Z5436,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z2846 127),Z6103,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z656 79),Z3813,Z7117,(R u79 Z656 79)⟩,⟨(R u90 Z1424 90),Z4880,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2329,Z5659,Z2329,Z2329⟩,⟨(R u90 Z3011 90),Z6236,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 Z3239 63),Z6536,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4188,Z7575,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1799 100),Z5076,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2533 113),Z5830,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3408,Z6672,(R u79 Z331 79)⟩,⟨(R u24 Z1089 24),(R (R Z4592 u38 38) u102 102),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2055 u36 36),Z5352,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u49 Z2712 49),Z5998,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z507,Z3663,Z6881,Z507⟩,⟨(R u90 Z1318 90),Z4784,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2178 108),Z5463,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2886,Z6139,Z2886,Z2886⟩⟩,⟨⟨(R u94 Z705 94),Z3864,Z7173,(R u94 Z705 94)⟩,⟨(R u94 Z1482 94),Z4902,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2358,(R (R Z5719 u38 38) u102 102),Z2358,Z2358⟩,⟨(R u127 Z3061 127),Z6272,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u108 Z3114 108),Z6338,(R u65 Z22 65)⟩,⟨(R u15 Z741 15),Z3980,Z7230,(R u15 Z741 15)⟩,⟨(R u94 Z1546 94),Z4951,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R Z2399 u102 102),Z5749,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R u1 Z201 1),(R u127 Z3263 127),Z6576,(R u1 Z201 1)⟩,⟨(R u20 Z972 20),Z4303,Z7752,(R u20 Z972 20)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5123,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2569 113),Z5858,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z392,Z3488,Z6731,Z392⟩,⟨Z1167,Z4628,Z1167,Z1167⟩,⟨Z2107,(R (R Z5386 u38 38) u102 102),Z2107,Z2107⟩,⟨(R Z2774 u38 38),Z6031,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z573,Z3722,Z6997,Z573⟩,⟨Z1364,Z4812,Z1364,Z1364⟩,⟨(R u108 Z2269 108),Z5500,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u113 Z2943 113),Z6186,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3164 127),Z6428,(R u1 Z40 1)⟩,⟨Z758,Z4059,Z7282,Z758⟩,⟨Z1659,Z4999,Z1659,Z1659⟩,⟨(R Z2476 u44 44),(R (R Z5801 u38 38) u102 102),(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨Z244,(R u127 Z3295 127),Z6604,Z244⟩,⟨(R u24 (R u20 Z988 20) 24),Z4366,Z7804,(R u24 (R u20 Z988 20) 24)⟩,⟨(R Z1922 u102 102),Z5175,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2610 49),Z5926,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3575,Z6762,(R u65 Z437 65)⟩,⟨(R u24 Z1192 24),Z4704,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2135,Z5405,Z2135,Z2135⟩,⟨(R Z2805 u102 102),Z6072,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u108 Z610 108),Z3764,Z7056,(R u108 Z610 108)⟩,⟨(R u20 Z1399 20),(R (R Z4868 u38 38) u102 102),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2300,(R (R Z5620 u38 38) u102 102),Z2300,Z2300⟩,⟨(R Z2989 u26 26),Z6219,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩⟩,⟨⟨⟨Z87,(R u94 Z3212 94),Z6468,Z87⟩,⟨(R u79 Z790 79),Z4132,Z7356,(R u79 Z790 79)⟩,⟨(R Z1763 u102 102),Z5036,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2518 49),Z5817,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3351,Z6640,(R Z297 u102 102)⟩,⟨Z1071,Z4500,Z1071,Z1071⟩,⟨Z2027,Z5325,Z2027,Z2027⟩,⟨Z2678,Z5966,Z2678,Z2678⟩⟩,⟨⟨(R Z482 u26 26),Z3633,Z6827,(R Z482 u26 26)⟩,⟨(R Z1257 u26 26),Z4748,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2165 108),(R (R Z5445 u38 38) u102 102),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z2852 127),Z6108,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z671,Z3828,Z7136,Z671⟩,⟨(R u90 Z1433 90),Z4885,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2339,(R (R Z5672 u38 38) u102 102),Z2339,Z2339⟩,⟨(R u63 Z3023 63),Z6246,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u63 Z3247 63),Z6544,(R u65 Z130 65)⟩,⟨(R u90 Z908 90),Z4262,Z7648,(R u90 Z908 90)⟩,⟨(R u100 Z1847 100),Z5081,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2537 113),Z5838,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3420,Z6696,(R u79 Z341 79)⟩,⟨(R u94 Z1107 94),(R (R Z4598 u38 38) u102 102),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u100 Z2063 100),Z5360,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u49 Z2719 49),Z6004,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3686,Z6910,(R u15 Z518 15)⟩,⟨(R u90 Z1322 90),(R (R Z4790 u38 38) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2182,(R (R Z5477 u38 38) u102 102),Z2182,Z2182⟩,⟨Z2899,Z6148,Z2899,Z2899⟩⟩,⟨⟨(R u94 Z713 94),Z3874,Z7184,(R u94 Z713 94)⟩,⟨(R u94 Z1529 94),(R (R Z4912 u38 38) u102 102),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2367,(R (R Z5723 u38 38) u102 102),Z2367,Z2367⟩,⟨Z3071,Z6284,Z3071,Z3071⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3094 u44 44),Z6298,(R u1 Z4 1)⟩,⟨Z719,Z3880,Z7190,Z719⟩,⟨(R u94 Z1534 94),Z4937,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2378,Z5734,Z2378,Z2378⟩⟩,⟨⟨(R Z163 u36 36),(R u127 Z3252 127),Z6558,(R Z163 u36 36)⟩,⟨(R u20 Z926 20),Z4272,Z7671,(R u20 Z926 20)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5086,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u49 Z2542 49),Z5844,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z354,Z3439,Z6704,Z354⟩,⟨Z1112,(R (R Z4606 u38 38) u102 102),Z1112,Z1112⟩,⟨(R u100 Z2074 100),Z5366,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u113 Z2738 113),Z6015,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3696,Z6920,(R u79 Z543 79)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z4796,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R Z2210 u44 44),Z5488,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2910 u88 88),Z6162,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3124,Z6348,(R u65 Z27 65)⟩,⟨(R u79 Z746 79),Z4006,Z7250,(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4958,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5790 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u1 Z213 1),(R u63 Z3268 63),Z6587,(R u1 Z213 1)⟩,⟨(R u24 (R u20 Z977 20) 24),Z4318,Z7763,(R u24 (R u20 Z977 20) 24)⟩,⟨Z1891,(R (R Z5157 u38 38) u102 102),Z1891,Z1891⟩,⟨(R u113 Z2574 113),Z5869,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3517,Z6742,(R Z402 u88 88)⟩,⟨(R Z1179 u88 88),Z4648,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2115,Z5393,Z2115,Z2115⟩,⟨(R Z2779 u38 38),Z6038,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z588 u44 44),Z3739,Z7026,(R Z588 u44 44)⟩,⟨Z1375,(R (R Z4840 u38 38) u102 102),Z1375,Z1375⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5506,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u113 Z2955 113),Z6198,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3182,Z6444,(R u1 Z45 1)⟩,⟨(R u15 Z763 15),Z4080,Z7291,(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5011,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u108 Z2492 108),(R (R Z5806 u38 38) u102 102),(R u108 Z2492 108),(R u108 Z2492 108)⟩⟩,⟨⟨(R Z270 u38 38),(R u127 Z3300 127),Z6618,(R Z270 u38 38)⟩,⟨Z1032,Z4440,Z7839,Z1032⟩,⟨Z1983,Z5190,Z1983,Z1983⟩,⟨(R u113 Z2624 113),Z5943,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3593,Z6775,(R u65 Z449 65)⟩,⟨(R u24 Z1197 24),Z4720,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2144,Z5413,Z2144,Z2144⟩,⟨(R u63 Z2820 63),Z6091,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z622 15),Z3774,Z7080,(R u15 Z622 15)⟩,⟨Z1404,(R (R Z4873 u38 38) u102 102),Z1404,Z1404⟩,⟨Z2312,Z5636,Z2312,Z2312⟩,⟨(R u90 Z2998 90),Z6226,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u94 Z3222 94),Z6484,(R u1 Z101 1)⟩,⟨Z810,Z4160,Z7395,Z810⟩,⟨(R Z1786 u36 36),Z5048,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2526 113),Z5822,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3372,Z6660,(R u15 Z309 15)⟩,⟨(R u24 Z1077 24),(R (R Z4520 u38 38) u102 102),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2039,Z5344,Z2039,Z2039⟩,⟨(R u100 Z2687 100),Z5984,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u90 Z488 90),Z3642,Z6847,(R u90 Z488 90)⟩,⟨(R u90 Z1265 90),Z4757,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2171,(R (R Z5455 u38 38) u102 102),Z2171,Z2171⟩,⟨Z2871,Z6122,Z2871,Z2871⟩⟩,⟨⟨Z689,Z3848,Z7159,Z689⟩,⟨Z1465,Z4891,Z1465,Z1465⟩,⟨Z2347,(R (R Z5678 u38 38) u102 102),Z2347,Z2347⟩,⟨(R u63 Z3037 63),Z6256,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u108 Z3100 108),Z6311,(R u1 Z8 1)⟩,⟨(R u15 Z731 15),Z3885,Z7199,(R u15 Z731 15)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z4943 u38 38) u102 102),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2386,Z5738,Z2386,Z2386⟩⟩,⟨⟨(R u100 Z180 100),(R u127 Z3256 127),Z6563,(R u100 Z180 100)⟩,⟨Z961,Z4284,Z7686,Z961⟩,⟨(R u100 Z1857 100),(R (R Z5093 u38 38) u102 102),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2546 49),Z5849,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z366,Z3456,Z6710,Z366⟩,⟨(R u94 Z1122 94),(R (R Z4613 u38 38) u102 102),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2083,Z5370,Z2083,Z2083⟩,⟨(R u113 Z2745 113),Z6020,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3703,Z6943,(R u79 Z551 79)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z4802,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u108 Z2217 108),Z5492,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u49 Z2920 49),Z6168,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3140 63),Z6412,(R u65 Z31 65)⟩,⟨(R u79 Z750 79),Z4018,Z7255,(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4963,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5794 u38 38) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u65 Z226 65),(R u63 Z3272 63),Z6592,(R u65 Z226 65)⟩,⟨(R u24 (R u20 Z981 20) 24),(R (R Z4336 u38 38) u102 102),Z7767,(R u24 (R u20 Z981 20) 24)⟩,⟨(R Z1896 u38 38),(R (R Z5161 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2593,Z5882,Z2593,Z2593⟩⟩,⟨⟨Z406,Z3539,Z6749,Z406⟩,⟨(R u24 Z1184 24),Z4664,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2122,Z5397,Z2122,Z2122⟩,⟨Z2792,Z6056,Z2792,Z2792⟩⟩,⟨⟨Z593,Z3756,Z7041,Z593⟩,⟨Z1382,(R (R Z4850 u38 38) u102 102),Z1382,Z1382⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5601,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z2965,Z6203,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3194,Z6454,(R u65 Z65 65)⟩,⟨(R u15 Z767 15),Z4092,Z7305,(R u15 Z767 15)⟩,⟨Z1712,(R (R Z5024 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2504,(R (R Z5810 u38 38) u102 102),Z2504,Z2504⟩⟩,⟨⟨Z284,Z3319,Z6623,Z284⟩,⟨Z1048,Z4464,Z7852,Z1048⟩,⟨Z2001,(R (R Z5318 u38 38) u102 102),Z2001,Z2001⟩,⟨(R u113 Z2635 113),Z5956,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z459,Z3614,Z6781,Z459⟩,⟨(R u24 (R u20 Z1201 20) 24),Z4738,(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨Z2154,Z5417,Z2154,Z2154⟩,⟨(R u127 Z2837 127),Z6099,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z646 79),Z3794,Z7114,(R u79 Z646 79)⟩,⟨(R u20 Z1414 20),Z4877,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2321,Z5649,Z2321,Z2321⟩,⟨(R u90 Z3007 90),Z6231,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u63 Z3235 63),Z6490,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4176,Z7432,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1796 100),Z5055,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2530 113),Z5827,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3378,Z6668,(R u15 Z318 15)⟩,⟨Z1083,Z4548,Z1083,Z1083⟩,⟨(R (R Z2052 u36 36) u38 38),Z5349,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2701 49),Z5994,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u90 Z499 90),Z3649,Z6870,(R u90 Z499 90)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z4765,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 Z2175 108),Z5460,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u24 Z2875 24),Z6132,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z695 u30 30),Z3860,Z7169,(R Z695 u30 30)⟩,⟨(R Z1471 u30 30),Z4898,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2352,Z5705,Z2352,Z2352⟩,⟨(R u127 Z3051 127),Z6266,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u108 Z3109 108),Z6320,(R u65 Z19 65)⟩,⟨(R u15 Z736 15),Z3910,Z7225,(R u15 Z736 15)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z4948,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R Z2396 u102 102),Z5743,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨Z194,(R u127 Z3260 127),Z6568,Z194⟩,⟨(R Z967 u84 84),Z4300,Z7747,(R Z967 u84 84)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5099,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u49 Z2550 49),Z5854,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z380,Z3463,Z6719,Z380⟩,⟨(R u24 Z1133 24),(R (R Z4617 u38 38) u102 102),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2099,(R (R Z5383 u38 38) u102 102),Z2099,Z2099⟩,⟨Z2757,Z6026,Z2757,Z2757⟩⟩,⟨⟨Z562,Z3716,Z6978,Z562⟩,⟨(R u90 Z1338 90),Z4809,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u108 Z2224 108),Z5496,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u49 Z2930 49),Z6176,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3154 127),Z6420,(R u1 Z36 1)⟩,⟨(R u79 Z754 79),Z4052,Z7276,(R u79 Z754 79)⟩,⟨(R u94 Z1644 94),(R (R Z4982 u38 38) u102 102),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2469,(R (R Z5798 u38 38) u102 102),Z2469,Z2469⟩⟩,⟨⟨(R u65 Z237 65),(R u127 Z3292 127),Z6599,(R u65 Z237 65)⟩,⟨(R u20 Z985 20),Z4355,Z7786,(R u20 Z985 20)⟩,⟨(R Z1918 u102 102),Z5166,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2597 49),Z5891,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3561,Z6757,(R u1 Z426 1)⟩,⟨(R u24 (R u20 Z1189 20) 24),Z4692,(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨Z2131,Z5401,Z2131,Z2131⟩,⟨(R Z2802 u102 102),Z6067,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z605,Z3761,Z7049,Z605⟩,⟨Z1392,Z4856,Z1392,Z1392⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5607,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z2977,Z6211,Z2977,Z2977⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3203 u30 30),Z6460,(R u65 Z69 65)⟩,⟨(R u79 Z787 79),Z4116,Z7340,(R u79 Z787 79)⟩,⟨(R Z1736 u36 36),(R (R Z5028 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2514 49),(R (R Z5814 u38 38) u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z294,Z3324,Z6630,Z294⟩,⟨Z1063,Z4484,Z1063,Z1063⟩,⟨Z2022,Z5322,Z2022,Z2022⟩,⟨(R u20 Z2656 20),Z5962,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨Z472,Z3619,Z6819,Z472⟩,⟨Z1248,Z4744,Z1248,Z1248⟩,⟨(R Z2159 u44 44),Z5439,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z2847 127),Z6104,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z657 79),Z3816,Z7131,(R u79 Z657 79)⟩,⟨Z1426,Z4881,Z1426,Z1426⟩,⟨Z2330,Z5660,Z2330,Z2330⟩,⟨Z3012,Z6242,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 Z3241 63),Z6537,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4254,Z7576,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,Z5077,Z1808,Z1808⟩,⟨(R u113 Z2534 113),Z5833,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3412,Z6691,(R u79 Z334 79)⟩,⟨(R u24 Z1092 24),(R (R Z4593 u38 38) u102 102),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5354 u38 38) u102 102),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2713 49),Z5999,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z512,Z3665,Z6901,Z512⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4786,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2179,(R (R Z5473 u38 38) u102 102),Z2179,Z2179⟩,⟨Z2888,Z6140,Z2888,Z2888⟩⟩,⟨⟨(R u94 Z707 94),Z3866,Z7176,(R u94 Z707 94)⟩,⟨Z1499,Z4905,Z1499,Z1499⟩,⟨Z2360,(R (R Z5720 u38 38) u102 102),Z2360,Z2360⟩,⟨(R u127 Z3062 127),Z6278,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3115,Z6339,(R u65 Z23 65)⟩,⟨(R u79 Z742 79),Z3986,Z7231,(R u79 Z742 79)⟩,⟨(R u94 Z1550 94),Z4953,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R Z2400 u102 102),Z5750,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R u1 Z206 1),Z3264,Z6578,(R u1 Z206 1)⟩,⟨(R u20 Z973 20),Z4304,Z7753,(R u20 Z973 20)⟩,⟨(R u100 Z1867 100),Z5124,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2570 113),Z5863,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z394,Z3491,Z6732,Z394⟩,⟨Z1168,Z4632,Z1168,Z1168⟩,⟨Z2108,(R (R Z5387 u38 38) u102 102),Z2108,Z2108⟩,⟨Z2775,Z6032,Z2775,Z2775⟩⟩,⟨⟨Z576,Z3724,Z7000,Z576⟩,⟨Z1366,Z4827,Z1366,Z1366⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5502,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u113 Z2946 113),Z6188,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3165 127),Z6436,(R u1 Z41 1)⟩,⟨(R u15 Z759 15),Z4060,Z7287,(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5003 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2477 u44 44),(R (R Z5802 u38 38) u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨Z247,(R u127 Z3296 127),Z6607,Z247⟩,⟨(R u24 (R u20 Z989 20) 24),Z4368,Z7807,(R u24 (R u20 Z989 20) 24)⟩,⟨Z1923,Z5178,Z1923,Z1923⟩,⟨Z2619,Z5930,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z440 65),Z3578,Z6763,(R u65 Z440 65)⟩,⟨(R u24 (R u20 Z1193 20) 24),Z4708,(R u24 (R u20 Z1193 20) 24),(R u24 (R u20 Z1193 20) 24)⟩,⟨Z2136,Z5406,Z2136,Z2136⟩,⟨Z2806,Z6079,Z2806,Z2806⟩⟩,⟨⟨(R u108 Z611 108),Z3765,Z7058,(R u108 Z611 108)⟩,⟨Z1400,(R (R Z4869 u38 38) u102 102),Z1400,Z1400⟩,⟨Z2301,(R (R Z5621 u38 38) u102 102),Z2301,Z2301⟩,⟨(R Z2990 u26 26),Z6220,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩⟩,⟨⟨⟨Z88,Z3217,Z6472,Z88⟩,⟨(R u79 Z791 79),Z4140,Z7359,(R u79 Z791 79)⟩,⟨Z1765,Z5038,Z1765,Z1765⟩,⟨(R u49 Z2520 49),Z5818,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3352,Z6644,(R Z298 u102 102)⟩,⟨Z1072,Z4512,Z1072,Z1072⟩,⟨Z2028,Z5326,Z2028,Z2028⟩,⟨(R u100 Z2679 100),Z5968,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R Z483 u26 26),Z3635,Z6841,(R Z483 u26 26)⟩,⟨(R Z1259 u26 26),Z4749,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2166 108),Z5447,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2855,Z6112,Z2855,Z2855⟩⟩,⟨⟨Z676,Z3829,Z7139,Z676⟩,⟨Z1439,Z4886,Z1439,Z1439⟩,⟨Z2342,(R (R Z5673 u38 38) u102 102),Z2342,Z2342⟩,⟨(R u63 Z3024 63),Z6247,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨Z139,(R u127 Z3248 127),Z6547,Z139⟩,⟨(R Z913 u84 84),Z4263,Z7649,(R Z913 u84 84)⟩,⟨(R u100 Z1848 100),Z5082,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2538 113),Z5839,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3432,Z6697,(R u79 Z343 79)⟩,⟨Z1108,(R (R Z4600 u38 38) u102 102),Z1108,Z1108⟩,⟨Z2064,Z5361,Z2064,Z2064⟩,⟨(R u113 Z2727 113),Z6006,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3689,Z6913,(R u15 Z519 15)⟩,⟨(R u90 Z1323 90),Z4791,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2187,(R (R Z5478 u38 38) u102 102),Z2187,Z2187⟩,⟨Z2906,Z6155,Z2906,Z2906⟩⟩,⟨⟨(R u94 Z714 94),Z3875,Z7185,(R u94 Z714 94)⟩,⟨(R u94 Z1530 94),Z4916,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2369 u38 38),(R (R Z5724 u38 38) u102 102),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3073,Z6286,Z3073,Z3073⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3095 u44 44),Z6302,(R u1 Z5 1)⟩,⟨(R u15 Z726 15),Z3881,Z7192,(R u15 Z726 15)⟩,⟨(R u94 Z1536 94),Z4939,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2380,Z5735,Z2380,Z2380⟩⟩,⟨⟨Z172,(R u127 Z3253 127),Z6559,Z172⟩,⟨Z935,(R (R Z4278 u38 38) u102 102),Z7677,Z935⟩,⟨(R u100 Z1854 100),Z5087,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2543 49),Z5846,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3451,Z6706,(R u24 Z356 24)⟩,⟨(R u94 Z1119 94),(R (R Z4608 u38 38) u102 102),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u100 Z2075 100),Z5367,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u113 Z2739 113),Z6016,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3697,Z6929,(R u79 Z544 79)⟩,⟨(R u90 Z1328 90),Z4797,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2211 u44 44),Z5489,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2911 u88 88),Z6163,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3127 63),Z6402,(R u65 Z28 65)⟩,⟨(R u79 Z747 79),(R (R Z4014 u38 38) u102 102),Z7251,(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4959,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5791 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z218,(R u63 Z3269 63),Z6588,Z218⟩,⟨(R u20 Z978 20),Z4320,Z7764,(R u20 Z978 20)⟩,⟨(R Z1892 u38 38),(R (R Z5158 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2575 113),Z5870,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3522,Z6744,(R Z403 u88 88)⟩,⟨(R Z1180 u88 88),Z4657,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2116,Z5394,Z2116,Z2116⟩,⟨Z2781,Z6040,Z2781,Z2781⟩⟩,⟨⟨(R Z589 u44 44),Z3741,Z7033,(R Z589 u44 44)⟩,⟨Z1376,Z4842,Z1376,Z1376⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5507,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u113 Z2956 113),Z6199,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3185,Z6446,(R u65 Z62 65)⟩,⟨(R u15 Z764 15),(R (R Z4085 u38 38) u102 102),Z7292,(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5021 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u108 Z2493 108),(R (R Z5807 u38 38) u102 102),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R Z272 u38 38),Z3316,Z6619,(R Z272 u38 38)⟩,⟨Z1038,Z4454,Z7841,Z1038⟩,⟨Z1984,Z5192,Z1984,Z1984⟩,⟨(R u113 Z2632 113),Z5947,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3595,Z6776,(R u65 Z450 65)⟩,⟨(R u24 Z1198 24),Z4733,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2145,Z5414,Z2145,Z2145⟩,⟨(R u63 Z2824 63),Z6092,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z633 15),Z3787,Z7081,(R u15 Z633 15)⟩,⟨(R u20 Z1411 20),(R (R Z4874 u38 38) u102 102),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2313,Z5638,Z2313,Z2313⟩,⟨(R u90 Z3001 90),Z6227,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u94 Z3223 94),Z6486,(R u1 Z103 1)⟩,⟨Z811,Z4164,Z7396,Z811⟩,⟨(R Z1787 u36 36),Z5050,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2527 113),Z5823,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3373,Z6663,(R u15 Z314 15)⟩,⟨(R u24 Z1079 24),Z4527,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2040,Z5345,Z2040,Z2040⟩,⟨(R u100 Z2690 100),Z5990,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z496,Z3644,Z6865,Z496⟩,⟨(R u90 Z1268 90),(R (R Z4759 u38 38) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2172,Z5457,Z2172,Z2172⟩,⟨(R u24 Z2872 24),Z6123,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z692 u30 30),Z3854,Z7160,(R Z692 u30 30)⟩,⟨Z1467,Z4893,Z1467,Z1467⟩,⟨Z2348,(R (R Z5679 u38 38) u102 102),Z2348,Z2348⟩,⟨(R u127 Z3045 127),Z6260,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u108 Z3105 108),Z6312,(R u1 Z9 1)⟩,⟨(R u15 Z733 15),Z3886,Z7200,(R u15 Z733 15)⟩,⟨(R u94 Z1540 94),Z4944,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2390,Z5739,Z2390,Z2390⟩⟩,⟨⟨(R u100 Z182 100),(R u127 Z3257 127),Z6564,(R u100 Z182 100)⟩,⟨(R Z964 u84 84),Z4286,Z7687,(R Z964 u84 84)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5095,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u49 Z2547 49),Z5850,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3458,Z6711,(R u24 Z369 24)⟩,⟨(R Z1125 u88 88),(R (R Z4614 u38 38) u102 102),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2084,Z5371,Z2084,Z2084⟩,⟨Z2750,Z6022,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z555 79),Z3706,Z6944,(R u79 Z555 79)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R (R Z4804 u38 38) u102 102),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u108 Z2218 108),Z5493,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u49 Z2921 49),Z6170,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3151 127),Z6414,(R u65 Z32 65)⟩,⟨(R u79 Z751 79),Z4034,Z7256,(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4964,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5795 u38 38) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u65 Z227 65),(R u63 Z3273 63),Z6594,(R u65 Z227 65)⟩,⟨(R u24 (R u20 Z982 20) 24),Z4348,Z7768,(R u24 (R u20 Z982 20) 24)⟩,⟨Z1897,(R (R Z5162 u38 38) u102 102),Z1897,Z1897⟩,⟨Z2594,Z5886,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z414 1),Z3553,Z6751,(R u1 Z414 1)⟩,⟨(R u24 Z1185 24),Z4676,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2125,Z5398,Z2125,Z2125⟩,⟨Z2794,Z6062,Z2794,Z2794⟩⟩,⟨⟨(R u108 Z601 108),Z3758,Z7043,(R u108 Z601 108)⟩,⟨Z1388,Z4852,Z1388,Z1388⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5602,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z2966,Z6204,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3198,Z6455,(R u65 Z66 65)⟩,⟨(R u15 Z768 15),Z4104,Z7320,(R u15 Z768 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5025 u38 38) u102 102),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2509 49),(R (R Z5811 u38 38) u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z285,Z3320,Z6624,Z285⟩,⟨Z1051,Z4468,Z1051,Z1051⟩,⟨Z2015,Z5319,Z2015,Z2015⟩,⟨(R u113 Z2636 113),Z5958,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z460,Z3615,Z6789,Z460⟩,⟨(R u24 Z1202 24),Z4740,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2155,Z5431,Z2155,Z2155⟩,⟨(R u127 Z2840 127),Z6100,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z647 79),Z3810,Z7115,(R u79 Z647 79)⟩,⟨(R u90 Z1421 90),Z4878,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2326,(R (R Z5654 u38 38) u102 102),Z2326,Z2326⟩,⟨(R u90 Z3009 90),Z6232,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z3237 63),Z6492,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4180,Z7472,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1797 100),Z5073,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2531 113),Z5828,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3380,Z6669,(R u15 Z320 15)⟩,⟨Z1086,Z4551,Z1086,Z1086⟩,⟨(R (R Z2053 u36 36) u38 38),Z5350,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),Z5995,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3651,Z6873,(R u90 Z501 90)⟩,⟨(R u90 Z1316 90),Z4766,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2176 108),Z5461,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u24 Z2878 24),Z6135,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z696 u30 30),Z3861,Z7170,(R Z696 u30 30)⟩,⟨(R u94 Z1478 94),Z4899,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2354,(R (R Z5717 u38 38) u102 102),Z2354,Z2354⟩,⟨(R u127 Z3056 127),Z6268,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u108 Z3111 108),Z6328,(R u65 Z20 65)⟩,⟨(R u15 Z737 15),(R (R Z3938 u38 38) u102 102),Z7228,(R u15 Z737 15)⟩,⟨(R u94 (R u90 Z1544 90) 94),Z4949,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨Z2397,Z5747,Z2397,Z2397⟩⟩,⟨⟨(R u1 Z195 1),(R u127 Z3261 127),Z6571,(R u1 Z195 1)⟩,⟨Z969,Z4301,Z7750,Z969⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5101,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u49 Z2551 49),Z5855,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z383,Z3465,Z6727,Z383⟩,⟨(R u24 Z1139 24),(R (R Z4620 u38 38) u102 102),(R u24 Z1139 24),(R u24 Z1139 24)⟩,⟨Z2104,(R (R Z5384 u38 38) u102 102),Z2104,Z2104⟩,⟨Z2764,Z6027,Z2764,Z2764⟩⟩,⟨⟨Z565,Z3718,Z6979,Z565⟩,⟨Z1341,Z4810,Z1341,Z1341⟩,⟨Z2229,Z5498,Z2229,Z2229⟩,⟨(R u49 Z2932 49),Z6182,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3162 127),Z6424,(R u1 Z37 1)⟩,⟨(R u79 Z755 79),Z4057,Z7277,(R u79 Z755 79)⟩,⟨(R u94 Z1645 94),Z4989,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2470,(R (R Z5799 u38 38) u102 102),Z2470,Z2470⟩⟩,⟨⟨(R u65 Z238 65),(R u127 Z3293 127),Z6600,(R u65 Z238 65)⟩,⟨(R u20 Z986 20),Z4356,Z7793,(R u20 Z986 20)⟩,⟨(R Z1919 u102 102),Z5168,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2598 49),Z5915,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z429,Z3572,Z6760,Z429⟩,⟨(R u24 Z1190 24),Z4696,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2133,Z5402,Z2133,Z2133⟩,⟨(R Z2803 u102 102),Z6068,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u108 Z606 108),Z3762,Z7051,(R u108 Z606 108)⟩,⟨Z1393,Z4857,Z1393,Z1393⟩,⟨(R u108 Z2291 108),(R (R Z5617 u38 38) u102 102),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z2979,Z6212,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3208,Z6464,(R u65 Z70 65)⟩,⟨(R u79 Z788 79),Z4128,Z7341,(R u79 Z788 79)⟩,⟨(R Z1737 u38 38),Z5030,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2515 49),(R (R Z5815 u38 38) u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3325,Z6632,(R Z295 u102 102)⟩,⟨Z1064,Z4496,Z1064,Z1064⟩,⟨Z2024,Z5323,Z2024,Z2024⟩,⟨(R u20 Z2665 20),Z5963,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z474,Z3620,Z6822,Z474⟩,⟨Z1251,Z4746,Z1251,Z1251⟩,⟨(R u108 Z2163 108),Z5440,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z2849 127),Z6106,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z659 79),Z3817,Z7133,(R u79 Z659 79)⟩,⟨Z1427,Z4883,Z1427,Z1427⟩,⟨Z2331,Z5661,Z2331,Z2331⟩,⟨Z3018,Z6244,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 Z3242 63),Z6539,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4256,Z7630,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,(R (R Z5079 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2535 113),Z5834,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3417,Z6692,(R u79 Z335 79)⟩,⟨Z1095,(R (R Z4594 u38 38) u102 102),Z1095,Z1095⟩,⟨(R u100 Z2061 100),Z5356,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u49 Z2717 49),Z6000,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z513 15),Z3670,Z6902,(R u15 Z513 15)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4787,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2180,(R (R Z5474 u38 38) u102 102),Z2180,Z2180⟩,⟨Z2896,Z6144,Z2896,Z2896⟩⟩,⟨⟨Z710,Z3868,Z7178,Z710⟩,⟨(R u94 (R u90 Z1527 90) 94),Z4906,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2361,(R (R Z5721 u38 38) u102 102),Z2361,Z2361⟩,⟨(R u127 Z3063 127),Z6280,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u108 Z3116 108),Z6340,(R u65 Z24 65)⟩,⟨(R u79 Z743 79),Z3988,Z7234,(R u79 Z743 79)⟩,⟨Z1553,Z4954,Z1553,Z1553⟩,⟨Z2401,Z5751,Z2401,Z2401⟩⟩,⟨⟨(R u1 Z207 1),(R u63 Z3265 63),Z6579,(R u1 Z207 1)⟩,⟨(R u20 Z974 20),Z4306,Z7755,(R u20 Z974 20)⟩,⟨Z1871,Z5126,Z1871,Z1871⟩,⟨(R u113 Z2571 113),Z5864,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z397,Z3493,Z6736,Z397⟩,⟨Z1174,Z4634,Z1174,Z1174⟩,⟨Z2109,(R (R Z5388 u38 38) u102 102),Z2109,Z2109⟩,⟨(R Z2776 u38 38),Z6034,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z579,Z3733,Z7018,Z579⟩,⟨Z1369,(R (R Z4829 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5503,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u113 Z2947 113),Z6194,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3166 127),Z6438,(R u1 Z42 1)⟩,⟨(R u15 Z760 15),Z4062,Z7288,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5008,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2478,(R (R Z5803 u38 38) u102 102),Z2478,Z2478⟩⟩,⟨⟨Z261,(R u127 Z3297 127),Z6608,Z261⟩,⟨(R u20 Z990 20),Z4428,Z7814,(R u20 Z990 20)⟩,⟨Z1977,Z5182,Z1977,Z1977⟩,⟨(R u113 Z2621 113),Z5938,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3579,Z6766,(R u65 Z441 65)⟩,⟨(R u24 (R u20 Z1194 20) 24),Z4710,(R u24 (R u20 Z1194 20) 24),(R u24 (R u20 Z1194 20) 24)⟩,⟨Z2141,Z5407,Z2141,Z2141⟩,⟨(R u63 Z2811 63),Z6080,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z612,Z3767,Z7062,Z612⟩,⟨Z1401,(R (R Z4870 u38 38) u102 102),Z1401,Z1401⟩,⟨Z2302,(R (R Z5623 u38 38) u102 102),Z2302,Z2302⟩,⟨(R Z2991 u26 26),Z6222,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u94 Z3218 94),Z6480,(R u1 Z91 1)⟩,⟨(R u79 Z792 79),Z4144,Z7361,(R u79 Z792 79)⟩,⟨Z1782,Z5042,Z1782,Z1782⟩,⟨(R u49 Z2522 49),Z5819,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3357,Z6649,(R Z299 u102 102)⟩,⟨Z1074,(R (R Z4517 u38 38) u102 102),Z1074,Z1074⟩,⟨Z2029,Z5340,Z2029,Z2029⟩,⟨(R u100 Z2681 100),Z5970,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R Z484 u26 26),Z3637,Z6842,(R Z484 u26 26)⟩,⟨(R Z1260 u26 26),Z4750,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2168,Z5450,Z2168,Z2168⟩,⟨Z2859,Z6118,Z2859,Z2859⟩⟩,⟨⟨Z678,Z3830,Z7146,Z678⟩,⟨(R Z1445 u84 84),Z4887,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2343,(R (R Z5674 u38 38) u102 102),Z2343,Z2343⟩,⟨(R u63 Z3025 63),Z6248,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨Z141,(R u127 Z3249 127),Z6548,Z141⟩,⟨Z917,Z4264,Z7650,Z917⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5083,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2539 113),Z5841,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3433,Z6700,(R u79 Z344 79)⟩,⟨Z1109,(R (R Z4602 u38 38) u102 102),Z1109,Z1109⟩,⟨Z2065,Z5362,Z2065,Z2065⟩,⟨(R u113 Z2731 113),Z6007,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3690,Z6914,(R u15 Z525 15)⟩,⟨(R u90 Z1324 90),Z4792,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2189,(R (R Z5479 u38 38) u102 102),Z2189,Z2189⟩,⟨(R Z2907 u88 88),Z6156,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z715,Z3876,Z7186,Z715⟩,⟨(R u94 (R u90 Z1531 90) 94),Z4917,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R Z2370 u38 38),Z5725,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3082,Z6288,Z3082,Z3082⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3096 u44 44),Z6304,(R u1 Z6 1)⟩,⟨(R u15 Z727 15),Z3882,Z7195,(R u15 Z727 15)⟩,⟨(R u94 (R u90 Z1537 90) 94),Z4940,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨Z2381,Z5736,Z2381,Z2381⟩⟩,⟨⟨(R u100 Z174 100),(R u127 Z3254 127),Z6560,(R u100 Z174 100)⟩,⟨Z937,(R (R Z4280 u38 38) u102 102),Z7684,Z937⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5089,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u49 Z2544 49),Z5847,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z360,Z3452,Z6707,Z360⟩,⟨(R u94 Z1120 94),(R (R Z4610 u38 38) u102 102),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2076,Z5368,Z2076,Z2076⟩,⟨(R u113 Z2743 113),Z6018,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z545 79),Z3699,Z6930,(R u79 Z545 79)⟩,⟨(R u90 Z1329 90),Z4798,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R Z2212 u44 44),Z5490,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2912,Z6164,Z2912,Z2912⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3128 63),Z6404,(R u65 Z29 65)⟩,⟨(R u79 Z748 79),(R (R Z4016 u38 38) u102 102),Z7253,(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4960,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5792 u38 38) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u65 Z221 65),(R u63 Z3270 63),Z6590,(R u65 Z221 65)⟩,⟨(R u20 Z979 20),Z4324,Z7765,(R u20 Z979 20)⟩,⟨(R Z1893 u38 38),(R (R Z5159 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2576 113),Z5871,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3525,Z6747,(R Z404 u88 88)⟩,⟨Z1181,Z4658,Z1181,Z1181⟩,⟨Z2119,Z5395,Z2119,Z2119⟩,⟨Z2783,Z6052,Z2783,Z2783⟩⟩,⟨⟨(R Z590 u44 44),Z3745,Z7034,(R Z590 u44 44)⟩,⟨Z1377,Z4846,Z1377,Z1377⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z5589 u38 38) u102 102),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u113 Z2958 113),Z6200,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3188,Z6447,(R u65 Z63 65)⟩,⟨(R u15 Z765 15),(R (R Z4086 u38 38) u102 102),Z7295,(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5022 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u108 Z2497 108),(R (R Z5808 u38 38) u102 102),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨Z275,Z3317,Z6620,Z275⟩,⟨Z1045,Z4456,Z7850,Z1045⟩,⟨Z1989,Z5314,Z1989,Z1989⟩,⟨(R u113 Z2633 113),Z5954,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3596,Z6777,(R u65 Z452 65)⟩,⟨(R u24 (R u20 Z1199 20) 24),Z4735,(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨Z2146,Z5415,Z2146,Z2146⟩,⟨(R u63 Z2826 63),Z6095,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z634 15),Z3791,Z7108,(R u15 Z634 15)⟩,⟨(R u20 Z1412 20),(R (R Z4875 u38 38) u102 102),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2318,Z5643,Z2318,Z2318⟩,⟨(R u90 Z3004 90),Z6228,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3224,Z6487,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4168,Z7430,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1788 u36 36),Z5051,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2528 113),Z5824,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3375,Z6664,(R u15 Z315 15)⟩,⟨(R u24 Z1080 24),Z4542,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2050,Z5346,Z2050,Z2050⟩,⟨(R Z2695 u84 84),Z5991,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u90 Z497 90),Z3645,Z6866,(R u90 Z497 90)⟩,⟨Z1277,Z4761,Z1277,Z1277⟩,⟨(R u108 Z2173 108),Z5458,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2873,Z6124,Z2873,Z2873⟩⟩,⟨⟨Z693,Z3858,Z7162,Z693⟩,⟨(R Z1468 u30 30),Z4894,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2349,Z5697,Z2349,Z2349⟩,⟨(R u127 Z3049 127),Z6262,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3106,Z6316,(R u1 Z12 1)⟩,⟨(R u15 Z734 15),Z3894,Z7201,(R u15 Z734 15)⟩,⟨(R u94 Z1541 94),Z4945,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2393,Z5740,Z2393,Z2393⟩⟩,⟨⟨(R u100 Z185 100),(R u127 Z3258 127),Z6566,(R u100 Z185 100)⟩,⟨(R Z965 u84 84),Z4288,Z7740,(R Z965 u84 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5096,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u49 Z2548 49),Z5851,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z371,Z3460,Z6712,Z371⟩,⟨Z1129,(R (R Z4615 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2095,Z5372,Z2095,Z2095⟩,⟨Z2753,Z6023,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z556 79),Z3708,Z6945,(R u79 Z556 79)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z4806,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u108 Z2219 108),Z5494,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u49 Z2926 49),Z6172,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3152 127),Z6416,(R u65 Z34 65)⟩,⟨(R u79 Z752 79),Z4038,Z7274,(R u79 Z752 79)⟩,⟨Z1606,Z4965,Z1606,Z1606⟩,⟨Z2454,(R (R Z5796 u38 38) u102 102),Z2454,Z2454⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z3274 63),Z6595,(R u65 Z232 65)⟩,⟨(R u24 (R u20 Z983 20) 24),Z4352,Z7781,(R u24 (R u20 Z983 20) 24)⟩,⟨Z1911,(R (R Z5163 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u49 Z2595 49),Z5887,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3559,Z6752,(R u1 Z415 1)⟩,⟨(R u24 (R u20 Z1187 20) 24),Z4680,(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨Z2128,Z5399,Z2128,Z2128⟩,⟨(R Z2800 u102 102),Z6063,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z602,Z3759,Z7046,Z602⟩,⟨Z1389,Z4853,Z1389,Z1389⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5604,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z2968,Z6208,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3200 u30 30),Z6456,(R u65 Z67 65)⟩,⟨(R u79 Z785 79),Z4106,Z7333,(R u79 Z785 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5026 u38 38) u102 102),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2510 49),(R (R Z5812 u38 38) u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z287,Z3321,Z6627,Z287⟩,⟨Z1052,(R (R Z4478 u38 38) u102 102),Z1052,Z1052⟩,⟨Z2016,Z5320,Z2016,Z2016⟩,⟨Z2647,Z5959,Z2647,Z2647⟩⟩,⟨⟨Z463,Z3616,Z6791,Z463⟩,⟨Z1235,(R (R Z4742 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2156,(R (R Z5434 u38 38) u102 102),Z2156,Z2156⟩,⟨(R u127 Z2841 127),Z6102,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z648 79),Z3811,Z7116,(R u79 Z648 79)⟩,⟨(R u90 Z1423 90),Z4879,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2328,Z5656,Z2328,Z2328⟩,⟨(R u90 Z3010 90),Z6234,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 Z3238 63),Z6535,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4184,Z7486,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1798 100),Z5075,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2532 113),Z5829,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3405,Z6671,(R u79 Z328 79)⟩,⟨(R u24 Z1088 24),(R (R Z4590 u38 38) u102 102),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2054 u38 38),Z5351,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2707 49),Z5996,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u90 Z504 90),Z3661,Z6880,(R u90 Z504 90)⟩,⟨(R u90 Z1317 90),Z4767,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2177 108),Z5462,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2880,Z6136,Z2880,Z2880⟩⟩,⟨⟨(R Z697 u30 30),Z3863,Z7171,(R Z697 u30 30)⟩,⟨(R u94 Z1481 94),Z4901,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2355,(R (R Z5718 u38 38) u102 102),Z2355,Z2355⟩,⟨(R u127 Z3057 127),Z6270,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u108 Z3113 108),Z6336,(R u65 Z21 65)⟩,⟨(R u15 Z739 15),Z3959,Z7229,(R u15 Z739 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z4950,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R Z2398 u102 102),Z5748,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R u1 Z200 1),(R u127 Z3262 127),Z6572,(R u1 Z200 1)⟩,⟨(R u24 (R u20 Z971 20) 24),Z4302,Z7751,(R u24 (R u20 Z971 20) 24)⟩,⟨(R u100 Z1863 100),(R (R Z5118 u38 38) u102 102),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2568 113),Z5856,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z390,Z3467,Z6729,Z390⟩,⟨Z1155,Z4621,Z1155,Z1155⟩,⟨Z2105,(R (R Z5385 u38 38) u102 102),Z2105,Z2105⟩,⟨Z2768,Z6028,Z2768,Z2768⟩⟩,⟨⟨Z567,Z3719,Z6980,Z567⟩,⟨Z1343,Z4811,Z1343,Z1343⟩,⟨Z2241,Z5499,Z2241,Z2241⟩,⟨(R u113 Z2940 113),Z6184,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3163 127),Z6426,(R u1 Z39 1)⟩,⟨(R u79 Z757 79),Z4058,Z7279,(R u79 Z757 79)⟩,⟨(R Z1657 u88 88),Z4991,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2475 u44 44),(R (R Z5800 u38 38) u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨(R u65 Z239 65),(R u127 Z3294 127),Z6602,(R u65 Z239 65)⟩,⟨(R u24 (R u20 Z987 20) 24),Z4360,Z7802,(R u24 (R u20 Z987 20) 24)⟩,⟨(R Z1920 u102 102),Z5173,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2606 49),Z5922,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3574,Z6761,(R u65 Z434 65)⟩,⟨(R u24 Z1191 24),Z4700,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2134,Z5404,Z2134,Z2134⟩,⟨(R Z2804 u102 102),Z6071,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u108 Z607 108),Z3763,Z7052,(R u108 Z607 108)⟩,⟨Z1394,Z4858,Z1394,Z1394⟩,⟨Z2295,(R (R Z5619 u38 38) u102 102),Z2295,Z2295⟩,⟨Z2986,Z6218,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3211,Z6467,(R u65 Z71 65)⟩,⟨(R u79 Z789 79),Z4130,Z7342,(R u79 Z789 79)⟩,⟨(R u100 Z1753 100),Z5032,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2517 49),(R (R Z5816 u38 38) u102 102),(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3327,Z6638,(R Z296 u102 102)⟩,⟨Z1070,Z4498,Z1070,Z1070⟩,⟨Z2025,Z5324,Z2025,Z2025⟩,⟨(R Z2668 u36 36),Z5964,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z481,Z3632,Z6826,Z481⟩,⟨Z1254,Z4747,Z1254,Z1254⟩,⟨(R u108 Z2164 108),Z5442,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z2850 127),Z6107,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z660 79),Z3823,Z7134,(R u79 Z660 79)⟩,⟨(R u90 Z1432 90),Z4884,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2338,Z5662,Z2338,Z2338⟩,⟨(R u63 Z3019 63),Z6245,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u63 Z3244 63),Z6540,(R u65 Z129 65)⟩,⟨(R Z889 u26 26),Z4261,Z7646,(R Z889 u26 26)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5080,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2536 113),Z5835,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3418,Z6695,(R u79 Z340 79)⟩,⟨(R Z1101 u30 30),(R (R Z4596 u38 38) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u100 Z2062 100),Z5359,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u49 Z2718 49),Z6002,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u15 Z517 15),Z3680,Z6905,(R u15 Z517 15)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4788,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2181,(R (R Z5475 u38 38) u102 102),Z2181,Z2181⟩,⟨Z2897,Z6147,Z2897,Z2897⟩⟩,⟨⟨(R u94 Z711 94),Z3873,Z7181,(R u94 Z711 94)⟩,⟨(R u94 Z1528 94),Z4910,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2364,(R (R Z5722 u38 38) u102 102),Z2364,Z2364⟩,⟨Z3068,Z6282,Z3068,Z3068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u108 Z3117 108),Z6344,(R u65 Z25 65)⟩,⟨(R u79 Z744 79),Z3992,Z7235,(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4955,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5752,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u1 Z211 1),(R u63 Z3266 63),Z6580,(R u1 Z211 1)⟩,⟨(R u24 (R u20 Z975 20) 24),Z4308,Z7756,(R u24 (R u20 Z975 20) 24)⟩,⟨Z1885,(R (R Z5139 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u113 Z2572 113),Z5865,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3495,Z6738,(R Z400 u88 88)⟩,⟨(R Z1176 u88 88),Z4636,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2110,(R (R Z5389 u38 38) u102 102),Z2110,Z2110⟩,⟨(R Z2777 u38 38),Z6035,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z586,Z3735,Z7020,Z586⟩,⟨Z1370,Z4835,Z1370,Z1370⟩,⟨(R u108 Z2274 108),Z5504,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u113 Z2952 113),Z6195,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3175,Z6440,(R u1 Z43 1)⟩,⟨(R u15 Z761 15),Z4064,Z7289,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5009,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2479 u44 44),(R (R Z5804 u38 38) u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨Z268,(R u127 Z3298 127),Z6615,Z268⟩,⟨Z1023,(R (R Z4434 u38 38) u102 102),Z7822,Z1023⟩,⟨Z1978,Z5187,Z1978,Z1978⟩,⟨(R u113 Z2622 113),Z5939,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3589,Z6767,(R u65 Z446 65)⟩,⟨(R u24 (R u20 Z1195 20) 24),Z4712,(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,⟨Z2142,Z5410,Z2142,Z2142⟩,⟨(R u63 Z2814 63),Z6087,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z618,Z3769,Z7065,Z618⟩,⟨(R u20 Z1402 20),(R (R Z4871 u38 38) u102 102),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2303,Z5625,Z2303,Z2303⟩,⟨Z2992,Z6223,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3220,Z6481,(R u1 Z92 1)⟩,⟨(R u79 Z793 79),(R (R Z4154 u38 38) u102 102),Z7380,(R u79 Z793 79)⟩,⟨Z1783,Z5043,Z1783,Z1783⟩,⟨(R u49 Z2524 49),Z5820,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z300,Z3359,Z6652,Z300⟩,⟨Z1075,(R (R Z4518 u38 38) u102 102),Z1075,Z1075⟩,⟨Z2030,Z5341,Z2030,Z2030⟩,⟨Z2684,Z5978,Z2684,Z2684⟩⟩,⟨⟨(R Z485 u26 26),Z3639,Z6844,(R Z485 u26 26)⟩,⟨(R u90 Z1262 90),Z4752,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2169,Z5451,Z2169,Z2169⟩,⟨Z2860,Z6119,Z2860,Z2860⟩⟩,⟨⟨Z684,Z3842,Z7152,Z684⟩,⟨Z1447,Z4888,Z1447,Z1447⟩,⟨Z2344,(R (R Z5676 u38 38) u102 102),Z2344,Z2344⟩,⟨(R u63 Z3035 63),Z6254,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),(R u127 Z3250 127),Z6555,(R u20 Z147 20)⟩,⟨(R u20 Z922 20),Z4268,Z7651,(R u20 Z922 20)⟩,⟨(R u100 Z1851 100),Z5084,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2540 113),Z5842,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3434,Z6702,(R u79 Z346 79)⟩,⟨(R u94 Z1110 94),(R (R Z4604 u38 38) u102 102),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2066,(R (R Z5364 u38 38) u102 102),Z2066,Z2066⟩,⟨(R u113 Z2732 113),Z6008,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3691,Z6915,(R u15 Z531 15)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z4793,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2203,(R (R Z5480 u38 38) u102 102),Z2203,Z2203⟩,⟨(R Z2908 u88 88),Z6159,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u94 Z716 94),Z3878,Z7187,(R u94 Z716 94)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z4918,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨Z2375,Z5728,Z2375,Z2375⟩,⟨Z3086,Z6290,Z3086,Z3086⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36658 ok36658)
