import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s27978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885426211) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 864793387331960872) (lf 1400875) (lf 1400875)) (node (lf 67626072694859) (lf 1004413778718703654) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056879) (lf 115454224334896) (lf 1056879) (lf 1056879))) (node (node (lf 7453250302387237781643) (lf 1134986279256391696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33539064487979) (lf 7896071254737473241142) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564843680) (lf 945864779774967878) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3440913) (lf 945866977925742652) (lf 3440913) (lf 3440913))) (node (node (lf 10182981044251920580612) (lf 9150368770466037219352) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15638077637) (lf 131955220676686) (lf 15638077637) (lf 15638077637)) (node (lf 1941613) (lf 76969840869388) (lf 1941613) (lf 1941613)) (lf 3260747)) (node (node (lf 1319067) (lf 7822203199355556839452) (lf 1319067) (lf 1319067)) (node (lf 50033618231379) (lf 1004411577682149384) (lf 50033618231379) (lf 50033618231379)) (node (lf 2072819) (lf 91263223595046) (lf 2072819) (lf 2072819)) (lf 3473791))) (node (node (node (lf 872488965) (lf 963883583041880142) (lf 872488965) (lf 872488965)) (node (lf 1941645) (lf 15033172008) (lf 1941645) (lf 1941645)) (node (lf 1810525) (lf 12818284592) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 990906273405468720) (lf 2023663) (lf 2023663))) (node (node (lf 5301739535) (lf 8855301925681393827856) (lf 5301739535) (lf 5301739535)) (node (lf 1564855) (lf 7600923351756606799930) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1004418179583852624) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 8560280156475442823248) (lf 3490079) (lf 3490079))) (node (node (lf 14429905047) (lf 7896071238244798824472) (lf 14429905047) (lf 14429905047)) (node (lf 12175328519691862294538) (lf 138553095848026) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449960527) (lf 8560172032700990390284) (lf 7449960527) (lf 7449960527)) (lf 3342681)) (node (node (lf 2214830105) (lf 8043645193033766928412) (lf 2214830105) (lf 2214830105)) (node (lf 133605361344659) (lf 882782499154460684) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130743) (lf 1044926379994873894) (lf 16712130743) (lf 16712130743)) (lf 13087473688))) (node (node (node (lf 11208351879) (lf 1135030264486920288) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622097) (lf 1117015860944044072) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510733455517) (lf 107764957872184) (lf 121510733455517) (lf 121510733455517)) (node (lf 8657969217) (lf 990906273405468722) (lf 8657969217) (lf 8657969217))) (node (node (lf 44531361882121) (lf 9150548910053085855760) (lf 44531361882121) (lf 44531361882121)) (node (lf 1614019) (lf 9298167921729048674362) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 8117197971152999383048) (lf 1908841) (lf 1908841)) (lf 3211569)) (node (node (lf 6107389979) (lf 9150512885654113337368) (lf 6107389979) (lf 6107389979)) (node (lf 100949364644900102929432590) (lf 8043744303011894837332) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695729) (lf 115454224236564) (lf 62129722695729) (lf 62129722695729)) (lf 3309923)) (node (node (lf 15100813465) (lf 8043735265026314502172) (lf 15100813465) (lf 15100813465)) (node (lf 121510330785989) (lf 12818251796) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615723) (lf 882798990016839722) (lf 8389615723) (lf 8389615723)) (lf 963877533110681628))) (node (node (node (lf 10268778631) (lf 85771570872336) (lf 10268778631) (lf 10268778631)) (node (lf 135801968320663) (lf 116559910174766) (lf 135801968320663) (lf 135801968320663)) (node (lf 778319) (lf 122608834625596) (lf 778319) (lf 778319)) (node (lf 3227907) (lf 1062957271447273528) (lf 3227907) (lf 3227907))) (node (node (lf 936828446616682632) (lf 837753097467265048) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12027736546106338197510) (lf 9150539929242110165056) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449976939) (lf 1044909887320424456) (lf 7449976939) (lf 7449976939)) (lf 3522881)) (node (node (lf 85837127663781805736280084) (lf 9298239960631389061144) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 62128917192783) (lf 9150666047623862812768) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587536) (lf 115454224334868) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3506545)) (node (node (lf 126456052375686) (lf 11677319208) (lf 126456052375686) (lf 126456052375686)) (node (lf 6510272597) (lf 122610311200788) (lf 6510272597) (lf 6510272597)) (node (lf 2072701) (lf 120952453480496) (lf 2072701) (lf 2072701)) (lf 1116999921649516590)))) (node (node (node (node (lf 90119) (lf 1080969471201902627) (lf 90119) (lf 90119)) (node (lf 10994736881380117200906) (lf 1135009369000722472) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 104576584825608357357895706) (lf 1062972118746890278) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 936856480001851440) (lf 974959) (lf 974959))) (node (node (lf 9887580933094851559428) (lf 7895990169053459496976) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 137451705688218) (lf 9298023804341949300790) (lf 137451705688218) (lf 137451705688218)) (node (lf 876647) (lf 1044957722384859206) (lf 876647) (lf 876647)) (node (lf 3178773) (lf 1044956066809086012) (lf 3178773) (lf 3178773))) (node (node (lf 3691192343) (lf 7896026202248525037592) (lf 3691192343) (lf 3691192343)) (node (lf 127557309087940) (lf 119860995244116) (lf 127557309087940) (lf 127557309087940)) (node (lf 1639371844329750628) (lf 1044912086343630860) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3408207)) (node (node (lf 1826977) (lf 7822239228152575868956) (lf 1826977) (lf 1826977)) (node (lf 102157552558725185994768402) (lf 945830694914506760) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2040021) (lf 936839987327270950) (lf 2040021) (lf 2040021)) (lf 13087408144))) (node (node (node (lf 4630618117) (lf 1135020368882270286) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169894) (lf 1008919572671741992) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 68725718605909) (lf 122609103093808) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958079) (lf 1044950569250865200) (lf 1958079) (lf 1958079))) (node (node (lf 9731956875) (lf 116557896908816) (lf 9731956875) (lf 9731956875)) (node (lf 96718788228421268288241712) (lf 8855301948771138011194) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047274535) (lf 1062963868517261392) (lf 7047274535) (lf 7047274535)) (lf 3227943)) (node (node (lf 3825410069) (lf 9298023787849274884120) (lf 3825410069) (lf 3825410069)) (node (lf 129206509461643) (lf 136355548954736) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194319) (lf 91262686642196) (lf 16175194319) (lf 16175194319)) (lf 3490139)) (node (node (lf 2214797329) (lf 9298023790048298139676) (lf 2214797329) (lf 2214797329)) (node (lf 8929206032956583854226) (lf 1004418175020449804) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781943) (lf 8560172046994641551398) (lf 16577781943) (lf 16577781943)) (lf 963877532842246168))) (node (node (node (lf 13356032135) (lf 5756068777307456864272) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446953) (lf 1135043453861691432) (lf 62126769446953) (lf 62126769446953)) (node (lf 139103322218653) (lf 108858027065400) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050849) (lf 1062977062656868402) (lf 17249050849) (lf 17249050849))) (node (node (lf 82209907356971112272592904) (lf 702645107438092312) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1613893) (lf 116561118134336) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 747672308155727880) (lf 66527500738601) (lf 66527500738601)) (lf 3326259)) (node (node (lf 14698127515) (lf 8855392002071987912728) (lf 14698127515) (lf 14698127515)) (node (lf 114912858300559) (lf 8265123246295321624660) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991999184944) (lf 127550328553492) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3228009)) (node (node (lf 319523) (lf 9298113862040845713436) (lf 319523) (lf 319523)) (node (lf 120960574963908) (lf 107764957872148) (lf 120960574963908) (lf 120960574963908)) (node (lf 8255266907) (lf 882798990016872490) (lf 8255266907) (lf 8255266907)) (lf 1135014318951071772))) (node (node (node (lf 2885787659) (lf 9297861653864642740240) (lf 2885787659) (lf 2885787659)) (node (lf 1107989974220062870) (lf 136351119769646) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827023) (lf 1004411581708681284) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 990906273405468728) (lf 3326211) (lf 3326211))) (node (node (lf 1204243) (lf 954846689523728408) (lf 1204243) (lf 1204243)) (node (lf 13893165191) (lf 9150548936441364922432) (lf 13893165191) (lf 13893165191)) (node (lf 8255266891) (lf 8117504215927661133832) (lf 8255266891) (lf 8255266891)) (lf 3227973)) (node (node (lf 87971467575436) (lf 837755296490520604) (lf 87971467575436) (lf 87971467575436)) (node (lf 1513271052884099088) (lf 122606687084582) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1990771) (lf 936856480001851412) (lf 1990771) (lf 1990771)) (lf 3449251)) (node (node (lf 57727649128487) (lf 981880382318559272) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510272537) (lf 129757338238996) (lf 6510272537) (lf 6510272537)) (node (lf 14020102025499227553852) (lf 107756703383600) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 1008913531129298998)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14228676692) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 963875879145439272) (lf 12550758539) (lf 12550758539)) (node (lf 121510733373595) (lf 105014769451050) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 1062957271447273520) (lf 2105595) (lf 2105595))) (node (node (lf 1206980094371930116) (lf 100065222246416) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 68723570860061) (lf 136351656640566) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 1004417079669555274) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 8707800059272789360708) (lf 3375389) (lf 3375389))) (node (node (lf 10268893331) (lf 7084387477402337886232) (lf 10268893331) (lf 10268893331)) (node (lf 127557309087880) (lf 138552693194836) (lf 127557309087880) (lf 127557309087880)) (node (lf 16175177963) (lf 990868890009927692) (lf 16175177963) (lf 16175177963)) (lf 3293521)) (node (node (lf 1826971) (lf 7822257242551085383708) (lf 1826971) (lf 1826971)) (node (lf 120410953392339) (lf 1044909887320743944) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147507) (lf 1044926379994791974) (lf 8121147507) (lf 8121147507)) (lf 1116999919636250640))) (node (node (node (lf 4764803079) (lf 1117009268907638868) (lf 4764803079) (lf 4764803079)) (node (lf 855780147877691534) (lf 1008922871206674472) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332555767837) (lf 122610311200816) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067577) (lf 4026990642) (lf 8658067577) (lf 8658067577))) (node (node (lf 11745222795) (lf 136349106503696) (lf 11745222795) (lf 11745222795)) (node (lf 12953567392) (lf 117660227125306) (lf 12953567392) (lf 12953567392)) (node (lf 15638257863) (lf 1062964968028889170) (lf 15638257863) (lf 15638257863)) (lf 3162411)) (node (node (lf 87971199107208) (lf 119856968712216) (lf 87971199107208) (lf 87971199107208)) (node (lf 1053955576127045770) (lf 8265096221399022469198) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 1062940778772611092) (lf 16040911055) (lf 16040911055)) (lf 3408225)) (node (node (lf 6509830161) (lf 119857237147676) (lf 6509830161) (lf 6509830161)) (node (lf 5704933445) (lf 105014500835348) (lf 5704933445) (lf 5704933445)) (node (lf 8658034793) (lf 8707800042780114944038) (lf 8658034793) (lf 8658034793)) (lf 1135014318682636312))) (node (node (node (lf 13745036271621) (lf 83572547584016) (lf 13745036271621) (lf 13745036271621)) (node (lf 11216124826914795094032) (lf 8855274920576303972398) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9298167940976811344028) (lf 115455096930360) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249018049) (lf 115454224334904) (lf 17249018049) (lf 17249018049))) (node (node (lf 82209907429036952849055752) (lf 7822122132363240767512) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11953940565910645915652) (lf 131954281152576) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196222757368004648) (lf 74770817613832) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506491)) (node (node (lf 14698111115) (lf 8855401009271242670104) (lf 14698111115) (lf 14698111115)) (node (lf 131405532717199) (lf 9150666041026793046100) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107217) (lf 115454224302100) (lf 132507192107217) (lf 132507192107217)) (lf 3244397)) (node (node (lf 30239724216359) (lf 8265123215508996046876) (lf 30239724216359) (lf 30239724216359)) (node (lf 5839151127) (lf 122608834625556) (lf 5839151127) (lf 5839151127)) (node (lf 16980599003) (lf 8560172049193664806954) (lf 16980599003) (lf 16980599003)) (lf 1597480))) (node (node (node (lf 10403029131) (lf 9664004112) (lf 10403029131) (lf 10403029131)) (node (lf 31339772715033) (lf 8855401021365870575662) (lf 31339772715033) (lf 31339772715033)) (node (lf 106390194929471084095471648) (lf 1004418178778546244) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293449) (lf 1062977062656868408) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 1080947480969150488) (lf 14161207443) (lf 14161207443)) (node (lf 127008023109831) (lf 9298167925027583557696) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 936825693675880460) (lf 15906726091) (lf 15906726091)) (lf 3162439)) (node (node (lf 120956816408716) (lf 963856087935942684) (lf 120956816408716) (lf 120956816408716)) (node (lf 14027448465) (lf 122604673466376) (lf 14027448465) (lf 14027448465)) (node (lf 2056435) (lf 1044949469739221012) (lf 2056435) (lf 2056435)) (lf 3375485)) (node (node (lf 31339370061833) (lf 1135002771930857512) (lf 31339370061833) (lf 31339370061833)) (node (lf 8120868889) (lf 122606686961702) (lf 8120868889) (lf 8120868889)) (node (lf 16980599005) (lf 115454224302128) (lf 16980599005) (lf 16980599005)) (lf 13087752250)))) (node (node (node (node (lf 1204363) (lf 16107724912) (lf 1204363) (lf 1204363)) (node (lf 1053944579064422538) (lf 1135012667535654952) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8191345281055680184474) (lf 945849386612178986) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 936859778536783920) (lf 2105535) (lf 2105535))) (node (node (lf 85771571798154) (lf 105562780467216) (lf 85771571798154) (lf 85771571798154)) (node (lf 516151) (lf 9150593966940080570422) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 1004423676739420234) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 8117504252211544850506) (lf 3359007) (lf 3359007))) (node (node (lf 12282159251) (lf 9150422813661565763608) (lf 12282159251) (lf 12282159251)) (node (lf 50033081278475) (lf 136353804124246) (lf 50033081278475) (lf 50033081278475)) (node (lf 1957999) (lf 945832893065166860) (lf 1957999) (lf 1957999)) (lf 3342675)) (node (node (lf 1564815) (lf 105563585773596) (lf 1564815) (lf 1564815)) (node (lf 120410819158163) (lf 860278797688422412) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986667575) (lf 936839987327336486) (lf 7986667575) (lf 7986667575)) (lf 878304192119652376))) (node (node (node (lf 9597689991) (lf 1117010368419266646) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 1008923970718318632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12839492372788973043740) (lf 122608834625586) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658034801) (lf 107756703416370) (lf 8658034801) (lf 8658034801))) (node (node (lf 13892968591) (lf 8265096187314162008080) (lf 13892968591) (lf 13892968591)) (node (lf 565315) (lf 138550948364346) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 630578715964833800) (lf 16577781959) (lf 16577781959)) (lf 3359023)) (node (node (lf 10738671752) (lf 138548666662936) (lf 10738671752) (lf 10738671752)) (node (lf 44535523139655) (lf 9298122896727891165262) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 3758489620) (lf 1974385) (lf 1974385)) (lf 3539297)) (node (node (lf 12953329821) (lf 138548935098396) (lf 12953329821) (lf 12953329821)) (node (lf 6241820741) (lf 6375735316) (lf 6241820741) (lf 6241820741)) (node (lf 17249018089) (lf 936842186350526506) (lf 17249018089) (lf 17249018089)) (lf 10469531676))) (node (node (node (lf 9740061023700435124228) (lf 9150269686876188377104) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1499191) (lf 7896071250339426730030) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 127558314950712) (lf 1826911) (lf 1826911)) (node (lf 9482761497348356702400) (lf 936856480001851448) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 114908697043081) (lf 9150287705672744402968) (lf 114908697043081) (lf 114908697043081)) (node (lf 56630687948871) (lf 9298086860234290741312) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016103) (lf 1062924286098276360) (lf 16712016103) (lf 16712016103)) (lf 3408193)) (node (node (lf 33537050976269) (lf 8855446045267516456984) (lf 33537050976269) (lf 33537050976269)) (node (lf 8781650092566125297806) (lf 9150666042126304673878) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419347153) (lf 107756703416340) (lf 141303419347153) (lf 141303419347153)) (lf 3375473)) (node (node (lf 127005875364007) (lf 9298275991627431346204) (lf 127005875364007) (lf 127005875364007)) (node (lf 999917328870719638) (lf 122609505796116) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250203) (lf 8707908131370195288106) (lf 16846250203) (lf 16846250203)) (lf 123158389325864))) (node (node (node (lf 13624270987) (lf 981863889644093456) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023593) (lf 102266795671606) (lf 66524816023593) (lf 66524816023593)) (node (lf 1153045214564942032) (lf 1044957722250641476) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260685) (lf 990899676335603772) (lf 3260685) (lf 3260685))) (node (node (lf 46731190542357) (lf 95667712540696) (lf 46731190542357) (lf 46731190542357)) (node (lf 13356277897) (lf 116562057658446) (lf 13356277897) (lf 13356277897)) (node (lf 16846250187) (lf 747674507715854348) (lf 16846250187) (lf 16846250187)) (lf 3342663)) (node (node (lf 221199) (lf 1134992876326158364) (lf 221199) (lf 221199)) (node (lf 15101206673) (lf 105012487716872) (lf 15101206673) (lf 15101206673)) (node (lf 16980582643) (lf 1062977062656868372) (lf 16980582643) (lf 16980582643)) (lf 3539325)) (node (node (lf 10920724719606218145800) (lf 954863182198259752) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1549304248285167640) (lf 122606687027238) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 141304224653533) (lf 107756703416368) (lf 141304224653533) (lf 141304224653533)) (lf 981891933633462330))))) (node (node (node (node (node (lf 90117) (lf 12885450816) (lf 90117) (lf 90117)) (node (lf 32438747488267) (lf 12482723880) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033349713947) (lf 1004417077253636134) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056863) (lf 120952453562416) (lf 1056863) (lf 1056863))) (node (node (lf 1155085) (lf 7084333429808762830864) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550600218) (lf 8265006136212335362102) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 1004418178912763974) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 990906273405468732) (lf 3457297) (lf 3457297))) (node (node (lf 10182981046450943836164) (lf 7084369463003828371480) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 14027366537) (lf 136353267253326) (lf 14027366537) (lf 14027366537)) (node (lf 68727060930667) (lf 936825693676109836) (lf 68727060930667) (lf 68727060930667)) (lf 3293515)) (node (node (lf 1319063) (lf 9297942725255005323292) (lf 1319063) (lf 1319063)) (node (lf 63228026216531) (lf 909801897895477256) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990869) (lf 91263492030502) (lf 1990869) (lf 1990869)) (lf 3506559))) (node (node (node (lf 1409359877) (lf 1008919579315667022) (lf 1409359877) (lf 1409359877)) (node (lf 15839084684) (lf 16107044904) (lf 15839084684) (lf 15839084684)) (node (lf 53332555817045) (lf 107764957872176) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023647) (lf 1044949469739221040) (lf 2023647) (lf 2023647))) (node (node (lf 5301723147) (lf 9150449830861283524624) (lf 5301723147) (lf 5301723147)) (node (lf 1564847) (lf 7822284280641524072506) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 990906273606893648) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 8707908158857985982556) (lf 3522847) (lf 3522847))) (node (node (lf 1253401) (lf 8265006119719660945432) (lf 1253401) (lf 1253401)) (node (lf 99740291233317385788735498) (lf 131956428636256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 8117504218126684389388) (lf 7449731119) (lf 7449731119)) (lf 3359067)) (node (node (lf 2214830097) (lf 8265006121918684200988) (lf 2214830097) (lf 2214830097)) (node (lf 8929206034056162730178) (lf 891789698409218060) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880279) (lf 7453367402570055188518) (lf 16577880279) (lf 16577880279)) (lf 927848735823216664))) (node (node (node (lf 13355835527) (lf 1117024662070427760) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446959) (lf 1135030259721961512) (lf 62126769446959) (lf 62126769446959)) (node (lf 139103053766813) (lf 107758515421240) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657838145) (lf 1044949469739221042) (lf 8657838145) (lf 8657838145))) (node (node (lf 44533509398541) (lf 8855446040869469945872) (lf 44533509398541) (lf 44533509398541)) (node (lf 1630403) (lf 9298239979323086733370) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 74770012078088) (lf 66528037642343) (lf 66528037642343)) (lf 3326257)) (node (node (lf 10537361555) (lf 7896161310237346398232) (lf 10537361555) (lf 10537361555)) (node (lf 100949364644899552838074382) (lf 8265105231896812109908) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722499121) (lf 120952453464084) (lf 62129722499121) (lf 62129722499121)) (lf 3342691)) (node (node (lf 12953329809) (lf 8265096193911231774748) (lf 12953329809) (lf 12953329809)) (node (lf 14832804051) (lf 6375800852) (lf 14832804051) (lf 14832804051)) (node (lf 8389615707) (lf 936842186350592042) (lf 8389615707) (lf 8389615707)) (lf 1008913529384468508))) (node (node (node (lf 10268844169) (lf 7822122127965194256400) (lf 10268844169) (lf 10268844169)) (node (lf 104465886920854) (lf 117659421818926) (lf 104465886920854) (lf 104465886920854)) (node (lf 1843423) (lf 122610311200828) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 936859778536783928) (lf 3285391) (lf 3285391))) (node (node (lf 936836693155233932) (lf 864774695634141208) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12027736550504384708614) (lf 9298113881832055013440) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255283307) (lf 1062924286098341896) (lf 8255283307) (lf 8255283307)) (lf 3547567)) (node (node (lf 85837127663781805736280076) (lf 9298275989428408090648) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 53331750412305) (lf 9298240000213807661152) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153054011731837136) (lf 120952453562388) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3539313)) (node (node (lf 1035927981531652230) (lf 927837185984806952) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8120885333) (lf 127550328922132) (lf 8120885333) (lf 8120885333)) (node (lf 68727732019293) (lf 127550328553520) (lf 68727732019293) (lf 68727732019293)) (lf 13087719478)))) (node (node (node (node (lf 155655) (lf 1080969471201927232) (lf 155655) (lf 155655)) (node (lf 12550791339) (lf 12885426216) (lf 12550791339) (lf 12550791339)) (node (lf 121510733439179) (lf 105014769352746) (lf 121510733439179) (lf 121510733439179)) (node (lf 974943) (lf 945863679390810160) (lf 974943) (lf 974943))) (node (node (lf 1206973497100812292) (lf 8264925050528321617936) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1126004372998013082) (lf 116560447045686) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942183) (lf 1062958370959122502) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 1062977062656868412) (lf 3277077) (lf 3277077))) (node (node (lf 5838675991) (lf 8264961083723387158552) (lf 5838675991) (lf 5838675991)) (node (lf 114362498449544) (lf 123159530176596) (lf 114362498449544) (lf 114362498449544)) (node (lf 1639378441600868458) (lf 76969840934924) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3457359)) (node (node (lf 1269911) (lf 8855256896282189807644) (lf 1269911) (lf 1269911)) (node (lf 102158438002440724053245970) (lf 1004418174752014344) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2072789) (lf 945847186716229670) (lf 2072789) (lf 2072789)) (lf 954870333050617872))) (node (node (node (lf 4630683653) (lf 963886881576763476) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 1080977167783411752) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133398294557) (lf 114362027737136) (lf 51133398294557) (lf 51133398294557)) (node (lf 1827007) (lf 1044956066809086000) (lf 1827007) (lf 1827007))) (node (node (lf 9731956871) (lf 117657408552976) (lf 9731956871) (lf 9731956871)) (node (lf 96718788228421268288241696) (lf 9150449853951027707962) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 1004423677276291154) (lf 6912794663) (lf 6912794663)) (lf 3375401)) (node (node (lf 3825410057) (lf 113259898847256) (lf 3825410057) (lf 3825410057)) (node (lf 129207314768011) (lf 138554572243056) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194287) (lf 91263223513108) (lf 16175194287) (lf 16175194287)) (lf 3277149)) (node (node (lf 4362346521) (lf 113260167282716) (lf 4362346521) (lf 4362346521)) (node (lf 8929206034056095482002) (lf 1004423672578670604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 8707745999584586399782) (lf 16577650871) (lf 16577650871)) (lf 1008913529116033048))) (node (node (node (lf 7305658333200028598407) (lf 684626310882066448) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695639569) (lf 8264961095818015064110) (lf 62125695639569) (lf 62125695639569)) (node (lf 139103053717661) (lf 122608834625592) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050817) (lf 107756703416376) (lf 17249050817) (lf 17249050817))) (node (node (lf 82209907429028706310520840) (lf 6862891440528599253016) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1459221260487139394) (lf 117660629778496) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 66528037642281) (lf 747672308692598792) (lf 66528037642281) (lf 66528037642281)) (lf 3359031)) (node (node (lf 12550627475) (lf 9150539907251877609496) (lf 12550627475) (lf 12550627475)) (node (lf 131405666967751) (lf 8855446078252865290324) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991998988336) (lf 4026990612) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3309929)) (node (node (lf 352291) (lf 8043744272225569259548) (lf 352291) (lf 352291)) (node (lf 1761367) (lf 107758515421204) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 1044928579018129450) (lf 8255135803) (lf 8255135803)) (lf 107214597963816))) (node (node (node (lf 5033271307) (lf 783705503087001616) (lf 5033271307) (lf 5033271307)) (node (lf 35737953558569) (lf 9150512897748741242926) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843297) (lf 909834883244310596) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 1044949469739221048) (lf 3178761) (lf 3178761))) (node (node (lf 3422724115) (lf 963853888912687128) (lf 3422724115) (lf 3422724115)) (node (lf 15503909063) (lf 9298140903429819285568) (lf 15503909063) (lf 15503909063)) (node (lf 7181262891) (lf 76969035333644) (lf 7181262891) (lf 7181262891)) (lf 3260741)) (node (node (lf 990879889489084556) (lf 864776894657396764) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1513271053890756624) (lf 122608834625599) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7986896979) (lf 945863679390810132) (lf 7986896979) (lf 7986896979)) (lf 3539321)) (node (node (lf 31338833174537) (lf 1008901980485435432) (lf 31338833174537) (lf 31338833174537)) (node (lf 8120885273) (lf 860280998456541222) (lf 8120885273) (lf 8120885273)) (node (lf 14020102025499227422780) (lf 108856349229104) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 1080971125167358006)))) (node (node (node (node (lf 1138823) (lf 14362894422) (lf 1138823) (lf 1138823)) (node (lf 15772115115) (lf 1008911876090232872) (lf 15772115115) (lf 15772115115)) (node (lf 138003407855819) (lf 882798990016897066) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105591) (lf 936857579513495600) (lf 2105591) (lf 2105591))) (node (node (lf 9731940491) (lf 7084387473004291375120) (lf 9731940491) (lf 9731940491)) (node (lf 68723839311901) (lf 7896134305132256542774) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 945866978798223434) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 8117513256112264724548) (lf 3391773) (lf 3391773))) (node (node (lf 10268893319) (lf 102264782405656) (lf 10268893319) (lf 10268893319)) (node (lf 127557309071496) (lf 119861129461846) (lf 127557309071496) (lf 127557309071496)) (node (lf 16980484331) (lf 1044912086343680012) (lf 16980484331) (lf 16980484331)) (lf 3162451)) (node (node (lf 1237135) (lf 8264979100320919928860) (lf 1237135) (lf 1237135)) (node (lf 133605092925651) (lf 1062924286098661384) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147479) (lf 91263492096038) (lf 8121147479) (lf 8121147479)) (lf 878287699444989976))) (node (node (node (lf 4764852231) (lf 1135023667417153620) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260774) (lf 1080980466318344232) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057693) (lf 127550328922160) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067569) (lf 107756703383602) (lf 8658067569) (lf 8658067569))) (node (node (lf 13892706443) (lf 138548129792016) (lf 13892706443) (lf 13892706443)) (node (lf 17181450430) (lf 123157785346106) (lf 17181450430) (lf 17181450430)) (node (lf 15638257831) (lf 1044957723861254236) (lf 15638257831) (lf 15638257831)) (lf 3195179)) (node (node (lf 10738671766) (lf 123155503644696) (lf 10738671766) (lf 10738671766)) (node (lf 1053962173196812426) (lf 8855392031758801862734) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 93462515236884) (lf 16040911023) (lf 16040911023)) (lf 3473761)) (node (node (lf 6510092321) (lf 123155772080156) (lf 6510092321) (lf 6510092321)) (node (lf 5704933397) (lf 122606686879764) (lf 5704933397) (lf 5704933397)) (node (lf 8121032761) (lf 8707908129171172032550) (lf 8121032761) (lf 8121032761)) (lf 107212853018652))) (node (node (node (lf 22541129293829) (lf 7895891089861657165840) (lf 22541129293829) (lf 22541129293829)) (node (lf 11216124835161333628944) (lf 9297996778346138517550) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1135030266232520860) (lf 122609640030264) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17248952545) (lf 120952453562424) (lf 17248952545) (lf 17248952545))) (node (node (lf 79724190736521) (lf 8043483061248158040088) (lf 79724190736521) (lf 79724190736521)) (node (lf 11953940565910645915652) (lf 136352327729216) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860028456) (lf 936823494652854280) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3522875)) (node (node (lf 14698373275) (lf 9150548914451132366872) (lf 14698373275) (lf 14698373275)) (node (lf 131405532684431) (lf 9150566962934502342742) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192074449) (lf 120952453529620) (lf 132507192074449) (lf 132507192074449)) (lf 3309933)) (node (node (lf 88859811084653856798556166) (lf 9298167905236374257692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 135804116164807) (lf 111057050353684) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 8117504234619358806058) (lf 16980598971) (lf 16980598971)) (lf 113262784528424))) (node (node (node (lf 11476770955) (lf 927820693310341136) (lf 11476770955) (lf 11476770955)) (node (lf 66524279136297) (lf 8855446057362144362542) (lf 66524279136297) (lf 66524279136297)) (node (lf 141302345474257) (lf 990899676537126980) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326217) (lf 891820483057057852) (lf 3326217) (lf 3326217))) (node (node (lf 14161240211) (lf 1116976278524985368) (lf 14161240211) (lf 14161240211)) (node (lf 8486466157489704943750) (lf 9150666030031676768320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 1044912086343385100) (lf 15906726059) (lf 15906726059)) (lf 3211591)) (node (node (lf 120957017759884) (lf 1008892084880736284) (lf 120957017759884) (lf 120957017759884)) (node (lf 132506252353743) (lf 860278797419986952) (lf 132506252353743) (lf 132506252353743)) (node (lf 1990867) (lf 1062963868517138452) (lf 1990867) (lf 1990867)) (lf 3391869)) (node (node (lf 57728186064937) (lf 864791188308672552) (lf 57728186064937) (lf 57728186064937)) (node (lf 8120967193) (lf 105014500933670) (lf 8120967193) (lf 8120967193)) (node (lf 139105067180253) (lf 120952453529648) (lf 139105067180253) (lf 139105067180253)) (lf 927848738104918074)))) (node (node (node (node (lf 1597579) (lf 16644595832) (lf 1597579) (lf 1597579)) (node (lf 1400973) (lf 13825065000) (lf 1400973) (lf 1400973)) (node (lf 9224371956933029675162) (lf 1004423674591936554) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 990902974870536240) (lf 2056439) (lf 2056439))) (node (node (lf 1171471) (lf 7822284257551779889168) (lf 1171471) (lf 1171471)) (node (lf 516143) (lf 9150666024534118629430) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 1044957722653294666) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 8707800062571324244042) (lf 3408159) (lf 3408159))) (node (node (lf 14429642899) (lf 9297996766251510611992) (lf 14429642899) (lf 14429642899)) (node (lf 12175328519692063694914) (lf 138552827412566) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211051) (lf 1044912086343712780) (lf 7584211051) (lf 7584211051)) (lf 3178841)) (node (node (lf 1826959) (lf 7600923335263932383260) (lf 1826959) (lf 1826959)) (node (lf 133605361377491) (lf 1004393985764278284) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 1044926379994841126) (lf 16712130803) (lf 16712130803)) (lf 878307490654584856))) (node (node (node (lf 10134560903) (lf 1135024766928781398) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622121) (lf 1080981565829988392) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709890978005) (lf 122609640030258) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034785) (lf 127550328635442) (lf 8658034785) (lf 8658034785))) (node (node (lf 1187857) (lf 8855391997673941401616) (lf 1187857) (lf 1187857)) (node (lf 581699) (lf 8265069188806141919290) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 630578718380752904) (lf 16577781927) (lf 16577781927)) (lf 3440943)) (node (node (lf 1269787) (lf 7822347312344609701912) (lf 1269787) (lf 1269787)) (node (lf 61028197556295) (lf 8265123242996786741326) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856913489) (lf 4026925076) (lf 62129856913489) (lf 62129856913489)) (lf 3162467)) (node (node (lf 15100813469) (lf 7896134290838605381660) (lf 15100813469) (lf 15100813469)) (node (lf 6241820693) (lf 14965669908) (lf 6241820693) (lf 6241820693)) (node (lf 140754200477928) (lf 990885382684278826) (lf 140754200477928) (lf 140754200477928)) (lf 13087506460))) (node (node (node (lf 9740061028098481635332) (lf 702640709391581200) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31339772796967) (lf 8265006131814288850990) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 129757338239032) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 945863679390810168) (lf 3162371) (lf 3162371))) (node (node (lf 114909770817677) (lf 9297861658262689251352) (lf 114909770817677) (lf 114909770817677)) (node (lf 47834057990151) (lf 7896161332227578953792) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712081641) (lf 74770817679368) (lf 16712081641) (lf 16712081641)) (lf 3440961)) (node (node (lf 51129237020685) (lf 9150593950447406153752) (lf 51129237020685) (lf 51129237020685)) (node (lf 8781650092566125265038) (lf 9298239994716249522262) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419314385) (lf 108856349261844) (lf 141303419314385) (lf 141303419314385)) (lf 3408241)) (node (node (lf 100067236438150) (lf 819750793317302312) (lf 100067236438150) (lf 100067236438150)) (node (lf 1108007568553951382) (lf 115455096930324) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250171) (lf 3758506032) (lf 16846250171) (lf 16846250171)) (lf 136352529055784))) (node (node (node (lf 11476885643) (lf 1008885487810969616) (lf 11476885643) (lf 11476885643)) (node (lf 66524816023577) (lf 8855274924974350483510) (lf 66524816023577) (lf 66524816023577)) (node (lf 1013431976714698912) (lf 1062957271447494724) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293453) (lf 1044942872669356092) (lf 3293453) (lf 3293453))) (node (node (lf 10182728842672787832836) (lf 7895990173451506008088) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15638077639) (lf 117661569302606) (lf 15638077639) (lf 15638077639)) (node (lf 16846250155) (lf 8560036924712169029644) (lf 16846250155) (lf 16846250155)) (lf 3162443)) (node (node (lf 778267) (lf 6862972507520915324956) (lf 778267) (lf 778267)) (node (lf 16174948497) (lf 74773166489608) (lf 16174948497) (lf 16174948497)) (node (lf 16712098005) (lf 765703199876530214) (lf 16712098005) (lf 16712098005)) (lf 3359103)) (node (node (lf 10920940896786848227366) (lf 1008906378532012072) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1549304248956272664) (lf 105014501015590) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980484317) (lf 108856349261872) (lf 16980484317) (lf 16980484317)) (lf 1008913531397734458))))) (node (node (node (node (node (lf 155653) (lf 13087801408) (lf 155653) (lf 155653)) (node (lf 10994520702000933650442) (lf 963872580610506792) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 104576584825608357357961290) (lf 1004418176765280294) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007727) (lf 127550328635440) (lf 1007727) (lf 1007727))) (node (node (lf 15944059559947) (lf 95667175669776) (lf 15944059559947) (lf 15944059559947)) (node (lf 104466155389082) (lf 8855301946572114755638) (lf 104466155389082) (lf 104466155389082)) (node (lf 876645) (lf 1004423676470984774) (lf 876645) (lf 876645)) (node (lf 3490065) (lf 1044949469739221052) (lf 3490065) (lf 3490065))) (node (node (lf 10182981046451145187332) (lf 100065759117336) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 15637979273) (lf 138552290541646) (lf 15637979273) (lf 15637979273)) (node (lf 68727060930661) (lf 990868890009862156) (lf 68727060930661) (lf 68727060930661)) (lf 3342667)) (node (node (lf 1319055) (lf 7084369465202851627036) (lf 1319055) (lf 1319055)) (node (lf 50033618214931) (lf 1004413776705437704) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980582613) (lf 882796790993518630) (lf 16980582613) (lf 16980582613)) (lf 3539327))) (node (node (node (lf 4630585349) (lf 1080977173353726030) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 16643981352) (lf 1433647) (lf 1433647)) (node (lf 68725987057755) (lf 107758515421232) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023615) (lf 1062963868517138480) (lf 2023615) (lf 2023615))) (node (node (lf 5301723143) (lf 9298023783451228373008) (lf 5301723143) (lf 5301723143)) (node (lf 1581121) (lf 7896071256936496496698) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1004423677142073424) (lf 1892455) (lf 1892455)) (lf 3162407)) (node (node (lf 31337759285257) (lf 8855301930079440338968) (lf 31337759285257) (lf 31337759285257)) (node (lf 129207314800843) (lf 136354475212896) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 8707800028486463782924) (lf 16175194347) (lf 16175194347)) (lf 3391835)) (node (node (lf 4362346525) (lf 8855301932278463594524) (lf 4362346525) (lf 4362346525)) (node (lf 8043744303020015894674) (lf 936825694683004940) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880247) (lf 7674728331454972461094) (lf 16577880247) (lf 16577880247)) (lf 954846689523687448))) (node (node (node (lf 11208417415) (lf 1135039060579942512) (lf 11208417415) (lf 11208417415)) (node (lf 62125695688721) (lf 1117024657037197352) (lf 62125695688721) (lf 62125695688721)) (node (lf 139103322218709) (lf 122608700391480) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050873) (lf 1044950569250865202) (lf 17249050873) (lf 17249050873))) (node (node (lf 44533509398537) (lf 9150593946049359642640) (lf 44533509398537) (lf 44533509398537)) (node (lf 1663171) (lf 9298276008120105762874) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 74770817384456) (lf 66528037642341) (lf 66528037642341)) (lf 3162419)) (node (node (lf 10537361547) (lf 8043735262827291246616) (lf 10537361547) (lf 10537361547)) (node (lf 114912858300615) (lf 8855401042256591503444) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129454063665) (lf 127550328537108) (lf 62129454063665) (lf 62129454063665)) (lf 3178857)) (node (node (lf 15100813457) (lf 8855392004271011168284) (lf 15100813457) (lf 15100813457)) (node (lf 14295916741) (lf 14965735444) (lf 14295916741) (lf 14295916741)) (node (lf 8389615675) (lf 1044928579018096682) (lf 8389615675) (lf 8389615675)) (lf 1080971123422527516))) (node (node (node (lf 83572548509830) (lf 8264843985735028801552) (lf 83572548509830) (lf 83572548509830)) (node (lf 135252682399910) (lf 123156980039726) (lf 135252682399910) (lf 135252682399910)) (node (lf 1827035) (lf 127558314950716) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 1044946171204288568) (lf 3293443) (lf 3293443))) (node (node (lf 936836693155233928) (lf 10200875032) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 14430101703) (lf 8265105220901695832128) (lf 14430101703) (lf 14430101703)) (node (lf 7315742795) (lf 990866690986704904) (lf 7315742795) (lf 7315742795)) (lf 3178821)) (node (node (lf 121506572230797) (lf 783712100156768284) (lf 121506572230797) (lf 121506572230797)) (node (lf 62127843434513) (lf 9298276037806919712880) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731804368) (lf 127550328635412) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3252619)) (node (node (lf 31339370061863) (lf 954858784151683112) (lf 31339370061863) (lf 31339370061863)) (node (lf 5839167513) (lf 127558314950676) (lf 5839167513) (lf 5839167513)) (node (lf 68726792364093) (lf 129749620244528) (lf 68726792364093) (lf 68726792364093)) (lf 927848737836482614)))) (node (node (node (node (lf 286727) (lf 1116999922857476160) (lf 286727) (lf 286727)) (node (lf 11745452171) (lf 927847081589604392) (lf 11745452171) (lf 11745452171)) (node (lf 121510733439131) (lf 105014769369130) (lf 121510733439131) (lf 121510733439131)) (node (lf 909407) (lf 990899676335603760) (lf 909407) (lf 909407))) (node (node (lf 1206980094371930122) (lf 8855220860888101011472) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 35738222026781) (lf 123157516910646) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 1062972120894373958) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 7674755369545411149892) (lf 3326229) (lf 3326229))) (node (node (lf 3691175955) (lf 8855256894083166552088) (lf 3691175955) (lf 3691175955)) (node (lf 1044949476048404616) (lf 131955623329876) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1639378441399517284) (lf 882782497342423052) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3490127)) (node (node (lf 1269903) (lf 9150404801462079504412) (lf 1269903) (lf 1269903)) (node (lf 102158438020455122562727954) (lf 990866691188293640) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138555110080724) (lf 990883183661023270) (lf 138555110080724) (lf 138555110080724)) (lf 963877532305375248))) (node (node (node (lf 1105927) (lf 1008922877850550356) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 1117005965339246632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 68725718605853) (lf 114355585286192) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 1062970465587003440) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 11745239183) (lf 123154966773776) (lf 11745239183) (lf 11745239183)) (node (lf 96718788228421268288176160) (lf 113262180548666) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040927463) (lf 1044950569250971730) (lf 16040927463) (lf 16040927463)) (lf 3424553)) (node (node (lf 84626873552489231146975240) (lf 116558433779736) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1053962173398212802) (lf 138555109113976) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 91263491948564) (lf 16040943823) (lf 16040943823)) (lf 3318163)) (node (node (lf 6509830169) (lf 116558702215196) (lf 6509830169) (lf 6509830169)) (node (lf 1744981) (lf 1044912086343999500) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 8560199068592405823526) (lf 2039929) (lf 2039929)) (lf 1080971123154092056))) (node (node (node (lf 1122313) (lf 6420151563962208682000) (lf 1122313) (lf 1122313)) (node (lf 62126769446929) (lf 7084387489496965791790) (lf 62126769446929) (lf 62126769446929)) (node (lf 1135030266232520916) (lf 114355585286200) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249018097) (lf 108856349261880) (lf 17249018097) (lf 17249018097))) (node (node (lf 82209907429036952849072140) (lf 7084252369413516525592) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1459212463387459588) (lf 119859653066816) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13282196226605860044900) (lf 8560036922513145774088) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3424567)) (node (node (lf 14698111123) (lf 8043744270026546003992) (lf 14698111123) (lf 14698111123)) (node (lf 131405532717255) (lf 9150593983432754987092) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991730552880) (lf 107756703383572) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3342697)) (node (node (lf 417827) (lf 8265105201110486532124) (lf 417827) (lf 417827)) (node (lf 5839151175) (lf 122608700391444) (lf 5839151175) (lf 5839151175)) (node (lf 16980599027) (lf 7453367404769078444074) (lf 16980599027) (lf 16980599027)) (lf 107214866432040))) (node (node (node (lf 5033517067) (lf 819734300642836496) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558553) (lf 9150539919346505515054) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321745) (lf 936856481008582724) (lf 6510321745) (lf 6510321745)) (node (lf 3211529) (lf 1062963868517138488) (lf 3211529) (lf 3211529))) (node (node (lf 5570207763) (lf 981868287690604568) (lf 5570207763) (lf 5570207763)) (node (lf 14430036103) (lf 8855446067257749012544) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 76969572204556) (lf 16040960235) (lf 16040960235)) (lf 3293509)) (node (node (lf 120957017759898) (lf 10469310492) (lf 120957017759898) (lf 120957017759898)) (node (lf 15101206735) (lf 630578720997998600) (lf 15101206735) (lf 15101206735)) (node (lf 7718199347) (lf 990899676335603732) (lf 7718199347) (lf 7718199347)) (lf 3187075)) (node (node (lf 57728185999399) (lf 1080959575597105192) (lf 57728185999399) (lf 57728185999399)) (node (lf 8120967253) (lf 1004396186532397094) (lf 8120967253) (lf 8120967253)) (node (lf 114852675792889672121417788) (lf 111055640920112) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1116999922186387510)))) (node (node (node (node (lf 1204359) (lf 14631329882) (lf 1204359) (lf 1204359)) (node (lf 15771984011) (lf 1080969471201902632) (lf 15771984011) (lf 15771984011)) (node (lf 120410684874907) (lf 882810541734133802) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105583) (lf 990900775847247920) (lf 2105583) (lf 2105583))) (node (node (lf 10537246859) (lf 102264245534736) (lf 10537246859) (lf 10537246859)) (node (lf 532543) (lf 8265069186607118663734) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 1004418179181199434) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 8707908145663846449220) (lf 3490077) (lf 3490077))) (node (node (lf 12282175639) (lf 7896044216647034552344) (lf 12282175639) (lf 12282175639)) (node (lf 1663051) (lf 123159664394326) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 891789696731414540) (lf 16980517101) (lf 16980517101)) (lf 3195219)) (node (node (lf 1564823) (lf 8855274910680699322396) (lf 1564823) (lf 1564823)) (node (lf 118211795902611) (lf 76972189450252) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147447) (lf 882796790993584166) (lf 8121147447) (lf 8121147447)) (lf 107212584583192))) (node (node (node (lf 4764917767) (lf 1008923977362178134) (lf 4764917767) (lf 4764917767)) (node (lf 1071961176664260750) (lf 1117009263874179112) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725718556701) (lf 12818251826) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067553) (lf 114354578456626) (lf 8658067553) (lf 8658067553))) (node (node (lf 11745222791) (lf 7822347307946563190800) (lf 11745222791) (lf 11745222791)) (node (lf 140750441922720) (lf 131953878499386) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040911047) (lf 1062972122370768988) (lf 16040911047) (lf 16040911047)) (lf 3244331)) (node (node (lf 10268885128) (lf 131951596797976) (lf 10268885128) (lf 10268885128)) (node (lf 8634058124478159274122) (lf 8265105228598277226574) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 1044928579017981972) (lf 16040714415) (lf 16040714415)) (lf 3490145)) (node (node (lf 10805813401) (lf 131951865233436) (lf 10805813401) (lf 10805813401)) (node (lf 51132995624981) (lf 122606955347988) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259417144) (lf 93462246850602) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 878301993364799516))) (node (node (node (lf 22541666230281) (lf 8264825971336519286800) (lf 22541666230281) (lf 22541666230281)) (node (lf 11289920813158002606098) (lf 105564793733166) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1135028616763703452) (lf 122610311200824) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17248952513) (lf 127550328635448) (lf 17248952513) (lf 17248952513))) (node (node (lf 114908697059469) (lf 8264843990133075312664) (lf 114908697059469) (lf 114908697059469)) (node (lf 14228693186) (lf 138551351017536) (lf 14228693186) (lf 14228693186)) (node (lf 136905372803303) (lf 990866690986606600) (lf 136905372803303) (lf 136905372803303)) (lf 3350935)) (node (node (lf 8043618171440365453450) (lf 8265123213309972791320) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8781650092566125297862) (lf 8855446079352376918102) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419347177) (lf 127550328602644) (lf 141303419347177) (lf 141303419347177)) (lf 3342701)) (node (node (lf 88859811120682653817520134) (lf 9150666010240467468316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 135804116066455) (lf 122609103093780) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315739) (lf 8560226092389193351210) (lf 16846315739) (lf 16846315739)) (lf 116561319460904))) (node (node (node (lf 13624254603) (lf 954842291477217296) (lf 13624254603) (lf 13624254603)) (node (lf 66524279136281) (lf 9150593962542034059310) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890896033) (lf 1004423676336767044) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178765) (lf 936856480001851452) (lf 3178765) (lf 3178765))) (node (node (lf 115459056910483) (lf 1134990677302902808) (lf 115459056910483) (lf 115459056910483)) (node (lf 14027382981) (lf 9298239982621621616704) (lf 14027382981) (lf 14027382981)) (node (lf 16040943819) (lf 1062926485121302540) (lf 16040943819) (lf 16040943819)) (lf 3227975)) (node (node (lf 270351) (lf 1080949679992406044) (lf 270351) (lf 270351)) (node (lf 132505178595473) (lf 1004393985495842824) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880275) (lf 990907372917112852) (lf 16577880275) (lf 16577880275)) (lf 3416479)) (node (node (lf 57727649128457) (lf 12214255656) (lf 57727649128457) (lf 57727649128457)) (node (lf 1549304248956272724) (lf 122606686978086) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 17249050861) (lf 127550328602672) (lf 17249050861) (lf 17249050861)) (lf 954870335869190202)))) (node (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (node (lf 1941675) (lf 14227767336) (lf 1941675) (lf 1941675)) (node (lf 9224371956933029609626) (lf 12818202672) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 1044946171204288560) (lf 2056431) (lf 2056431))) (node (node (lf 1140973575) (lf 7896071233846752313360) (lf 1140973575) (lf 1140973575)) (node (lf 1581247) (lf 9298239977124063477814) (lf 1581247) (lf 1581247)) (node (lf 133056612319426) (lf 1062960569982378058) (lf 133056612319426) (lf 133056612319426)) (node (lf 3440927) (lf 8117513262709334491216) (lf 3440927) (lf 3440927))) (node (node (lf 12282159239) (lf 105563317338136) (lf 12282159239) (lf 12282159239)) (node (lf 12175256455500754599946) (lf 123159932829786) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211023) (lf 7453367388276404027404) (lf 7584211023) (lf 7584211023)) (lf 3211609)) (node (node (lf 8191210140627507527822) (lf 7822284264148849655836) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410953375891) (lf 122604942131212) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 1062940778772758566) (lf 16712130791) (lf 16712130791)) (lf 10200834072))) (node (node (node (lf 11208302727) (lf 1080987068958376032) (lf 11208302727) (lf 11208302727)) (node (lf 26941189333009) (lf 1117010363385823272) (lf 26941189333009) (lf 26941189333009)) (node (lf 139103322218715) (lf 122610311200818) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034753) (lf 1044942872669356082) (lf 8658034753) (lf 8658034753))) (node (node (lf 44531361898509) (lf 8265105194513416765456) (lf 44531361898509) (lf 44531361898509)) (node (lf 614467) (lf 9150539925943575281722) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 630578718649188360) (lf 15503777959) (lf 15503777959)) (lf 3457327)) (node (node (lf 3959660571) (lf 7896134288639582126104) (lf 3959660571) (lf 3959660571)) (node (lf 100948774286038799349235726) (lf 9150593980134220103758) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 70926084186217) (lf 107756703318036) (lf 70926084186217) (lf 70926084186217)) (lf 3195235)) (node (node (lf 10805780625) (lf 8043708243428550230044) (lf 10805780625) (lf 10805780625)) (node (lf 5704818709) (lf 6375751700) (lf 5704818709) (lf 5704818709)) (node (lf 2056315) (lf 1044928579018031146) (lf 2056315) (lf 2056315)) (lf 927848736091652124))) (node (node (node (lf 84122371432583) (lf 6862891436130552741904) (lf 84122371432583) (lf 84122371432583)) (node (lf 65424767508519) (lf 8855301942174068244526) (lf 65424767508519) (lf 65424767508519)) (node (lf 778331) (lf 107764957872188) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 990899676335603768) (lf 3187075) (lf 3187075))) (node (node (lf 720655664502898824) (lf 783709901133512728) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12027736550504854511682) (lf 8265096213702441074752) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136355549880550) (lf 882780298319167496) (lf 136355549880550) (lf 136355549880550)) (lf 3473729)) (node (node (lf 51131384569877) (lf 9298167903037351002136) (lf 51131384569877) (lf 51131384569877)) (node (lf 8781650092016033906830) (lf 9298276023513268551766) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107210014928) (lf 111055640952852) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3457393)) (node (node (lf 126456052433063) (lf 837765192095219752) (lf 126456052433063) (lf 126456052433063)) (node (lf 1108007568553853078) (lf 122609640030228) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846119099) (lf 4026941488) (lf 16846119099) (lf 16846119099)) (lf 13087653934))) (node (node (node (lf 13624369291) (lf 1080943082922639376) (lf 13624369291) (lf 13624369291)) (node (lf 66524279021593) (lf 105565330604086) (lf 66524279021593) (lf 66524279021593)) (node (lf 1153045214564941984) (lf 909835982755938374) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326221) (lf 909835981346619452) (lf 3326221) (lf 3326221))) (node (node (lf 83418980732527781374738436) (lf 8264925054926368129048) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14027382921) (lf 119860592590926) (lf 14027382921) (lf 14027382921)) (node (lf 15772246187) (lf 7231889365801174908940) (lf 15772246187) (lf 15772246187)) (lf 3195211)) (node (node (lf 188431) (lf 95667980976156) (lf 188431) (lf 188431)) (node (lf 1080987069898670224) (lf 882780300131205128) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2040051) (lf 7231889380094826070054) (lf 2040051) (lf 2040051)) (lf 3383707)) (node (node (lf 89464347826477860678582280) (lf 1080963973643681832) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1794139) (lf 1004410480183771174) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910172) (lf 111055640952880) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 1080971125435793466))))) (node (node (node (node (node (lf 286725) (lf 963877535526600768) (lf 286725) (lf 286725)) (node (lf 10994736874783047434250) (lf 1080966172666970152) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 104576584825608357357961242) (lf 1004423674323501094) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007711) (lf 129749620326448) (lf 1007711) (lf 1007711))) (node (node (lf 15944059559941) (lf 7822203192758487072784) (lf 15944059559941) (lf 15944059559941)) (node (lf 137451705688234) (lf 9150449851752004452406) (lf 137451705688234) (lf 137451705688234)) (node (lf 942181) (lf 1044943972181205062) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 1062963868517138492) (lf 3522833) (lf 3522833))) (node (node (lf 1237015) (lf 7822239225953552613400) (lf 1237015) (lf 1237015)) (node (lf 15638077577) (lf 117661971955796) (lf 15638077577) (lf 15638077577)) (node (lf 13429788193594314408036) (lf 76969572450316) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359055)) (node (node (lf 1564833) (lf 100066027552796) (lf 1564833) (lf 1564833)) (node (lf 102158438020456222141603906) (lf 936823495659749384) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2072825) (lf 891803990382477350) (lf 2072825) (lf 2072825)) (lf 878285499884830736))) (node (node (node (lf 1409392645) (lf 1117005970372755534) (lf 1409392645) (lf 1409392645)) (node (lf 26941189349415) (lf 16912449576) (lf 26941189349415) (lf 26941189349415)) (node (lf 53332555816989) (lf 122608834625584) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958111) (lf 990907372917112880) (lf 1958111) (lf 1958111))) (node (node (lf 5301985295) (lf 113259361976336) (lf 5301985295) (lf 5301985295)) (node (lf 35738222010417) (lf 8265006138411358617658) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047274567) (lf 1044949469739343952) (lf 7047274567) (lf 7047274567)) (lf 3211559)) (node (node (lf 1677893641) (lf 9150449835259330035736) (lf 1677893641) (lf 1677893641)) (node (lf 120410416439435) (lf 138553498501216) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 8560280119092047478796) (lf 16175194343) (lf 16175194343)) (lf 3473755)) (node (node (lf 6509830173) (lf 9150449837458353291292) (lf 6509830173) (lf 6509830173)) (node (lf 8929188018558074372242) (lf 945832893937762316) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 8117450189224807006246) (lf 16577781975) (lf 16577781975)) (lf 954870333587488792))) (node (node (node (lf 13355901063) (lf 1135043458626453624) (lf 13355901063) (lf 13355901063)) (node (lf 35737416572945) (lf 1135039055815114792) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709890928797) (lf 108864469516344) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249050865) (lf 1044956066809086002) (lf 17249050865) (lf 17249050865))) (node (node (lf 82208726765350394861289480) (lf 9150666003643397701648) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1728707) (lf 113262583201856) (lf 1728707) (lf 1728707)) (node (lf 62129454227497) (lf 990866690986377224) (lf 62129454227497) (lf 62129454227497)) (lf 3227955)) (node (node (lf 12550643867) (lf 8265096191712208519192) (lf 12550643867) (lf 12550643867)) (node (lf 131405666967755) (lf 9150548947436481200212) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991999184976) (lf 129749620228116) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3211625)) (node (node (lf 15101075617) (lf 9150539909450900865052) (lf 15101075617) (lf 15101075617)) (node (lf 14832804037) (lf 14965768212) (lf 14832804037) (lf 14832804037)) (node (lf 8255332443) (lf 1062942977796014122) (lf 8255332443) (lf 8255332443)) (lf 1116999920441557020))) (node (node (node (lf 1138699) (lf 8855139796094808195088) (lf 1138699) (lf 1138699)) (node (lf 135252682399894) (lf 131953073193006) (lf 135252682399894) (lf 135252682399894)) (node (lf 1827031) (lf 891820484734795844) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 945870276460675128) (lf 3318163) (lf 3318163))) (node (node (lf 936836693155217544) (lf 927825091356852248) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 15503843527) (lf 8855401031261475225664) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 1044909887320457224) (lf 7315742763) (lf 7315742763)) (lf 3195205)) (node (node (lf 121506840682637) (lf 819740897712603164) (lf 121506840682637) (lf 121506840682637)) (node (lf 62128917192721) (lf 14965792788) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011597586640) (lf 129749620326420) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3424633)) (node (node (lf 26940786663433) (lf 963865983540641832) (lf 26940786663433) (lf 26940786663433)) (node (lf 8120967255) (lf 129749620613140) (lf 8120967255) (lf 8120967255)) (node (lf 14020102025499227553884) (lf 4026990640) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 963877534855512118)))) (node (node (node (node (lf 155659) (lf 13826023502) (lf 155659) (lf 155659)) (node (lf 15772016811) (lf 954868679756480552) (lf 15772016811) (lf 15772016811)) (node (lf 138003542139083) (lf 105014769418282) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138689183988937637950) (lf 1044942872669356080) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1206980094170578948) (lf 9150368766067990708240) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 68723839311931) (lf 131953610063926) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 936859779543466058) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 8560226106682844512324) (lf 3424537) (lf 3424537))) (node (node (lf 5838921751) (lf 9150404799263056248856) (lf 5838921751) (lf 5838921751)) (node (lf 127556637982856) (lf 136353669906516) (lf 127556637982856) (lf 127556637982856)) (node (lf 1639378441600868452) (lf 936825693676175372) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3539279)) (node (node (lf 1564827) (lf 102265050841116) (lf 1564827) (lf 1564827)) (node (lf 102158438020456222074355730) (lf 1004423672310235144) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 1044926379994775590) (lf 2023543) (lf 2023543)) (lf 1008913528579162128))) (node (node (node (lf 2617319431) (lf 1080980471888609364) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971431) (lf 963886874261880872) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057749) (lf 120952655151152) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105473) (lf 1062977062656868400) (lf 2105473) (lf 2105473))) (node (node (lf 13892722831) (lf 131951059927056) (lf 13892722831) (lf 13892722831)) (node (lf 96718788228421268019740704) (lf 116560715481146) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577798375) (lf 1044957723190165586) (lf 16577798375) (lf 16577798375)) (lf 3457321)) (node (node (lf 87971199107208) (lf 117657945423896) (lf 87971199107208) (lf 87971199107208)) (node (lf 981897982089117834) (lf 7896161339924160348238) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 1044926379994693652) (lf 16040943791) (lf 16040943791)) (lf 3375457)) (node (node (lf 4362346513) (lf 117658213859356) (lf 4362346513) (lf 4362346513)) (node (lf 6241820755) (lf 1044957718492545036) (lf 6241820755) (lf 6241820755)) (node (lf 8121147497) (lf 8560226090190170095654) (lf 8121147497) (lf 8121147497)) (lf 1116999920173121560))) (node (node (node (lf 22541666164743) (lf 7084234350616960499728) (lf 22541666164743) (lf 22541666164743)) (node (lf 11215908654132681310224) (lf 7600896323561772761134) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1008927827197329564) (lf 115461539381304) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249018081) (lf 114354578489400) (lf 17249018081) (lf 17249018081))) (node (node (lf 82209907429036952849072136) (lf 85772107743256) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1459221259480481796) (lf 123158187999296) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282160193960349040680) (lf 74770549178376) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359035)) (node (node (lf 12550627467) (lf 8265105198911463276568) (lf 12550627467) (lf 12550627467)) (node (lf 113813078204559) (lf 9298167936022699835476) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107241) (lf 114354578456596) (lf 132507192107241) (lf 132507192107241)) (lf 3195245)) (node (node (lf 1368103) (lf 9150548916650155622428) (lf 1368103) (lf 1368103)) (node (lf 7986667603) (lf 108858027065364) (lf 7986667603) (lf 7986667603)) (node (lf 16980599019) (lf 7674728333653995716650) (lf 16980599019) (lf 16980599019)) (lf 107215269134376))) (node (node (node (lf 9597722763) (lf 864770297587630096) (lf 9597722763) (lf 9597722763)) (node (lf 66524816023607) (lf 8265105211006091182126) (lf 66524816023607) (lf 66524816023607)) (node (lf 8657838161) (lf 945863680263340100) (lf 8657838161) (lf 8657838161)) (node (lf 3260681) (lf 1062970465587003448) (lf 3260681) (lf 3260681))) (node (node (lf 5570453523) (lf 1008889885857480728) (lf 5570453523) (lf 5570453523)) (node (lf 15503777927) (lf 9150593972437638709312) (lf 15503777927) (lf 15503777927)) (node (lf 16846266603) (lf 76969840640012) (lf 16846266603) (lf 16846266603)) (lf 3342661)) (node (node (lf 990879889489084556) (lf 954848888546983964) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16174948559) (lf 74773166194696) (lf 16174948559) (lf 16174948559)) (node (lf 2023667) (lf 990906273405468692) (lf 2023667) (lf 2023667)) (lf 3219847)) (node (node (lf 57727112241161) (lf 1116988373152940072) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510256153) (lf 105014500917286) (lf 6510256153) (lf 6510256153)) (node (lf 16980599021) (lf 114354578456624) (lf 16980599021) (lf 16980599021)) (lf 1135014320695902262)))) (node (node (node (node (lf 1597575) (lf 15033983072) (lf 1597575) (lf 1597575)) (node (lf 129204361715851) (lf 1116998268757737512) (lf 129204361715851) (lf 129204361715851)) (node (lf 9224371956933029675210) (lf 882798991828877354) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 1044943972181000240) (lf 2105567) (lf 2105567))) (node (node (lf 10537279629) (lf 9297996761853464100880) (lf 10537279629) (lf 10537279629)) (node (lf 516155) (lf 9150539923744552026166) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 990902975072010314) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 8560226107782356140102) (lf 3522845) (lf 3522845))) (node (node (lf 14429659287) (lf 8855274908481676066840) (lf 14429659287) (lf 14429659287)) (node (lf 58829979639883) (lf 131955757547606) (lf 58829979639883) (lf 58829979639883)) (node (lf 138554573168874) (lf 936825693676208140) (lf 138554573168874) (lf 138554573168874)) (lf 3277139)) (node (node (lf 1826967) (lf 9150422815860589019164) (lf 1826967) (lf 1826967)) (node (lf 133605361361107) (lf 122604941901836) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986896951) (lf 909818389160460326) (lf 7986896951) (lf 7986896951)) (lf 878301993096364056))) (node (node (node (lf 4765048839) (lf 1080981571400237142) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664227982) (lf 1135023662652096552) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839366271999406669852) (lf 107764957872178) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658067521) (lf 129749620293682) (lf 8658067521) (lf 8658067521))) (node (node (lf 13892706439) (lf 8855364976076177129488) (lf 13892706439) (lf 13892706439)) (node (lf 140750441922720) (lf 136351925076026) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040911015) (lf 1062977070374420584) (lf 16040911015) (lf 16040911015)) (lf 3309867)) (node (node (lf 87971199107208) (lf 136349643374616) (lf 87971199107208) (lf 87971199107208)) (node (lf 1695823) (lf 9150548944137946316878) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 1062942977795899412) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3514795)) (node (node (lf 10805813393) (lf 136349911810076) (lf 10805813393) (lf 10805813393)) (node (lf 46734814781461) (lf 12818186260) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130793) (lf 93462515286058) (lf 16712130793) (lf 16712130793)) (lf 10469269532))) (node (node (node (lf 9739988966106397196292) (lf 8855121781696298680336) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11289920815357025861650) (lf 7822284274044454305838) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1135030266232471708) (lf 127550328922168) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17248821441) (lf 129749620326456) (lf 17248821441) (lf 17248821441))) (node (node (lf 88520417976457) (lf 8855139800492854706200) (lf 88520417976457) (lf 88520417976457)) (node (lf 1630279) (lf 7896134310629814681664) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 1044909887320358920) (lf 16175145191) (lf 16175145191)) (lf 3375425)) (node (node (lf 1286173) (lf 9298140881439586730008) (lf 1286173) (lf 1286173)) (node (lf 8191291231262545068174) (lf 9150593984532266614870) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057856721) (lf 129749620293652) (lf 132507057856721) (lf 132507057856721)) (lf 3285391)) (node (node (lf 100617059360903) (lf 9298239962830412316700) (lf 100617059360903) (lf 100617059360903)) (node (lf 1108007568553951430) (lf 114355585286164) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315707) (lf 8707800044979138199594) (lf 16846315707) (lf 16846315707)) (lf 117660831105064))) (node (node (node (lf 11476787339) (lf 963849490866176016) (lf 11476787339) (lf 11476787339)) (node (lf 35737953443865) (lf 9150666020136072118318) (lf 35737953443865) (lf 35737953443865)) (node (lf 141302345474209) (lf 1044942872669577284) (lf 141302345474209) (lf 141302345474209)) (node (lf 3195149) (lf 945863679390810172) (lf 3195149) (lf 3195149))) (node (node (lf 15944596496403) (lf 7084333434206809341976) (lf 15944596496403) (lf 15944596496403)) (node (lf 15637995717) (lf 9298276011418640646208) (lf 15637995717) (lf 15637995717)) (node (lf 16040943787) (lf 747674507178983436) (lf 16040943787) (lf 16040943787)) (lf 3260743)) (node (node (lf 778273) (lf 1116978477548240924) (lf 778273) (lf 778273)) (node (lf 16175079633) (lf 105012487651336) (lf 16175079633) (lf 16175079633)) (node (lf 16846315731) (lf 1044956066809085972) (lf 16846315731) (lf 16846315731)) (lf 3506557)) (node (node (lf 57728185999369) (lf 927841584031383592) (lf 57728185999369) (lf 57728185999369)) (node (lf 1549291054145634328) (lf 105014500982822) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 17249050845) (lf 129749620293680) (lf 17249050845) (lf 17249050845)) (lf 963877535123947578)))) (node (node (node (node (lf 106662426919046) (lf 954876383787122766) (lf 106662426919046) (lf 106662426919046)) (node (lf 15906201741) (lf 14362001448) (lf 15906201741) (lf 15906201741)) (node (lf 9224371956382669815962) (lf 12818251824) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 945870276460675120) (lf 2056415) (lf 2056415))) (node (node (lf 3154255887) (lf 8265006115321614434320) (lf 3154255887) (lf 3154255887)) (node (lf 1564859) (lf 105565599039546) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 945870277333106768) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 8560235120479169036368) (lf 3473695) (lf 3473695))) (node (node (lf 14429642887) (lf 7822284261949826400280) (lf 14429642887) (lf 14429642887)) (node (lf 12175328513094792527882) (lf 131956025983066) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584210991) (lf 7674728317161321299980) (lf 7584210991) (lf 7584210991)) (lf 3277145)) (node (node (lf 1318945) (lf 7896071240443822080028) (lf 1318945) (lf 1318945)) (node (lf 133605092909203) (lf 882810539720867852) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130775) (lf 882796790993616934) (lf 16712130775) (lf 16712130775)) (lf 10201096216))) (node (node (node (lf 13355786375) (lf 1117015865977405536) (lf 13355786375) (lf 13355786375)) (node (lf 62125695688745) (lf 1080987063388209192) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709890977949) (lf 127558314950706) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969249) (lf 1044946171204288562) (lf 8657969249) (lf 8657969249))) (node (node (lf 26939175837705) (lf 8855401004873196158992) (lf 26939175837705) (lf 26939175837705)) (node (lf 680003) (lf 9298113878533520130106) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 7231754255613330292744) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522863)) (node (node (lf 6107144219) (lf 8265069170114444247064) (lf 6107144219) (lf 6107144219)) (node (lf 100949364644900102929465358) (lf 9298167932724164952142) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 114354578391060) (lf 62129722695761) (lf 62129722695761)) (lf 3228003)) (node (node (lf 12953329817) (lf 8265069172313467502620) (lf 12953329817) (lf 12953329817)) (node (lf 51132995510293) (lf 14965686292) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615731) (lf 1044928579018047530) (lf 8389615731) (lf 8389615731)) (lf 954870333855924252))) (node (node (node (lf 9731907719) (lf 7084252365015470014480) (lf 9731907719) (lf 9731907719)) (node (lf 93696104730989123407757334) (lf 9150449847353957941294) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 107758515421244) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 1044942872669356088) (lf 3219847) (lf 3219847))) (node (node (lf 7674566190327676371080) (lf 819738698689347608) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12027664488512300269574) (lf 8855392024062220468288) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 936823494652919816) (lf 1925227) (lf 1925227)) (lf 3506497)) (node (node (lf 51131384569869) (lf 9150666008041444212760) (lf 51131384569869) (lf 51131384569869)) (node (lf 1712209) (lf 9150593986731289870426) (lf 1712209) (lf 1712209)) (node (lf 1153054011731837160) (lf 114354578489364) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3482023)) (node (node (lf 126455515504774) (lf 864786790262095912) (lf 126455515504774) (lf 126455515504774)) (node (lf 9076798001593970114710) (lf 120952655151124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 114354578407472) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 963877534318641198))) (node (node (node (lf 13624500363) (lf 1116971880478474256) (lf 13624500363) (lf 13624500363)) (node (lf 1531963) (lf 7822284278442500816950) (lf 1531963) (lf 1531963)) (node (lf 9445746397716005126304) (lf 936857580520210502) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375377) (lf 945864778902454332) (lf 3375377) (lf 3375377))) (node (node (lf 10182981046451145187346) (lf 8855220865286147522584) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15637995657) (lf 123159127523406) (lf 15637995657) (lf 15637995657)) (node (lf 9224444023324234301610) (lf 76969572433932) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244363)) (node (node (lf 86441664369572614215221262) (lf 7600842270470639566876) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728595) (lf 891787499385962504) (lf 1728595) (lf 1728595)) (node (lf 16980533461) (lf 8560054953404329705510) (lf 16980533461) (lf 16980533461)) (lf 3408255)) (node (node (lf 10920940896786848227336) (lf 1116992771199516712) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 51133398278219) (lf 1004411579695415334) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 114354578489392) (lf 1056891) (lf 1056891)) (lf 1135014320964337722))))))
set_option maxRecDepth 524288 in
private def p27978 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14ac2b2468f8ed21a3a11ac1db03c212dc11a4fd58b2e0784259830e9fa708c405a80ad00c91036206819c8d371a6c0bf4fd180560b427e7c1031f9b1a0c16841f98db607e4356c7690d591b363b486cc9f970a4c6f34fc98a56157a7e3c20b05093f160de80e49f8703ac4ff4fc19e5e1aaa7dfc1b9056d3ef60e081369f7700f4024830e9f73012425e82f29f6f02d4058801e85a30ae41684fb58542168408a82669f67111423e4fb19a86380c0ac8d049f5f0a8c0568ed69f5b045c7d04fab827a058234bc6e30d2d3ea60a085cb0702101a7d3c5d3050d331e1f683e31471253e1f883ed07c6253a481c5270a4a127246fc2a1022a098a3b3c7690ecd1f3e3e7890311c609bc46f490384f609d44f947cf84fa09cc13c89028f371e6c3ca827b0f9d1e6e13e82790f3532f604b8170997332f4663815d02be32e2663ccc702b23302672c4b309b932f66628cbd02b633927d2c49d09ba3c8c78349ff857200ac080868305a1243e4ff890e9f47051404a81689f43119c2d382eb07b93e7e23385971f16169c1ee4f9d838204ca406c7db101a09dc3d74f9b858a13f424e4f99892a005c0f04f9788c60704324847c85130a7c1444f95807a0192543c1c108f927fe543827704da27fa543ca1704e22a1a7c9c8d912ee09c44c6490f921e23cc13589269f23005c0324f8f9f0e3e2a7c6c01500c93e2e01e81e09f13119423383a29f0f12ec25b862c9f0b082c1434255839a09527c1c1b5025d2af64e38abd051a2b827c0cad3136e0a3455b4f078c8e3c1a1d3c2c7074d3dfe289849c8ce31d2c39686709efb12cc0ee42b5853a06fc15a4ec7813e0a6428f863f06ce3c542a686b99d8e1ae27bdc09f04590a2e14f828a9ef30a7c2e9828a9eef06dc04b80e2846f0a8c11b4f75853a06e41584f7389421342102c1cb00d208127b8c2331edf14cc297849c87f30f341fc42cd85720b32104c1cb00d20822240c3770ca612027b6c313061e0d2c1794f6b89420b427b4cec50ce932ee65d8ccf018233fa65dc0c3018a32ea7b3cd39024e333a7b2c61b0c2216ea7b1cb1f165610945914f618c6617aa7afc11707b5199e15e84eb0cce1cfa759c02905a51cfe0e5806d04110b4e25182d28ddb128c27382b9039601a401482090d620b4a35ac72d0dd91aa60c0868d831604da341c6ef0bbf1b5434645bd8922124c2ef4597897a3aca086c367036218fc22d851f0536027c13f872f0e661df43af86990d721dec341875d1eb608b406680cf0a96153410084a9005e01a401084e7093e082435b86b50e5a1d94332873f0d52004424781d5021a165c0bf860f027616f41454f5d8cae071c15b4f5b8a3e0a6c122809f04553d663b987750eb53d5e05680e29eab192c15b4f538c6e0aaa7a8c45b0c7e0d9c2384f4f83860ada7a6c2b909460b3a7a5c0e70d113d2679186450c593d1e161846908ce0bca7a1c6571e853d1603682068d8b0834107833281cf1db436240e181ce06140704883847e09244414f4388c6071c2404139893a15e428b4135826a060c09c4f41804a0b3c02b8f3f8cda1b9a79ec3e107d224b2785c2951e153cee01282ce9e730b0c02180b905e53cde75c82669e6b01d41974f33829205141974f3186ce0d844534f2f8efa1ae2796c7310d271dd43494f2b822e04da794c63f08b614741a08f278a9a3c9676387069e47173c2e6849c9e43070c05680e49e3f01d41984f1d89f20cb42ea849c9e37174422185fc9e3304fc2044f178a3e08fc2a64f158a3e0744116435988d202e41ac4f1380ea0cca1cbc5d5072e106a788c0ad01c13c3e22d81b31e1611c4786c6df0e6b1cdc39a4f0b83660aba0bec29903a2147c116817d04bd3c2614f85db1e0f14943164f0588c6111c23e4f0388ca0a7c2ee862c82e7070c06e417182e206040b94f0184ee09c453e4eff895600dc1714efd837a04da77dc14b003d19b63b7866c9df314ac2b14ef781b2026277ac1c50cae3bce1bc8ed29de319743724eef89ca1422776c4e70a113bae0da81329dd30b3c2868ee58dd21d463b287508d633b943584ee78b56048413346fb8df63b963b686e49dc715542a7862c9dc316ac09083da8d171d5c3454edf8df61db433a4edd8b6e16e43164edb82b6024276cc5290ac53b5e29582369dab174420d4ed388c612022b3c2c51da5143e02281e08a17143c242850a8ac3158430a85669da713f403f83309da3176c14343598a6a0d62767c2a304693b36234853506b93b2e23483589d93183c2a6877b1d8f1df43ac46f18eda1bea32ec65d0de1001e00380010952074a762c76d0d611bf637986fc9d87045c0ce471789ce13946e646638cc61c5a3a3c4a705c1197e32f87468de7197c3794667863e199c35b47038c661532353c76f0d4d08c615182308ccf199c38146a58eda1a92363c6c70eca1ad2760c0d11d7f1ccc75ec75f0d053aee08d811f003d3ae608e8119003d3ade0898111003d0ade14e82b69d6b027c12080ce9d6701240f047718d9e1df43b842ad852a0ab2758c3ef07da0f844a94eaf8a8a150c7384ead8306062c0b74eab926e2c941f48b189d1705140a483329c9306140c6816e9c0f381c2a1853f1c09381e70385451d15378e6f18de50a8a39226f1c5430a7e378a754c041008a06726bac3b1077235d2753c2b9077a0b32752c1b30555) (q (ReplayFast.packedGroup 6 0x392779c1c50c923bca847c1c50901423636a813f0b8605fc1e884069ff706cc7fd508b838a1924769508985d20d6a843c7250e6142168028f0aa1070ab40b186950dbd420605080cc9ea714740508f5288931924224507f8ca63b4a83ec31506b141660c28ed2a0ab416410582b70302061482a507b8c3a4092800c6492001413e09e904ea0f3050c0a2801ea0ef045c1ee504f8522413a7aac1c31ea91c263928708a0eb050c0b6507385ae0d02838c6130c3617f23aac50d0cfa1d52837c5a30c5941b62eb8288a0d706e4834c655056d08ae291822aa0cf185411b50658052023a831c501044541862e8843d0bf9417e04f851f1ea541761498637055940de0d1905b052240da82dc4330c6a11c282cc20b0c221854145818d2049415e399875d1d7a1cbc797824b013e147c78b877f03de033a086c2450219415681290538c3a0a2a828c13d209f1714141447f8ca611fa761c4671d85413632a8564a0970ab42f690498eae1b62823c08f09a2197c33b474f8cbe1d3a822cf2f0cfd410e75c8268a0830e6476a503f814e0d0281ec35f08f140ee2ee841ea073024c00f50378b8a10cc31a87310eae17aa81ac1bd01b940ce1b3824d1ff540c608a82669fef14747fb502f8482027c816c2ad200a0332814c5d7205140ae05580e4a053052c1455027815a40961058ecea04717b434bc6970ef1408605780e49f8f06147e3501f822a09a280ec03d03bd3ece7d98470a03712cc0ef44498376112423f501983763b4a80bc1490839405628e833ea02704fc21690118b861022807c1530bba1072806c0f902c1402e172835b201318841ee50078c820ab2802c6850dbd400e0568ecea00311247f74fff8c860ab27fec0ad1fc93fee32182ad1e1b3c342384ff9822a04ca7fbc0a1067d3fd63ae854c8ec71b843b14ff3838a11f27f8c379038a3b4a7f7c1bb08f93fb628e854c9fd711c47f4c7350ec13f9e383867e9fcb14ac7674fe38a6a3b3a7f0c52304593f7e0678f450a993f7633186ea9fb7170c2034fc7832604da7d9c5ed0eae1cc27d4cf511f0b3afc0674f7b807200ec0ce46a18cca1a827b8c4b109b93b061b38ec11ea13dae0bf87409ea703342a58f458d0e1d8a7a0c01300c93cee294855c9e6f0b941ee4f298b861d7a78ec0a1019d3c661bd85609e2b14ac1194f0f8da61ce2086c29f02193c1e1508f369dd30ae47744edb85463dc2763c2b91e8105f611f817c9d6b092c7634ea7804e3b6a752c23f1e29243e14a8f0e91070d84794480d853e3f1a3cdc4631f651e1622e8fa88f0700947b545cf8b9e3c1a333c06d0ccd1e063cd880c8eff0a6c7bd477d85463e123bac7cf121d1dce12588828edf0a547a942d385720b4a3b6c2b91e751d962758f448d8b0b14362475f88ba3c623a3c2bb0e8d1cde1628f1c855f0a54157422b853608aa103c1cb040d0c8e15e83228e5b06bc75a447188b611c216ec2bb05b90b8e15d82e284bf0a6412f41d5839207520e9c1c903a508b614d822c863f0af418f4229853608a212bc1cd04ad1ca614a8ea485570a5415542a9852a0aa2167c2b9059d1b8e0158ea685970ae4165438b857e0e2a16fc2bb05bd0b8615d82e0870f0afc1c3438f857e0e3a1c4c2bf0711102622e8408867f118419f440588ba101234ec6e30d391b8637186e08da71b8c36946bf8dc61afa343c6e30d0d05fe39b817e8d2b1cdc34a470d8e6e1c3236ac7370e511a1639b868480231b5400846c38daa1b0a33ec6d50cf919ce36a86728d931b5436446658e5a1992388c72d0e2119ee396867a8ebb1d7c3ae470b8ebe1c2a35ec75f0d791abe3af86ae8eaf1dd43b947258eea1c9239ec77d0e7919a63be86688e471df439147078efa1c1a367c77d0d9d1b2e3be86ca8e571d5c395471f8eae1c7a37fc7650dfd1c763b7871c8d831dbc360473b8eda1cea32dc76d0cb51c4e3b687128c1f1e04307477b8f0a183a3a1c77f0c1d1d063c1860e8e7b1dec307448f8e7a123a39dc73b091d1a8e3a1848e8d431d04247417f8d4205fa34fc69f02fd1a76351817e8d331a740bf46698d3205fa008c6690021199633280108cc31984008465b8cb60042141c2970505101e22e8406867b118419e434388c20d0a1a0c46106810c7615e831c86430af4190431b857a0c6a1c6c2bf071935d61de8d749f4f0a7c7d34ed588ca3b52240c46309012a1e2318a869ebf119c7af4f5183623d42785c6431e151cfe275873e9eaf070c7ab4f33858a3cca79ac2c51e693c4e1628f129e0b06ec7824f1f858a3c7a77fc2bb1dfd0e5e23283969daf0a8c76b4ed1853e3b42119c2a3046508e6151823886bb11a41ae42d5858a0b5220bc465082d3f6616082d4866b0b1419a432f858a0cba196c2c506590d5e234835686ab11a41aa435b88d20d6a132c2a104c909a6150826887470b1c1d14287853e0a1a142c29f05090eae16383aa874b0b1c1d243df88ce0f7a1eec46707b90f6e23383da84c70a8413142678542099a179c2c305e50cc6162833086670b1419943a9858e0ea21ebc46707ad0f6623383d885670a7415942b1853a0ac223ec46308f9107e232841e8837119420d441988ca106220ec46508393a2e1628e8a88f7118c23d447988c611e223fc46308fd3ee61618fb89f130b1c7c44fd783723d52770c4671dc13b9e1508ee68ed3) (ReplayFast.packedGroup 6 0x3224657519d82021a2e34586eb059932266448130a337020c8ccc463031206442328169089d2ebe5d78caf22a3119c2328469065e0cb400c8497075531968a886ee975f11942348c651e6a2eba632cc6517c93ace232846909fb01fc27e833499130f3417c8c8898cb31948bd8cb698cb319401380ed057e0e048ca8197031204c41e683b3191203f434582f90dd63acc63c4c6582b23192468c6eb0dc50e061c085e111a2118c232844d08a60eb40ab83c7078631e45f28caf00561b8c076919087030e048ca8463127216142524381a32a1194498892d0702461a8cbc361126902961a0860108e1028e05180a50cb54616126918492bb41242f44957884a24e2468ccb308c611948cb88d111a7234c4ae89550866255a4aec427085a2572468c46308ca162c2c08f89195e0ebc4a28947084e23428cbc189032205b28cac467232a24ba115c0a7045546560cb81890265464e2338b069fd33fa423851918d0603f238ec3f70e3a1b9a8c7c4671156119c234918d06c62bea8c6c46308ce2c528c5c36115f546261db9187a2fa32ba8c2c6410a3a06bc1b28ff59fea0aba8c1c63f06ce3d447f4cfe90a993fd67fa86dca30341242f5517f8bf611328bec5731f1145ee232846922f313c419651778bba054c145517585260a44488517389060b42825c6370b86412a8a3c4e50946451a874c36f06b5234e46990e911a945c632685baa2df42542674c358b6607b426848c183ea30d245ec8bd118145b601b81d2a28b01ac8a2516b891a0e3233cc68b0cf145a6310855ca2cf0e2c00582e2a2cb0dfc210841707fe2c228b1c4f10661458649683f31615457e24881dea2bb13f4199515b80d6022a8acc44d0292115a8abc4e522ab14fc284431f80d6139418f5153894e13428a8c5df020143ae2d590eaa29f0bcc01f8312a10708440a782848ed7069484146c98dc21daa351c2570d921a8a8a6c63d055d452e24b858c9e97261c53e828d14f10956075802b02023d2c12a4bf387662fca8a4c0190131451e1688ee50a1145161ff8320a28701ac18f5141894e133a893c7530cf6313a45bc56501c6151406188b68dfb1bf418f46b78d6e19ec88c4a4d8ae60e9a101ca4d05420a8c7be8203149a4444893830e8d631ac4167513f8922145a89ec58d2277125c28b4a9784d62a5a89cc4f11e3d44de2fd858c9d5700c402d4c4f80d2022a623c4fd00fe086261ac541099d2f06273873a922b129458a90e5125d2316252892f07e62c5237cc0c3115d12961e58eab07ce0fac4994203949a449c0ca829f0c320a8431282a3053a3f648888c4f06020f7489881db03ba00b40098491094a16ec10c8775181e30d46238b79078a231415d82e30df22f040e5829f0546008c07581270022245410188faa26b03ac080448b85c6122c1c551338cc61bda898c195030e04c2627d12705420a8c7be8310918b311c1e68c4e917b0fac1f988bc9183230442c83e9118944be15082a31ef944b602d866f8cde1a2c080512b824e016a894c1270201449e15082a3097a01240f15125865a0cbc248801303c5448e1d68fd8a243004c04c511f8256016a88ec4a705b92fee2058f1297ef01ac0474bf3825204025f7c54114292fae2b9858c97630f1c7ec4b9989e2145a5b9caf304ea2a12526cbf717322fec10d8beb17de088414f86290c320a8c14e82a717e60a045268a01047a08fc0f8889315522dcc06c856297332fec5fb8bef17622e640ca8187031e0a8414e8159054e05a44b5898504e204cc466511b893e1504284511980d2023a104c4e70411445e253803105c5445630c86250b75444e2b680ef0715444615082a3221f00f40ed50c38a3e430a83fc37320fd443614b85c50e79442e32081af049a40b23bdc6e10ef517b62e285eca14b007c7db90a4a213184c1ee51078c2a3b4a882ced3030a3b2a881c65b0d120402855c4c10a8242ac18751018c2618842af50ff837e0ac287ec0a90156007a87dc44721f3193c7f75005a00a0aba87bc635084a11c2177c2ef09b20c22840c1b106c6420287ac599021e097a854c651056d414609e829120a1408e1489022a0a342a482850f39d760f72878c59504bd43be0e182b0a1db0f0c20f4b4387d60fc45a14fed89963fb2875c12107bd43a621288daa1cf050c0b450e587e63aaa871c0f301e20672870c39107ad437e49c8433119d4376592893307e22c2a86dc14702d143660dd844708f5422605b85292111435e2eb85db093943561b08b02a1a714d405c835a9fff06cc7ff50d191622c941b38b28a19f06bc7ad86411e5e1b5c15750a9a152058a866cebf01993d4e31f81b11ea5432e05a81d7046d43261c883daa16714d485950c78cae11f2862c5c30bd9430e122854aa1832c9421989b6a17f046413150bd8e161cca85dc3e915d142e609083dc9f6718d47d950b79f6e08da85ac2c7058a1062859c0b9046d42c60a3816ca15f1a7438750ad829a0672855c04d019d3f9e7f380cea1531a543685023827a171481181628d2f1a5c2f550a7849601547c250a5841a3b3a851c1171e6d428614b8669020e099a84fc18d083942761c88ee08cef1bcc33b4fe381723f8a84dc08b213319f437750978cca1ada84ac65f0dcd3926724816f212a037a23fc1bb08fd425602f9078a127176c109828a9ef73dec0325091831a))) (q (q (ReplayFast.packedGroup 6 0x15ac2e3840306fa22ac58a8539036213340bf85b10e8125363d28bfd128a3004051846708ca27045cd894d180e0ee48be8c05079a0ffc5a049c18146130423384010a4227048be8c0493830f34583494d8f4a2ff425080a305ae130418783091766118c232846901b20df4227853902ae0734290802b05a21bbc37385df0cbe13346578bd101fa03b460247a58f4a2ec460347a59fb2251460080a30f4a2dd4051819708ce062423284c1039a04c409383c5180a0f341ff894c928b13044a2917b1812127c5d88eb317da45ec60484e718b22e6c0348401004e27045fe4945898231645cd8401180e3acc5f68521128a2ff4250802b05a231643778b9b0cfa056c88c4945980e065c2318189032231645cd816b02b6234c601830316ea04c449dc127119d234e23689b28f4b118c23483031936300a376c20b1ef114861d99123075a45f41de8c70867f0dfc31381970322188c01e826701ea3e6485281da8147028c2508bd91fb2028c2508bd9098207343768b81032e119c0c48469078e04c45e28127078e0f42051c33f01461bb45c084c1039a065c233818908d20f1c09881270a423ee464283d188c606240c8846507a114863768b8109820734051833f024e06240cb8131078e118c0c88465180e0f462c5816d11a50cfe5ec80a3075a1bb45c084c1039a2ed409389fe81473f6405184c10dda0c3a051c4c1039a2f045ee8b97057e1bb45c08bb31fb22f643c186e50dde177c15f8bb51702008c5b5819708c6119c0c4845908ca11a409881271286251c49d89450f4a03f41c183d101461cec189813f034e0c5c290835f067d2f76233846518c92f66233846918d12ed60758bb497830eb41d98bc08ddb2f645ff803d032e185c0c486230dda0adc1338c61184e076c315819b0c2e13040f982a7046a08746468fc917dd2f6623384691f720bf46018bd90a8a2fc25ecc46908ce3ee417c8bfd098207341de84a100560b44373865f176613342d986ec97ab099c11a4bcd80e63bda5e3c0ed17e52ed6233846917692f068be8b9696d7119c2348b6b1f722da25dfc4c103992ece2608bb303992ed661c8fb917e92ece0cb81890266129c25486ed0252188c26086170b7616cc2318467094a254a5cbc46708d230147dc8c829703119c2348b811f722dd2376c46708d2312c7dc8bf88d47072c1138764839b0e043768b9704422fa45d88bcd09422f445ee8bb308ca11a479a8bd509ca0afc5e38bbf039a15b407786a30502086c5da4b9788022e5a5ddc1b11d8122de0e5849f17811bb65f086ed17d20e04313861f0c2e118c23285fd1776157c2a08f628ddb10041108b96880310048bd84011d662ed41c08be9093e1bb45e88bdd17b23f645e68029076222dc1684bd99d662ed42738069093e0f1c8b28bcc97a30f0c8be46ed97d210047598bb517a22f748be8bbf075a0f145e686ed05022f1a5e8cbe917c2020c0c4819102d60e04313861708c60dfc8b383c917a215745ec853f08da2c8a5e8c46308ce119417a8bd1079a2c4c58a8427135d459e5f484011d662ed42738381093e3f645e680291dd217945e351658052270677485e1138122de2738069005222da857c6ef16cf19f462742e186720b824e0c46308ca113422983ad02ae0b4484c808e916f118c23286ef0dd219f43a8808f0a1a055c2f084508a0f4264167440193822f54283840117b20ce45ec80830702189c0cd8617031211a445b8bba8803020c8cc8bb1179a00a41c084a1059e1b9432e82d700d62ecc5b3846308ce11642328469215e16b42d785b107862f741e68b1305c62bec58a8c3f080610040198035067624bc187874100c605fc0d888aaa15f2f34014838109420b3c373865f0dde19f45d9846308d2133429c8b7186fa02ec04545078106066c0cb846303122f442838bcd05f22dc417a813117b2037c0608851231e0fa445645079382466c1c08bd5005212844e083ad05a245942f085070bf62fa2283c6e90ea2128427290af0a0d45964e0808308c606240c88465226b05a422950af8a822eea5d9c46708d212a42538bb31f722f4219fd0af067d4396246848922cd31a65fe8fb918d12f166038fb9190927065e289c09f27119c2348fb9180e0bf40178b8e9f1345f41d88caa996f118c232842b196d27068be8083031206442328be117aa05ac5ee83ff1f120ebc4e04f8997aa2f848be8bdd07fe187c8b2846308ca32de2188b1c978b020c1c0818903222f840b58589032e06243118bc7178a099c0af81330b663e4a62cc46508d23cd25f2c68902050e061c08be502523162659c46d162932be231846716870fcc5a14c8987de2cba170c03709560b8263cc3f3166d30fe091846308ce30fa632c3a51f1200542498f46914f030445346618cc21bfc18f4c3fa1ca2c52169c6fb05a50e066448cb30702467c63c8c3f17ca00ac1df80eb18ca0b4a644cbe5233e31e40158caf0dde177c64483ad226a30fa657cc89075a0e048cf8c7909460b2a644c381233e31e48ca846308ca113c0ab8be5005646248be82d3161232bc37783850bbe03f25d7c3c522f90e061c09195032e06245d78cb7191231e265bcbaf075a2f940158c3f01d6467264dc46d06722bfa5d7d187196e2ebc64d846522fe32cc1ff83af161145fe231846522fd467e1c09195032e06247ec8c89878a) (ReplayFast.packedGroup 6 0x12025d4c46b1751417e1f48a3ca0bb060420d4a9b84f609b454d505b82360ea2819c3f311c540be20e8417029a0e9a786c6431e1a1ca2816c6cd04bd2d161f48b449bb302448a04bb39766150c6d982271bb13f460a9814b07513e6609082689f1f12ac8b64f6383063b4a3b7c1a505261dba7a9c7250db13cfe1bc81c5220d3ce61af8ed29def3ee479c82309dd300041674b5996c2257c1f48b589d83018c3ba487390fa21cc758c36110f5366e7578e6d0a8239aa670c27d1249332e6cd8ce103d2332a6cdc1f503ce366a752c8f1142a09b44fe4b5199422d42724c8f114660fbc51f4dd5872a007a6b9cca112be2d441f78b609967249c57783ef15c132be02481de90af0fcc42b484d909a0fcc4454ca1994225641f6894899430fcc1f88b4a9937326c2a285431af1326e6b985411ae1325630a86210b751b0617e83dc8d6716540848f6a849f093c36086b299231b3487a4c8d83823b4a641c36d1da5171e2e3832098e3064c06e40918ce20162046c09100060232634c02500b23cfc3b64c65815a08c2630c7330eba151a117c22f0a6d316e0c0818d01b9314e0db81689897122488d40078952133c3a2874b0d4a1ad400382ce988b45bc1674c3f805230ee2728c069873050c07a4c29848a417a613c1af2059302624d8f06980f128c7744b978b462e5a602c029059d300e24f91549183127c4604c0186ca3d4a5ffc1af205d2ff68888f8e97f312b44e0493b929e24ea3d2c1b10f492fd62508fd097e7127c8ab4bf1849a433a5f7c1b120652fb614d8ea497d314a48744bdd834a41725ecc1a720b52f560e08f2a97a319243cd478385721e0a3b2c1cb0ec92f06139859502f91ca63218728977f0dbc8444bb58c960ad25d9cdd5044e36ba5d7c181031a038a5d4ca1b06c628825cec06909ce081a5cdc40b06652e5e24d8ebb003e0bb41ee4b8b836e39225c2c5ab21712e0625684af0c592da62208b6896eb082c8bb4b7180e601bc7674b6b88e242f41a04b6987222d025abc01901b6059c04c4b418292106a599c1bb08f52706276849c8087010c0ce433d81420d8c19e4343814e148c1a141d38952074a4a6c469015e06723d4c7a9093925160d281af03562122462c5ad118924ee758895b1d620f945ab490f8a5a1272469c61d1d951e96122809f06ce43347a8462b8c86243a311c0a106ca14741a045b1838e431a290c07d08220cca200c46521590ffe32882b487a30ce458040a387fe26c2006c00d175e0f440518bb11955028e1e880a3001a13041e68bb1231a07340cb8467031216c4233846915f6189c30b8ca506720d8464c8b1722f615721e8c0a307a2118c23381890322108420083cd02d6148458a846708ca109c589452188ce26ba200c42107a200345d78189032213045d4840102d6056c0cb81890a4204c449d8b8a8a43118c18188d319410f460068baf0146118c23484c118b22ec41e88623192a14841818c9b19411486260800d175e028c5d883d10c4614840e68fd9032e118c0c4846502622e2c0938931094a24cc2c289568a4307340cb8467031218ac0988521171518ae18187a51941188e5d78bb107a2073462c846708ca0f3431583030f4a188c64847a588c6119c659462b832e119c0c481310c5614845c2462b88ce1194311c3ff16250f460e68c59032e119c0c48cab19320f341e885b1860604c45c78521824e24ba1e8c46708d2329419c8afa867f0f34889400d89820734006833f0a4212844ff80e907a203b40758c3a87eb28bc1f38a3087a3119c23280898ae60eaa006c00d07a20cfc29080a3094200ac16886ef0cfa0b5c26083f517a2188c05d83090b6203648a88c31173a30a40ad806b0111188e0918f948b630cfc2908467094200ac16886e70cbe2ecc23185b1099a0fcc1f5837b16a916c61e8800d0252150462d821d007a18ac0cd81970c462f521fac0a302520fd41e68c5287eb048c00683d1067e148405184a100560b44375871f05ae118c23384c10b620fd418487a516aa0dec7ca47a588c6119c2658a388b63128401582d10dce197c5d9919309820fcc266853907920b5c18485b101b2118c0c4819108ca30fc2c291348b63118c234837c8ad7092c06743d181460b5c260830e867f028c16b84c1061e2efc0cb8189067e31c45e8917d18ea04cc622812907a10cfe19f800c88072ccc5a5836311750cee1ff916b2289003605182d708ce1194260894518021e945fe830f094225341d6800d17ea270416886ef0bbe19f40e68bd10ae6301c1d580eb002a0cec5cd806b02b6022407e80bb00690cee232800d08ce2fd44a683ad01461e945fe84a1098207342b983ab002a03ac16b8309061e03644ff803582460192006c94d075a1e945fe84a101462ecc60283cd001a1c5433186f30dd60b8c019c00105a100360518c05079a25341d684c1128a30040068b9b080203b41c583890ad6171c20180a3128a30045d987a517fa12842608401004e0b3c372865d05ba0cec1718033006a1b9c32f86ef0cfa01ac16b830916d2118c2348b7108c6119c58a8bb308b214e41bd84cd115616c40d88f6a938300ac0e6400d81460b5c26087a506120c3c06c83cd129a0eb45fe84a1128a30045b482bb1766118c233845908d20b2c37286e70cba1bc432f82e305ba43940068009006a00cc19d873b0642)) (q (ReplayFast.packedGroup 6 0x3f642fd85810a2a161c8b5805f00c63d5430e862717fa12dc8f289c123320b0c3c08309100a0d7c06c817111aa1e54907824916b1483e30a8ff10a2a1404031851923ba2d62857c029215e0b3a906cb2307e624d25a6c277126d2d0e06c8560929f253c5a649439686250a905c6ad0db5481e903896ca4132b4455a828d1369481e501828d1415481627a832ca407290451c83eb11dd48065c28914929325245a551ff8476299a8fec03d23c947ee30e862107be47e60c5841a82ab01f420a8154a3e327744b2828d13bd46f60a7828a8f2b47c43ca45378a6e288a097d1bd025d47de1bd80e092b709e44ad49f984de27e279fc1a523b904be79f812e95330de40704a83950609ac13c8a9894a30a345284feb815a0372559c28d15653db625b81dc968b0fa458b47638ec6477a542c3e915cd2526542894912a30f844a84a8587de2d1252dca8504e22492206ca5b04760924539434b8c7e3fac2a5412f86961034097434b881a0d2c2c5858722d62b0486a8fd91eda47ce27b82228697103463880e10b0e13b431091f3069647d28f9c40d18e2161c8f9821d0c4231942cb91f587ba24528f9c62104cd47c63ed83f30fb147be1e08fd893d727ac509505f91e2238c12188dc93fb27cc4ed824313f92d865b088f307ce23aa5b0c3f320bd04be0de80dd015202b45b0812ea3bb47748ef51ed87ca28e2630c63f18c211c2117c4b7045d47ae6678df503de36028f4c8e5141609b44fa4b47944a282c13789f48a6f28841b08a1a869712d41a585368ec71d8c5a35007a3ba401a541caef04e62a0a8f3ca1313f609bc52051dd8ec647728e9cb0d16160d8457c440d881a46f61bd89d32391446e4728a2504f6282a206c58b0b0e3f648b5840d043631945b0831306f204d48de8914881b185430e911b0bfa161c8b5858b1fb2025c206511b8b0e45ac2c58fd909da087c88d8c651ed9446e2c3916b0b0212dc56089c09edb0c4c187837123a5103625b86151fe22b041898fbb1eda035406d81e123ca10348cc911b089d479625b81dea3c714fc6b951b5847e23da52dcaed047e296a8d6ca07051a25d24f5ca3f048627aa7f4c63f1fd11d5601487549b0f00c40178d868eab139c03487550115235646a91ac994316044874b6196c20dc465051a1884e2c22659c58b089d247e65991a1123d46b68da91aca3c326cc4d683ef119d103631486271dc2048420651df8c820aba48fc91f12454776320854a923f0fb448f4b478c8215224a7cb4707d2252a4a3cb43129e250e4a18946a3b7060c0c980de95830b0c160830e93a70b0c160830a91ab46d40d581a511a9264e4e9828f0526264a4e9cac1051a274a8ecc20b1f4d475e2e1813f085a101a86ac5811edd3c3e5ec8f0f209d2dce8648452958b05345b949d9a1aa2ca24cbc9d9051e0a4c4cb49d993b20a345624c838382320a8b2d15122c9473e42f88a4a367062c0c980811d6d428627a834706590866314862709ee08648d9807703393fbe21f8fee99bf343c05f8cdea01b42843974893886a403242fd1cf10be0a4444947718ee2413a8eac18308f9474e25a853695e318f457851d186ee11e2811c5012045467e8cf8ad4a39f0a3c149885ca39b13b428b49a1884a26828e5c3f30f0d47262c08902a38f150c81151c585ca2e128e1c61d0c42468e8d1828894e30d9c568489d8c6a2daa444ca71113a2222538ca71048a09045734a7194b20934538489d913a090c45f51678c42459c4874a6f87e629ba45ec12311794706174804aa1cb187431090e495e318c457851bf9aaa15146a751b380f646ca751c5431d4546e631e82aa99430b0c8dc4aa793462a9c1488af096a3109c5664aeb851e263a53ad0c1165929b65a88a7515d60fbc5364b5196a2328453a83ef15d546f631486270c42024c06a80db1d7643cc0ce83db05da03cc81c4b5996b246fc8de8958a37f0fcc1f58b54a37b0f9c4a851bb896a0bca743ce870a823a125b9cb73083d46e61628b61236f02bc1ab4b73883a0e6422b4a9b95362dca1e8c54307a146d60d981a7035a23328d9c4f7043146c60db809701b931c60c18c70815702ac08e804a95d72bac4af4a6d95c2090c53651af95ea26941488aa895d7249c1218900935326a42138aeaa1e7455c879518d830646328d6c9230342268a8d5c22101c13db67b684b5061d46a65688acf06c22b1a8d3c42d163946962518c68a2df029c5b54b61892a45ba53acb6115de090c53a488ba34a222a5d4cba910e104be75b812ea34b0f9c4444fc59f8a064c77e494387ce250a47dc3e711f542460c09090a347062c1334dd5858e37528d0c3f3234146260c191888ee31dc42f64a6f87d629ba8d0c3f115b9467e2168acca3370f9c5085199a33243ac1618f6ea3330b1c7b7514fa29e0c228cac1830901464e0c183daa31f099c132811d03bd46360c980e4a313064c071439387260f6a8c3c3d722ff0f14187516f893214da8b6c43b08f91d0e3928742a2d712b426e516785ca4512487c531121d459624e9157858e0b0c1eb5155830640228a8c3931ebd45161c983d6a26b127488dc3931dc144660e08480a20f069c42f50e986f6018c070505b87ba416c1eb4a4394860fcc52450e5883e062c1ef50cf87e62892863c3f314d142f61bb8560a173110c80b50ad915a0fcc4285089838e) (ReplayFast.packedGroup 6 0x2a942be9177121e084c2cd8f0291a72d4c4a98ae9139e10f45ae841385261a5a1a9c35f11a606140c9835308263b4c22e845b16be25562cf8f3688270d4c4698193030a117422d841307e204cc4aa48939fb20c22209c8d3030a3ce21a9c8d306a6104c449835f07a60d5419285a7255d4ade15786c98d9216d295ac2c506be4a7a449c35306be234c209929b07a7186c1e9929c882706640c9845906be18b417283df08260d521a9c8d3032618841a983dc8d2f10d434b889285e314c4178835a91a70d7c46992b5256e15cc95cc2e525354ade31083ad05ca416a95ac35f25654a06162928091a70d7c46992b385ca0d6a958d2450ae615bc0ca83daa55f0b142b9849c91a70d7c46985730c42455c48748d38c424a6c1ed834d11a54ab621d90c9030611ea955c35f246f18543099236a553124c178929ea54f117c58d52a588be2c1a0a8c151029a007a951c46108b62bfa950c3911c6e43841ec861b0b4e062c75d849d0656107a94fc90f06aa0d6c192819324a61272469c18b0326234c20f529d831a0d3c20f529b87b20f5c0c9862106b5464e082859f23254a6623092989627117422f8b12a477192491d529988ba2bf294bc35506ae188494ac19307bd4a4e0c6841ea523117c947c45b1629427e1aa83570c3a427a81dc1532075439687283548bab17542ec849ca51b02bc1ad528ba2660b7a944c621069a0f7a943c4af0b461272942c0750131000e230845d00054a0e27784f1082d4a06278849ca4ff00a493686fb059d0c8e230845d00da13ac191527d887e2cca93dc2e50615000e37a865d0dfe1b9418e8003059d49b6230845d24d93f767ee82d0a4f301d400f52778cba0b7a93ac45f08b6049c1d983f724d249ce389871aa4e344cc934431b88c21174272831aa23b118422f911ca4df1c7c1fb526d80d60c72935c02b076e0b347ee926988ba117c0768388a4cf167c7af526580620b7a931c64b05653bf614082270409017602e8efca4c31394190525f88660a4c5f74a878c9e2a1a92ec63f08e13c360d98f0ca4b70a842d0862ca4b3073c11b52578a2212728aec07f22b949560e0847a9d53135424e41e39d52078a929c5a707b9494605a81e0a49f078476b45778ace492c19845758aee15d4316524d8b4618b42bb83dea49702c4767524989660782923c1a103462142922c5710ade18b27f0c28901ea17742eb83a2814f029c7f052438a4607443bf459b8b3a166c24e52418ca23efa2a5c51d06ca152a918c1af246148fe0d780a10c8214741b28fdea47b195c15b523b888a11e291cc59f246f0b9479b819306b548d626d9170a46706bc02a824724634014067522f849a477a916c3730a52194c2b2522b9406092455a45cd8ba2173430d858520b60bac79152298a2a3f22913c32706b92fb617290d28d73132c31c809f1e2e1ae45f652258a3a02847ef5223878a3f62910c59f07b9487e327836d08f127b643589ed10fa090450a521d897218b2435d21d049a090c435521d93be0914437521b8c9e11f290cc01f1f6e00f411b5217942e21fc1268a44a42b06bc803408981120f22909c1af0559484680280cca41f15cc1d151e389964612885c365221538a67148e0f076e3512713ce0d1c4e0edc6a151e1830a063404b8168865b13e419651bd8c3a18442af519989ae3c8a8acce071bfd454630e86110ac5451626a8f22801b00341c0511b838204163278ed281ff041400280fe9bb300c42a0849f03ea376285cc96512ea090c4b550ab83e607a46ca4ad9851e25a2553d15918a6115a528c15b02be34ea4f5c249047629444f54aa184ee09ac485499b93362a841488ad8940325ac50c8291140127ae4ca89d7851e275a4c9c993154d103620689eaa11b07940f98da0a07f07940f98dae9f4b27bc1218a169f3312846024e6189463012108c21123792bc631d8af08727168c1c94e578b4a099a71bc5a322891e6e0e0879a9b8f148c81f4d578c9e3fc2657c5a5206132862e890b8987f168c8a84b478b563e62548c4bd195d252e29f90aa928711748464781968e250c3c08ad2928709ac13c8a908f0309cc53e47558056451a097c12f096f162c7ec422f84ee09e44a5412f8c2a3fc4097858700c618844a185e1096e04bc3aa80d91eaa018c2c386151fe20dec1b882230ace188427b822f04ca1dd43c0858b21aa29b24e0c249048627823c0cdf71bd233fc61f8dec8eab04bc2c380631eaa18843aa87750f0243548fe82648eab18547f8812f0b0e018c31486270c4216043aa84ad1f4a250e8ab89148eab12dc4a186150b1616047f8812f0b0e018c2f080bb06120b0c25a91c9093a13dc7688ca11382127c8f187549943398471b8d571b8e395c1de8281155d250e30a858b0b023fc4097858700c618a431386210126328418490f3095a3e9449d89431061328630e8615096e162c7f885fd012e113c09780d701a6017c31482c3194240e48dd811b0801370e9068b28969b446c6e18b4d15a5370e13c827d1239270672f84a313811d566878dc30eaa39624e0cd131b8a1d5472f47959dca0b2a25bc6151fe204bc2c58fd90bf614542c3916b00c63d5431084b70f2a0c2406c821d04ca3f4c3ba89c114db35cc48f8a6d049227ac1f9905e938305c46f98de71a7205748f047958b020b0c25a89c0896f18547f8812f0b16)))) (q (q (q (ReplayFast.packedGroup 6 0x196c61b8c230c2e0e0460a829f0546317414089dc8cf302fc04546178436185c32d8c5d053e061c0c782a3053a05a48f8465b9846080c0f28c408c2f308c10182a1053a185c11d862783a229f230fc02702b2023a30bcc5d04362e7c6118187031e0a745e4816918820564153896a88d30a4454f43d18952133a1c0c203044e30520e6c1ab035e21520cdc26b03a23602098ca5119d605746804037935a2c442198b0a801b00dc0e68381001a0d7c313819b0c2e06240c88c310aca1514098822101c62eac0b58c63018605644334131801a00dc1c08c310a8a189c30b835f0aca187c0cd8189032204c410d8ecf18c617f414582b702da46bc4f591ac8263003401b838118621514313861706be15940cd81891756038c37c4037826232d401b8c75001a2a4c1108c311756030c0148a95039742641664131806e31d400684a302622eac618854303961ba43a8821b1dda306a0e5c03718ea128c54982ca8263020c280800d06be189c0cd8617031204c201bc00d06be189c0cd8617031200dc62c917b175632d4098cc3101c6158c0618543115d00de64c8037196a0bdc642800d06be189c30b84691862158c1e8403784420bdc642800d06720d7c0cd818908d22eac0718305114e2e3a006cca5026231d433c83810942073401582cf0dd21d44377867d0dca2aec64c800d1756086c60d806d039500360988c750cf20e0425081cd00560b3c37286ef0cfa1ba43a88abb193201ac006813118ea19e40e6802b100e0ae40e4865b1f2600dc64241cb826231d433c81cd0056201c15c81cb0cb63e4c642803700192aee762813118ea19e40e6802b070212847598c5922f6306c5d58cb5173a313c7768245186125760e580690cb519e60988c7517c219e41d683b722fa32aa33ccc5517c2201c6188679060e2e3c4ae81f1024a44b233cc13118ea00941838b8e8cdf19e40804131832e06240c8830306022e3c0e68131024e19bc5d5816b119e05646314aa5817e3762337c301039a0c0c5c781271fb20eb4313861708c611a4337837d0442157a337c023100e257405d866f00ad2a560458c4f00d6306c7598c9895270eb47c449bba1361db24aec46708d200bc0188bc491a70f3488b480781d630f234bc149037610fc0b645dd8b3e0f5a22cc57b0939104e15185330c590f4e0db809702dd0d4e481856485e347847bb417b91a611ec23c81810c9e201c2b983c50b1905de0bb82f1253105de1af845924fa234c7a182f10c0e11840bd81770c06117c2ee85710ae6104c56b89bb07a610ec1a944138ade11641af92ad0d2d0f4e59c8b2f086a104c149893d22362cdc65783d304de2a4a34bc56f0ae615c41af845911a63d0c178860708c205ec0bb860307b63d7c0c5841b087e25744d545dd86be117c301817702f6118430382f108b21a5c46985dd07222bea469c649087a11e22eec35f0c0605dc0bd84610c0e0bc422c85dd03823d0c469895d958e2c14495841315f1234e22c81bb05e211844d546978bba06ec0e081811e861a5c403843b0b1a464c5978ad7167224f420989ba900f106c30884788d2f10f476a45dd9da611ec08285f70bb9182e230845b166226fc411845d1676181c0bd81770c06182c4038573093a1a5c2c38b3e900f117c22d8461166a3b8454a880718860ec462846978d2e0a4455d821322ed182e230845b0c1522262cf86510b75201e1388a288c172cf41f88b3088ef045c7c1445988c2116c1788afe882b1754940841c869f197416e42f185e24aac22f834f251d104632686470b190d3e22c82f10cae1924329864f069e117c2088477162e2b2c58d84150bbb10ec2c644158c0e05dc301845f06be4954599892f135e09ec149841512ba46e223bc41105e2193c22f8b1888b30bc41af92371625105630581770c0614fc2a192b688234aac1784351838a11ea1a7c351069e2c4a1e9c5eb209246e21a8c3d305e218442b983510836062c309845f08b60f6c58a43d385e20d7c308857306a20d4e20d818108f50d462c1834f06a24a42156d04905590d461a782f10bee108430a845f06be194c32b843f06a2434c1ad80af11122c6c58b860702ee180c22f89af15960a4c15690491ec10d46178864f08ee195c1a785730936186430a861108b20d7c94e8ecb08220c9c0ce8eb7087e181c22e817b02ee180c22f92a511a60fc422f892e869f0bc42b986150c260d7c172929506b50bc61af8ae906a215cc17882e5252d0bc61af834f05e21774574435186be2ba41a7835308b20d421a9c2c7058a0b0c8724351921e4aa494f85d5093a0c94765819907a618b21a7c2f115d22a941a9845d08b60d7c4038b4885e31174552845b163a2ba41af82f105ca427a178cae908b20bc40cc8351069e491495a42f195d20d7c178861d25650bc61af8ae905e20b1422c8b5d05ca0d6c8fd841516a52d762b9841b0316063c944924496a7175424e832508392ba69488aa5a07a2a94574843b16252ba6552835325492a961af8ed303060614805480787864ae22eec40b25710d4e2ee880706a6117c1af8ed30382273e1f8892e8bbb0d4c948415382a61774144495399620edc63d480786a64a441a9860708ba05ec0bb860308be0d7c6418f4308f240644698b1319060d4c22f843d254e24bc1a9860702f605dc301845f135e1a5c1498291100e) (ReplayFast.packedGroup 6 0x91c52e40ff8206095403182fd007e03fc4ba90ff13d925d64ba86210c2a14bc25a8535237628cc6468a3e94670fb48b28a3292eb0b0c85281111f3a04cc51f818507ce08dc51d88fb9dce165a07fc97501fe095403182fd05fe158454e8e6b11f608846894a9d8ac2048c2508221163e23ec6768a9d1a0d2c7e2508d4f1c6a2a761de8fc291f7030c438485790ae230a12ac8fb04aa040c90648fb84aa0bf417f85ad007e158460a8a9d00ca088410e9189175e14441cd88fb163e0fac1f98ae50476480a58fc5ad163e0f9c901823b12452c7e475823b124123ee53788fb11f90e6e16182eb05ca12742d1839f07b643f400f839b22f202021cfc2c305d6046c1cf4a9d807e0b0c2958a9d0032429254ec2ff05fa14ac2b286130ac20b0c7838597043a08ca1cfc3db073e127253dc8ad07da22a20e5c2c3097a072c2cb4a0787e6212a4eeca2113170fcc4724255807e0954847806484ab040c4ba80ff04aa0bf47a1803f00ca034c7f88615040a08dc4e0475583d23662341ce7103d2367212ac2fd04aa3d0c58690d9247626d449a8ad1165606841f5863d162e1a0c210842d08f22c7c30992ac8d0748ec5958f4315a21dbc36c87570dbe1b5434a82930d0610ec58f813f218a3ca43aa81608d0711ec6888e69038a1be212ac3f1126905d6437826f10d903fe2d9897505fe00fc16181751a9238ec102802b077a04a46c882551c8e1b8c09486e50dde3b142ef80ff02022f1c0ac80e91c8a342400f8dd900e638fc3518dbe84ab0ef40ae86830dc505d64ba82ff02ea359412a825904b6165c6d0425581d60ef409489ff090e0952127c6130c4215920bac2a712ea040c17e82ff007e08140ba80e7049e34ba073c0eb00560ef4094810113fe1a2424384a301ce095412b825b0502442c6d9821f1afd25d608182fd05f20bfc01f89751cbe38f473d8205054e36a40ba824f83ca096c12789f292eb081417c85b3020642ac17e82f905fe00fc1618d4d1316392c4ee821b043a34342b0815912e927767258d951c663704113828113ba0a148418efa93bb281c78a89dc93170be47258e3305fa0bfc01f82c320f2262c10d82851b820a041108561140d262e01f82c320f2314c40381b500c9093e93182b305623dd430886550302262c1448a7b05222a720bac2c304c609940c98eb90c4212e42b78175093a0ca47654205858612f42cb8a911ed208341078eb90397395c24e410385fa0be417f81cb02063a3c2d98e588207072c17e82ff040a13142a085b31cda16b48df8e351c9e0ef401580eb13fe0b441f586e50dde1c4c2ef91130206399c0ae85731cd20f0c89b420583960bf417f8e6b1ae2390c1de812901d627fc243825504b2096c2cb8dae8397150c2a282f905fe072c7578e951af2378c1de812901d627fc243825504b2096c2cb8db28397151417c82ff007e081472f824f00c6072c242c3bd1aa9093e2a2821d0442093c6e28d13044a09d6061802900d2022c33a867d1d8a1bbc1038485059d093e29c806521fe1dcc4f641cb843a08840328dc51a2602ec03480290396022a102c2ff05f2440c2a282fd007e08741108f6904ea08146e88da91a4239ec71e822701860a9c1278efc840b088410242758b5a048c1f9827500ca462413187751e8627ea102ccf3040a442a679cd1b1b96030c0148c4f1aca19f437786e2840b439469a8227040a030c679510b9b42439469751038a8a092c13e823f03ca08741108f691b5208146d04f699522165c7f18ee71f7108168728d351a9233cc1408029189e3da410250e5877a00ac37186ef0bbe040407f80eb02b23422341c68301fd427e29491baa137193c843c59f0b7541be056823686eb02bc29483751d9541262cf83daa08b092c8c1503d834e109c2384fe78e4605e420340a586c602840524fcd8c8e3f222a4c5e71eb215227c9c1150a1d1ade7e680fe84131adc1044f8986e24a3279cc20f1db530d62548c34952b2a547dc4dd987863762781c3330dee457a552c02115491bde8ae8fe3065d103e93786f6869301e41a4832e865b103c1964ed583c23df40208ece9d6700c41e6928b071137662b9840b075133ae6578fb50b1933862d0901e996b09b412191dc995704f41488162914b2294440824d14312296124824b114932961138b9c99332ec40b64c8588ce41ba1eac24d06ca401a0a6c14d073210620bac3d505e503466da8ddb0502379a065c0cb02ea034263ac29902121a72631c93318bb465c4954c598a0a179a62ac18b05111dae31b813f085a1daa628c0a1221531060d7824d187b02847f38622986f16941344c3188e2421c2044c238ca20aca60dc6ad039e07ea60ac65505652f861b18bd89793070c8544bc58caa3d3a5d5c18b02d12e7e12382791e152e3e12581d1013e147c3bf9045019d2d7e2d085ba96bb201400f47a18f42007a5a4c4cb03f92cfe31091fd04d1066e11d819a967b126c2c649c19382282c52a823f15a127064e091ff14452ce65898516966f141c0464b2f84f233824afc95f04ee2bca58dd15d0445273e58d89cf16320f9449b49cf87c6273a58dc92d160e0fac5874b1389221372574d0fd01c52aee24c8516952b3b842cb4a93970a2a445a34a518546194c295862c93d70464453c5a104cd201e83c81688cb7240c2af4617839200bc09291028703)) (q (ReplayFast.packedGroup 6 0xe7c00f90a5041a14d41cd8fb8873f001c548888d1522001c3a686210a6a0e7a200c597152200fc161903902321002435c6450b751d3627684f320051d2e4778a410e930fc4518471791d20fcc51a4401807e12f47a38019015a0a8c17e80d70802438c781835915291c468d78711132a0a4c5614711851a275a37cc249048e22ba081c8990206282a371c925150a2bb210bc2170a5e400a362ca2b06c628fa361c1850c2a3b3a35ac64f20311a8e1f78b548cf7212c471824d11e1142e08d904880f301dc03c84fe854f15e424e42058ca22d7a0e5c1c501c5001e15382fd05fe158407f80070a162912003c2fd05fe158400382a700c600fc2c4820501ce072a153c2ff05fa366c0038063193604a41b590ef040a0a9c07388e28b47485c2d1824b0492228a2d1c8c7048e2bca003c2fd05fe158407f84cf000e485c285c20501cd001e26782fd05fe158401f8065058615f410280e7000e27b40888f6f046e138e0c28132899f00fc26744e1a166159a269c6c506b1133e87f8064873f0e7c7dc446f92e625dc1f988c886d7381c74343699aae0fa420643439476279c1218a1084bb2d84901425393de091443f425187da0f8451e41d59442074e86788e4839701946ab8e48833f12e42cf82f2800f067c0038541039501fe25082ca800f0b0c01f801f033e01fc25080e705fa0bfc0038db10952075412984d10e8a1d2c76286b503a60942129c5b31b3507560cf82fd000e36c4254807f0942039c267874b0d6a0754128c4a1180a34920eac19f01ce0bf40038db1095201fc25084cf0e8a3b14161803f003e074e93c80731d361a8c6eb4007833e01fc25080e70a8a001c0ea84d30e961ad40e941d58b6636720e9c6e31a61001e0cf8545058600fc00f807f0942039c25484cf0e961ad460281d300e6001c1678227005634da0e9c4a10952133c3a586b50dc633d203fc19f05fa0bfc2b080e705f201fc74885451445023611384e703a60024103407f833e039c2a0849f12ca12a426787490ea21d1476282fd05fe158417c803f05ae0b0c00f8067117601fc93c80730e2e02345f981d510d5023674686a31b9d01fe2a0849f0952133c3a487510e8a3b140468d1f194a373c03f8eef1d1902360338541093e12a426787490ea22fcc046807f00ee34742d186f8811b150424f84a9099e1d243a88bf30e9a1b0c3a587110cf61d14352808d180507561138206811b05dc27184e109ce33f460980c30a160da4045836b04a2094c0468343000211bc149870f0e160754370860f04ba1ca24b2c49f05fa0be401f82c31b4a007c4b284d30e921d445f98da300fe35f42738c0292cb16cc6ca486b807e0b0c93c801f00e637320cfc0e705fa0be417f819f10d61584511486b92ca150c4358e9492cb3a3c435c3bd1935067e01f82c3003e22ec17f82fd03960b0c01f801f0ac2039c0cf807700e6168c4f0824510e1168e07181c31381067e2d182ff05fa072c161803f003e15840738bb310d6018c87e88dd20723ddc8c48baf01c602044b2819f0386071418a89df081a19041f983e913de279c172859f13c61614864836113e227a4219813f0b8630c2435c06521fe21aa2d1c1cb058600fc00f80e70b4622ec5308245115122ee7db820d0461168e17f82fd00c623a464d81291b35072e17e82ff0ac2288c073c1cb05fe22ec34182f903960bfc45d8ac50b460bf453180e71cd60b2c37786e90cfa1d4454e40e783ca34bc6d080e71b212a762a18e551aaa3bb454e8dc50436344a562c6830946298a341cdb303ca1a0a45dc1cb05f207a445d849f094236aa45dc1cb03e607a417f82f905fa168c5628d9d14c622ec01582d10dd21d44373865f01fe312c2664ac58a8a15046d84a9d8186056404645a38b46298e53181e503d2397a531d0ab1b51168e2d183bd117734bc0f98d2a8b4707940f4848483970bf417c82ff0396168c10e8221117607940f484851cbd22ee45d8da9077a34ba45dc1f3215633e46bd84a100520b3c84c88ba8b472b140f98754839700fc10e8adf05fa0bfc2d18a9d15ce427c2b286530c9a298c0e58ad294c708ec534823b14c60f9c5324ae7807e087456f8ae68b4700fc10e8adf0b461444573ca9d1381168e1758221043a0bf401f82c3093a168c1cf8ae907362b9a574c03f058643fc03281c315d10e6e8c48baf07352b9e01f806504aa221a56fc2c304663f8c11888a10c4246ec1cf8fb6958b36bc0f28e6a953b43fc44dd0ef00c9221e443823d0476226a443ca57048e221a52ecac508a522ee01480c3189d228624b8f38911b0874801488b85860bac89a47738ee62284446425585860bac61f849c83970b0c4618acf12ea0bac1f9891d00c630fc44c92570207092c56840ff85fa0bfc01f82c30206095403180ff1176158460a91190a22072c44582eb24ae28cc61f89749467091c11d888492eb2b3c1f68ac89117230c123823b1115230e56783e71595072e161852b214a044409981cb117f061411b48bba1fe22844468975048e22fc31086150a5e12d429a91bb11760fb464688c29177459445d48bf858642940888f9d0266230c0c283e7046e23ec45f4975a1fe0b0c4ba90a502223e740998aed030a0f9c11b88fb15cd25d631086150a5e12d429a91bb12ea3234576497587da459456f48a1847a08ec450488d911a) (ReplayFast.packedGroup 6 0x1f4423887331d7a192c1f988428c9715ac3eb83e70fb515ae0d480550ad517b67ba869c856f2ed415b8fd70bda1e4a15bc64b002e125415b8185249d17b63c48421145a17b2368c6390da117b632585ec8d2304ec402875f0f12108434886d30c9628b460a85ed8bda0ada369c12305860b1c36990eb1f2230543c787c5106e49041f588428f1f28b43c787bd104249041f588268f1f1e3c3bc8f750f651de60d480550ef11e3e31786331f7e1f223bcc24b06ca028406786850ec214742a684c1158117b60d481b9038e1ef43d987c30f8a028402a87d10c7e17b423846d3835228b43da87e50fde06e492087ed0c621f2c02a86d120d21faa368c0a106ca147412584cb1fbd1a46402813b0d221a7687f87928d233dd4402413b900a1d7c3c484210fd21a7409d82c3058e3d7434887ef108243ac1f4883a8d23048c516869105221b4460a8f910fa6209402a824b19a11b46348813d052e3d740d1846101421b443c78c150cd21f6441e867f00aa0d942b546d1852217140d1836303862f6478785010e6208043498223010632aa348cf5d20aa068c51687f30ff6028460a83630f9a1ff48538bd88bdb092c7c2413b8d3a41543c481a3084228b400b8495058a0b1c12c829902123d7436985ed0fe61fec23080a106c62f643978669027604fc3fc841f0c22187415b81e1117d17b62108a2d0bda208c1f983e9104e284441045ed852204f4084829904b2068c00b849508c2028463a866902fe1de434886d11956413c0418201044614040f085ed1e2a18cc31a883c8da7068c41487ff10821184050813d18ea1ce47a88c1510891a763c48a2d0d3a028487f87a28d3b28b436990550f12068c210869d21fe1e5c3cc813d1eba305415987ab0f5a184c8068f508f6306fc08a88bb04cd1a7651686d320aa1a7409e90ff0f311b4e16182c708be11843d189f110411a76516869d0e7243fc3d187b11eba2f843d5469d8532096482a81a30936005c24c849505860b1c369869d020e043c0f08a4721fe1e643d4904f07be08043108232948f1ec44fe883a8fe33afc7a847e9a4c620123c7c2c3058e042408587e921d620d23c3d0eb0fc51d7e402875f0fe216c43c783ff0f0e0fbc2c4878a8fe31e442d8878f07ce1e344fe91ca8ebf20143f8875e947f28fc41f863f108528fe31c863b107928f641f87ab07d620d23f8c7f114770b0416383c88fe33efc3288fd716791d7e402801b01321d7a3e8c36306ce20923afc75f0a0228b440787bb0fa22aec40e905521121fc440b85c505220d8c0e147d18f761f4400e801700362ed47c887a100aa32e23afca2d101e1eec51d881906ca415493187f1103a1d7c2d888168ebf11ac219875e9477422432a8ef9102e0d7c82a87f124c640dc40e475f85220df47414709a02a1c243af4a3986ee3be24efc43f13bd28ce00e801700362d72516c53505860b1405c835c9457062c0c1816c9423167c8ab49fd85860b1c4f8c11707b127a6294835493cf194c8e849df829242d24cac2431ff525961f983e912ca20c42cf882a92cb0fa48ab882a929b02e476648dd836a05b23b8c49309aa196a3a4c8ad048e2b3a33dc435136517e608b813287370e6c51145f38bf217cc31644ed96e6115a206c2910ee10da65198a55047a22621a1c655056909563a48870838710cc0d38fb281cf193c2dd4035838a0412003c03505fa001c17f80b18c9a32542b24035800e161c0588255007e2b7c058800701ce09544ca81c3006a19ec17f82c3041a3adc2718c95046d00d601f80b104aa265401a42558162039c0e189ed05fa0bc40e180070162039c4f68d57081a095431a806320be06b416b90b908660d0c50a89df0a3e0da450882e5141a0d848b743438162039c4f6806320be001c1a1826d13fa133e2d0826486870a4c4f68d57081a10cc78683e906860b9429b425593e2291c1218a188387308c00340ff89da13bc31640078162039c07f8a2304aa423c05882fd0386462403180e7000e133c46e88ef058609741f882eb12ca28c246ec4cf04aa423c05882fd0386462403180e7000e0b0c12e840105d62592267c0b101ce289212ac0b101ce03fc51180b101ce2894003803f00ca02c407384cf04aa0f9c50f4749941609044f042558a2209541f68a1c899f446451041c38442001a07fc0b1000e0bf407f84cf0386319410f8f56838703fc26781c300c60bf47a180b101ce00fc16182b70c26237452088ef129a40e4049874907d63aec51c494d91de2904161918901c643f43a4c3eb14720f6c1ca874891bb03fc26781c31eaa018c14e80b101ce001c17e82d70586237452489ef11e6147c0d68221175e4624071894d013628b41b0889d084210cc5c5897691bb03fc26781c31eaa018c14e80b101ce001c17e83f311ea088446e82d7175e4624071894d11ce0d846e387070e5e2f648f088c893c70fb443d44cf899e03fa4ebc1830326419c15b40ff816203fc003803f043a2b7a4cac007043a319207fc0b101ce03fc7d2439b8a72040c1268870816302c41cd8f9492cb0e4c92b45a38b0244f2058c0b10b2e0e6c17e82ff058643fc7da80ff1e0e093c2d140b1807e12f42cb8a910736001c16180b100ca32bc38b48bb8c260ada38bcf6f093a13cc767440187da1c5a1cfca7b11610e6e01f800705fa0b0c548874d0802))) (q (q (ReplayFast.packedGroup 6 0x9a2190c5c10b7e123a18ecf7521de026216cc12f0ac50b1e2c987430f090b16097906e85870b641c286a0858319243cd40bd836e025c7f5401d9176407a00dc2911f55005e16082c7002e006c4fe801d017a0f241c640bd803a006c4fe8a110d15007600b82c70582006c4fe82c307b2060c8ab861308fa1eac508883f07e20f243e2401b8036005c00e80bd150e205a12bcd751ada0ecc74940f9849218aa05ec01d017a204c07c881082ff14741ea40f98696005c24d83e3107e3e5c2c640bd802e28ea00ec0170936126424a801d017a1ea441a80f921f228ec41c83f1105503e600b82c1058e0f2405e87c10932125424d87a9002e0b04163882b01f235d46b680c9875e35aa05ec0bd0b121e5c3c740bd8f1e0fac40d4017802e205c162801b90260f9c1f0801b103500761fc8812802f005c88c869a802f0b14409845f017a020c00b88190d22095c22389df20021ad43cb8815103a0d7c3c785c30c6605fc1ff87e31466355c09a82990b321e240268741035e192c34280c8803716244084017863a206c1628813017a0fac00e8017003602641ef87a0863b0b1440984470f66206a162c49b14220dd43df84472002163212bc0bd0036355c04c417f82ce3fe209dc56d04ad02f60bf8321017a0f9c40940bd864205fc34e883907d21ebc3ed813500c61e4409d80bd0f7a1f1a09dc1b1009a28cc09d8c150f62210c27487ec817b05fc34e832110720fa43d782c5026a018c3c881b10b16211c3ed84210526091c3d18ffb063a02f43cc469d8b120b121fcc3e90f1d0e2e1fc83cd01de15b4939838a86430b1c16183d9031628440bf832107e6060c0b486b30f8d0c8616182c707b227f40c1818b02d21acc3c942c582fe0b141a5832113fa0e34345c3ef0f190e364b287a686970f841f38830864320ac1f68838858b05fc50882c508d6126c24c84950f8620ac1f787a8858b0ffc5198a1102fe1084162858719d620ec3f3834b05260a3c3e087cb0fed0b1609a8063009a0ffc51985ad02fe11ac21083e10faa1e2c12382c506be3fec19085870f5a20ca162c24705820b0c16283090982136c417923f208a207c28c835482ff0e340bf8816891b132c764417f82fe111c40983758d661eea0bfc17f024610ec22283ad08421de424683750f46207440a8029027e3d7451986370d161dda246c77902fe070440e8293247a28ca1c6c81710221c943bc872507c6206c392817f091a161c1de838d0d3a2072246c72502fe0ffc519815706ea1a741468587058a0b1c24647258e4a27f440947258e4a284440947259022206c00e801700360fc43d0469d85260ffc51942438c82090c2a6464b8142027c325417f8d361cfc40d84211aae1c941b6878f02161e5c2238445087620743dd88190f12491c40a880f0c66170c09f8691014205fc14a829b0d391cfe00e801700360fac3d0469b85820b0c84783770d351ace1619157058a0b1c1ec818b0c36107c0ab873f08a627f400e801700361e843c381a10586455c31082c5058e0f640c9835d0316186c20f82990306184c508881b102a203c40e845d027e18c42e184811fe220643c4869101421aca39fc9fd003a005c00d87bf088a1e8439f88108f7f27f400e801700361e8450887be8f8b259441647bf902e0fcc40d478d87da1eba1efc2c105860f7a1a5c34b10421efc031878d0fae0d8c1358f0c8f7f2b044e984db06be20dc3eb82491ff51eb63d687bf07c20f8c41f47bf8f861eb43df87c510611f0e3e1882d07d21e9a3e1c3e107ca1eaa3d6c3ff1466048c14787c307c21eb43df47c38f861fec3e5c1b521b51eb60da87ac8f9301545c747c587d60f9c3d587bd836a05a43dac18b02651ece1f188108ef31de43cb878f0f7607045d58f9c8f5b1e9c1ff8a33051e436c3fa479787ca20423bcc4470f750f7e1bc83de8eef170c1c685eb0eee040436a80ed080d13a61b38b8e891b1de43ff438d85860b1c6ad83cd1ac10c860ab82c5058e0e34418882d12ca1e9c1ff8a33051a0c843fa438d82ae0b1416383e107ca20fc3d583ff14660a343fd8321a076113a18ec1a7075a108416182c70f2e01ac1ba8029059a1b9437887130642498418e848d09d20e3473f83391f66206c2c2881c871b0eb41e6838d01da356a1bac2c105860b1c73b83cd1ce50d2e51687df05860b141a5878d06ea46dc41b835f13290d2e51687df04822fbc7fd883706be0d2a3d1c2c3058e34541e68d188f330a544a186df17b91c9616082c30d373e4418543df80c60c2a0bfc45d02fe1a6c3a0872507bd1e5e16182c5058e39f41e68e80827704ec51983ff0fc11e3e00e801700361e823c3c2c3058e1e1a39fca1107e2206a0b0c1a5027e0582363c5c30c6e17aa12bc0ef0502095c363873e8df70ce460286fb063d051e0a38284871f117c22e838e8ef340ec22a410d821a0d9c82b475f84ca098c30d8c548da7128c3b6469d82761f72348c51f0a3a192e3ee8a2d101d17b677882d087bf0f3c203434b85860b144f442b783620d9c1a54259825e223209dc13b21de201209dc8050ebe04ec3488259002e125415b81e11dae061483442b784b20adc3c48a2d0bda048c1ef87bd0f921f143198f910ef21eca1efc789084249040d4812304b228b400b849505860b1c7ae8fbf147e184c30a81e113ae08dc1ef809b147a) (ReplayFast.packedGroup 6 0xd8445c4b8793fa0e9a45ec5a90b4a1272429c8bd10a52e062ea815108392dce299852f08b113e627c862c96c313cc24e4adf83ea2b7a5aec1b502d12d560148ade9497096c5254b538c8e1ffc2af4b518b123f6259ec01510352c860c68b1f830a05b2584d19b142d2bb60b3816503392ba62538ade8fc7166c3f14ae786ba0df2539ca7307e623fa56fc4a118891fb63f6828a958b166c8b84ac3831a064c07a43358baa0cd2560c7dd1dd52aee0a8841a953b166c09787e281c7061c0cc80e2952f184c310856292bb1f6c1ec4675989e257433a433589f20cd2523c26b03a2291a542c5d5083929ee11e824714b10cee076815b004e0cec5f2466f804e19bc8ad414f829e052c00f4a6388f611e40c1910894a3046407a4a49854204540ce4a4783fa482c7854a3f903a43ca2ecc3250bb24a4c1ae45f9838217e251ec0450082067251dc18d1e663a2c296835a94670f0c907407b8b06005a021c07b033900360068042946300347bd44b5801a12d22e0c00d0b8103fe00680fe8be700342f94413801a104a517c00d249915d60068574945b003492241e3801a078a514c00d24b528460068b8093fb003487145cf801a173a4f6c00d1f0d27a60068bfc8fc700343f149df801a3b724ecc00d1dc5275e0068f088c5b0034316419d801a0672128c2511469274e31885ea9243248c1f0892091d723ac4e98a3107d228ba4e9c3ef23d923ae47488eb07c223ba233c53f1dd9119628a855e88c700f480d43d585263c320cbcb0311620d8c592419186ce28a20c4c6ad03fd00360cb81890266118c23389150322003423184650b120f524cacf710615215613c899690a7215442983e710b109461288a4092cb177c382433b8de21c4c19d4957825200ac8ce494f89620bca4a3c3cd117644cc889493d8922407235bc02b0d6d22ee1e68efe908f00641d5448d84f22a5a212c8471661108e2c98639091906462118421031206442c5816d1279108e21081911176108c46e842488532d444cc442388c611942118b1d164e10a458549439e7a24bc1f78b06884b118c23385871229108e212842f08462c82212cb11084a2c224a0c957126124f623184651277243c5938b1d085a26ca487c903137210944d84903884e10cc59048bb88ca22ec466c8cd08624682466c9b1084626b245fc031091522ee23189b308c632dc58548a1a2ea232c14788cc911b0fa41b08c88908f0d8c1b28b4a908b15f424e474b8c8e14543ff856288031d2c2008a3507de23ca421c84312820f9c49e484387d231e2245c3cd024e03b41fb871b0cba1c4c245429b8dba1d74319851f06ce497c861829b0a9921060e0907e907f170c21682a8907b06c4066483b8c7e15323b7c42d0edd16be32791048a0b0e441ec429b8a0a091428f81b1013e18fc22d829b0dbe1b5c39a86851e5e11c406780cd1eb608b42f1802103de01a4254873d0b5e411a023c9471276253a021c047008520e626c849c906f02dc00f4835812a1f6a3b7c13f1fb63d4c3b74833827e069c618483186ce06c47d4482f86ca3ac2000c00100160402025c4b30962012c00f482d887611f40c190c8905715cc1e283a68e2f008c89544b5896a487200bc0170e2d0a9e00b82a68ee3005c3b84829802e42da413c01721a9209600b88a088b3005c22c4415802e1052411c01724f1208600b8b528bab005c2ea481f802e4a8240ec017250d196e00b865a82a3005c0a84807802e201a1a9c01706a5206e00b92189033005c83c45cd802e173240bc0172289166e00b859a902b005c8214813802e4662408c0171d51203e00b9256900b005c8d947ff802e47223fec01722cd1fee00b890e8ff3005c5fc47f7802e42923fac01721f91fce00b8f068fdf005c7b747ed802e435a3f5c01720711fa600b89028fcf005c76d47e5802e3dfa3f1c0171e9104e600b81388fc3005c79147df802e3ae23eec0171d6d1f6e00b8eba803f005c00f449d802e127237bc5670dee481492547d98056301a39fc64d0e7d1f5e2518ec6859b00a416647d589b6167c8b845658c3a1592345c2790d15090e28f82428df7128c37d47d386ca31023b5c2930ed51f4623392b08f9b093491f4113847a490a02ec11300b907360d981cc8f9706bc91747c788c629423e2c17717ad1f0e0bb8c2c8f8305dc63647bf82ee2e1a3ddc177194d1ece0bb8ca28f5f05dc62647ad82ee2e923d5c17719511ea60bb8c8e8f4f05dc64f47a382ee31fa3d0c0171f6d1e6e2d28c088f3302dc8e047979fc63bda3c9c0af1d951e4602a80c6875f18fc1d7478f8c9241823c6c6dd055d1e2e3298c8c8f1343342384787899615323c2c11724411de605092308eef10cc7fd4773835609dc1ef474384f2132c1ef417f835e05fa3a0c27724651cfe26d8f3a8e4b1c941d883b31a991c966a883bd1cb51be631e92308d670f0c543468b8492132c34546a18376111c0b5469d93b22c9234dc87f10ee0f9c43d469189663e2a345c1b306c2192e28e83de8b8315442ac924487eb331c1fa44e9805613a22dfc59d097d13a68c882d0855318dc8c082a88937139c0128c06826304c47d844999a2e3a0c0ad8d5e892b069c0d281a3113d0fe63b989ec873748dc79d410382061be41cd43df8c823fd21eac58708990ebe0d8836718510e363268fc886eb470c813434b8b42)) (q (ReplayFast.packedGroup 6 0x2e041d288551aea1e3450c48cd919a088a525cb0b15f20d8c45448cd829a2a5c2b0892908c6290480f90ff05fe018418291190ac2135c26d80d509c62fa44f284570ace292c5c08781119a354c1de8e5c94971e3409889ac93cb06d47d18ac0829b158452084d722a203540a6821b0b06312c03a89e490ab292c4c9897914fe21546b6846d1ad129fe72e846d1cb1215642a898502ba38340f28da6949739e47258dc91bf2367c73a8e3908da089c525414d875a2a5c2b0892908c6290480f90ff00c2446418284d709b6454429c8583044612747cd84df042a007c560878114ba34640a68e6f0f2a3972520c56101aa019454b82ff002643cc26d8a410ca6158c3f48583139d29be67f8def1bd237ac6fb86fb1bd929062b080d500ca2a5c17f801321e6136c48a49298ac22a5c06a852b167a1fdc03280190fe624a2246c48d14fe09cc57049e595820262461c8c315a524a634884e31dad221e12e8853048e08f4520478d910e283c43a824113c91abe357878c86f72fcc51040d5a11e035216ccf011a4103561bd82d901aa19345af437b89b603561bd82d9054224a408a80d505b224a4537851118a929be49482d9152e40c2494c2d914de24a41bd495b95aa10cc4cc48ef92b623ba1bdcaef06f6144462a82d886f72bbc16c837b220240c2577c37b05b23c6410e8ffd14df2a4c48a4a4191ee29bc52f49f992f63c2a1bdd1f706f632a4288918905b227e42318c4c93f332a42aa854f0a220b648658faf015a07645fe85710939035606a80d90d51240613c82771201256e4ad827704fa2bba477ca13148209ec47748118c762bda3f6ca3513f2283a16cc7ed0a2a0b623f6c7ed102224a610d8ffc8fdb1fb41bd8bc51a3e34dc3ba47ed86f61fb46988a971a3e2044049892919b634d48c6825d080243cc1ed82ed1ba91fb61bd881101261fb466dc1bd19111fb6698892909ae2a5c408821b1efa347c0498097178a336c6a690910fda28026a6c0931a99336e66d8d4d85fe352687989149a6f018c7e24d3585fe43cc12e4d318442204246dc2771142236a5bbc20303d607945bb4b798406307c0f38b7899b7379c66d81e71b25204640891f697e72fcc5134d259266244c49c8f0f119d20464948d1f10220dec654d0e91951204628889290aae038c2a791890aaa204417f8a2f21d2245233ac0ef0ce9348648e826b1209347e26d8928920f09dc13589069a3b2c1c58783e7161532a617f8a97231247d25a1c4d50a222112523c23b148d24a678c892919522d0c10f837b04a234725a1cb4301b2087c12882869997017c3f54ca992523c6410e837b04a22ebc1454ad98a222b12494c9291e3126164d382731309294e72a8de703ea336a494c2211e3224a48fb4a09999647aa4c1d08d1b0607b47024929843a24a47fe910f19522f147608a0892f7260c4bd4a0986f6462412790e9178a28244bc825d1bce001c1ee4a09a1d22f144fd8a0193263e041f98d1493f7364c6f381e91ca91d5673587551bdd25e6500897892530dec178491b93f624a246dc27711b6246a4c1c23b05260a34529497b847625ec147898294032804149828d141125e64bc8ad912d53476848828a9a3328844d98acf14ca08ec09842d986f60b6268bc7db07b53456450893888330e4420c4c4b8fd2312a487c1ad12390536210890f029a34362358d0c9a23160c4074d0d9a1a00da46dc28d11b534362178431137134268f091b09a0f328c2af4cfd954e32f267ac3ef159133ce2d0923499d71e1408b82ff026d33462cf886a95bb2b7431647718c9a1dc2663c6470bf9330e2b980f493d3186c45e89e8997301f41974cb7a31209a2654c37b0163136c0584ca78c3a17f2652d1271dd92cde0148b369947149429388448f2b128c3ca850893db080c4f64c9f8afe1fa21dacdb71bfe360c6fd806d1bf90cee1da833a9937062c04087de951300648b14a19806e36347108dbb1c3601b470a49fb943209c4544490b91de284c13689fa91fb23f40e8890a919b233458e8b0b085626ca622ca2d0b1928be517925309392eae08d8c4491eb169c5d548ed8a5647f2471c8c911ea238c3b588ec92cf25dc4b3826f12d5323e30991688dfb458458744eb9d82407c5a6433989261632170c27d04ee269a036c4eb00da0ce437e82e0902328b44084c898fba04ca642c8bd231d256e4ad892291b7228446d4c7fa20245c216cc64705b10d4e323835298f3128424f8e1098eb04a40958cc298db22f41334c55917a40c2271c19309c5314e0038b850d21313645e8268989713fc24e4c45872a0f62620c05f205530fe03a835c9863193c7f94bb38962494a4ebc9d7176530b630d8c2c934310cc4d04c2d89fe22f22b2c6470abd0fd62928458801b003417940dd830e066406e42518c2215920f1c3f504a1036e4f681e281ab036c06a819c985322f43164c138082078259ec013167930264a18b0a980f3c141be4c05a1660df2601c64514512ff6151862d046e22f425d81e097f314ac151864d0b3618b25f9c96d1e1e280a5f2c59706112f8600383089487290c47a4bd793da07825e3c0f5003d13be2778bb38bae127256ecc850b4e127256dc921125a2b6c1f48adc97570bac25f4ae586c62b1a490c92107de0f945724ba5861e0c4c1b78fb8971706b442748b9a00618547a748b5916a) (ReplayFast.packedGroup 6 0x37dc67f8de914de00a425182cf0ace1bbc5b38db4866b0bbc0458035231202ec2c4858705e2229c34e83349213318c8d482770a6d022e1779189017601b45bc87f91626137417f8ce5095e09a43ba8df719fe37a46f58a6f1b0200a425182cf0dca1bbc69c865d0cfa3a9c45d808b1be637c40338b9a8ff32d3419accff1bd237d45778d3902b2379a177c06d16f201347a0895105de01947ca803f007600e4184834b06b6130419a47cd95b623ac550827704d60f84484433585b221c47528a0b0f9a1fe2177cc1f00ca00fc01c82ef061229bc1ad833513bd25465a68f4100da2de4032803f00720c24537835b16260cc2490c3ad124223ac12486a38d4625444ac46a387ca1a8a506c8ad15fe0d9459149f78a7e1c4229ec53d0ef127d62cf922121e646247a049e98d222f9227ec4fd188d27265348a6507e623e2483c0ad0395239e51f891489fb054c27e4893892613723fcc8e713ee09b4506474d93c2282c51188e513d227d2392ca0f146e0a4c4b743b78b5e0edc0f68e28876f34a46c283b71b1516be6f48d39076e37c2071c2d923d101b6071806d18462de42c385af09e6145a2d7c06d16f2308c08180e289e71d344e040e380da308c07182f9060a133e18180ff8b12224a071c06d16f216bc05d8d570b0e162407183070a2e1244279874d1a0e40742678cfd0d39038e03685af01c61c9418484d90b6e16e407f88448e4b16bc8c4806d0b12161c6ab80bb05fe08741788d07114e1a7622b82d9026225b22d7c06d0a022de47c685870afa162434e864f0b5e1fe4183836d192a3d94843851714520e9c2798ed10e4a0b644388a1b1416289c5118a03051e05fa42acac9120e2872392c0d10e4a2aba3fcc64f06123b4c2db8839030e03fa2d7c64f007e0bfc17e8c950b76067c5cc85ae8d3b01b42be8b7910aa0c1c17f84d90b6e16e43fc8839250203fc1aa82a1183e1a74615485580da15f45bc8c9510aa0c247ca80650b7e00e49408ae6933b2c2c4548367161926461fc87ef10373d047c6881b07f1231e5918249159d223e5d983f8911b04bc8e6487396f2040a42bc993111a24b2426c99113920a3c4ce482f830e05a234ec5371e02318a036c06d21de1a72362c3f31365094e12986c504b9094e129882f047e092c447482f94ee08f446346c58d8a08fc125884c8d8b215c11e8a7284a7094c522419190e61b14439882f032134c63fd835a990b1fbc11b469d843a1a72626ca2310e20d9c510469d80da2de47ca8f5d1fa61a740ea8c4d10a222c41f988ac989b08f41258a66972f43444948c4d09962c041b18b228d3b3e347a0806d16f23e540328f5d007e00ec01c869d122a3e845cb87e48d3b2ce48e68b9906ba0df41848c85122a370c0ea90f307b2132c30991ef0d3a2cb47df90c11c41348630d861d097d0d864da89ab06c226ca68fc74d200604bc28b4d1984f6291265bd0cb0fed32a64da84cb136d2ece7ca8fd2975f2c3c50e84cb16191e361f58b0680db2de403683070f1a13748c48bb301c61374257916b167224542f983508f1b2de403684dd096612c41838b1322d63d047c6821d00ca20a401c835b169a0cc43c6406d9a321dd46548cb706062ebc17c8b79043a08d463282f1138236046fa8de71b6a37ac6f78bfd00da3de45cc8dec9a3332a465b80a986060be45c289151fe2072c30980a90fe532de65480bb16f2087465b8775046a31944e08d079bd233fc6fa8db5094242ba11ad111007a443c0568234996f32a465b8ee71229336e0ec849c99532de47a08cdb05f20c0c032803b007a00e410e8fd307f232a43ba8deb1b0237bc6da806d1bda2e642c5889299532d1c683875f09e232145a68893122a34646f390d9195134660818a23144a23944388def07d60d9450f900b1435341e45e881499b72de45a6810319fe37a46fa84a100520b3c377867d043a36d40348de70c3e34e265bcff106f2184c0e580ad06122a4465b4cb5936a2cac1498ad0990b385c6c78c851c4532a690484cb1f0132166de806d1c39316642888b107d622aa626c8af099622c25fecf8117e7482426592068f2f2a4425e879697030be49004b79829a0c1c5bc864d1a0e2de40a6830715b12de65bc80d5029a0c1c7a08065002a2e0488080d5029a3d0417e90f306ee24525c0c3770aa2245447a8b97101d2de606a8f949067060c0b44427884e20ca14dc24d053527a60d58b808a4f184c4f443f58a4e0fd25bbcb7716f1175e2eb82868bb314b42ec4bc586ca3fda4f6c1cf13d92ea625d862c8a9318cc2a446178046185a4ddc02513752e0628f8cb48297052c7f04b378c723fb2581c24d24290e6e1b7839a814b06c40524aef89422cda53fc63918b12906520836316060fcc4954a4190a20fcc4584a1991322b945674929975228820b3c16702ca28c2466c80f0fd212fa313ca550c4e282a451c30910ab00fc032414d829a144406a8f4110aa0be418280b100ca093c01c8bbf007a0cc476b8815043a30543ba878c90ab305406a80b1029a14447a0821d1f2a01947e98bbf007e0cc4184878d09ae208e64287748f1b09541b4cdeb1bde37b46c0806d1b6909561b48254874b09f44514211830647d20a6c74b119a053454b85611252118c520901f21fe0bfc83b806122320c1426b84db22a203544f284570436452404c88230422))))) (q (q (q (ReplayFast.packedGroup 6 0x184452e83c8807700d401f82ff02ce00e406b80d3199627f44ae83050076308c2c48d5700da0b8a01dc03501a600fc0b38307029a0bfc589889309ba339469884af0662086c87784eb06d100e601d803f060e053401c8c230afa264201cc03500ca00e401e803f02ce0c1c0a682ff1626224c51f8c85132200fc183814d1e86094a01dc03500ca00f401d8211007e0d2c17f92210b6e16e426c8307184621142c4858709ea04140c0821b050a0ed402f8369037621544bc88db123622841f2827115010416611803500ca00f401d834b007e0bfc9108307020a086c02f4211806a059c01f82ff060e05345898a3f11260194108803f006a0c1c0a6806505fe059c5898a3f2242436448a42118b1a4484224804682cf024c7a040ff82a2107a02fc21106d100fe01a82bb007e035c85482bb007e00d406c805f000e03fa02fc03f006a024c02f82bb00da034c06b80d90b12025c6ab80d51eca44542c3822104361fac14389fd094a142c10840898a7e38b201fc03500ca00fc15d86511f7e448201fc2bb00ca00fc26780351e82026415d911502ce43e4032803b046a00fc64a85bf06963d949108f8d06120224110821b0afa31fc44783a704220bba044d0f9011211642bd8149202e0c9420a8c7f06f908d601a803d00ca1fac15d89eb04690b8e07185af18110aee01a88b701ae0ac401a88b700be0aec18182e30b521fac45d80d50546270245dc03501ae034c85f877501aa024c17c89fd0442366c4ae8b5917620d42171c035116e034c06b805f05760be41fe85a911761dd46f58d811fb21fac1d689fd05c637c245dd0bf0fd516a601a88b70b5208d610d82348b5300d445b80930f361fcc31085a9203a02a480148b7806a019489082bb060622dc7a18f4105f23efc3098d48916f00d40328039007a0aec18188b7029a0fe410d8230916f00d4032912105760c0c1fe803500ca00ec17c816716663f641e283d91229119e3108c2c857700d415d80d917c2119a451c02b1f9d08ee82f890911fe08ec4924467857643bc01a82bb01a6035c02f80d907fa1fac4fe88a30eea34e46fa8de91bde16bc01584a105a21ba4110821b0ea237dc2338db491471fac04987f3217e18842d4901d0fc3086c801443991ea1f8215dc2bb006a01947ba912087fb0a843ba8c1e857700d40328039007a00ec45182bb0442086c447823106ee44043608886857700d4032803d007e3e34490877509f2360469c8df51bd637a425482bb17ea1b94375865d0e5622ec77f8df1079608846fb821b1bce36d445b8569074e0eac1fe83c31be6057421c492180ca00f401d8262827317bc4f681389217193c5af4909849246d2351c6a3129110e62f28438920f2be4320877891e30ef41d88d4089f337a41de8d3889eb13d427c48eb938a218c1b389c29137283479888af06c62c02439ca1b14460d94438481b836e436a3fcca2917ad08661ab835521a606140c9821883f307e469e47cd90a224d41b389328e8f4024517469d85fa2b9a29ec2a11851149e7418d2302b235ba266c59b10d512b682d804683f30ecc70540a9841e336a036c5a10fe500d60368c23006a0be4182806d0b120c0c64a80a916f2206c4fa808b9aae0cd2036c035060607e45bc80a9006a0c14036810301161dd46cd89c1120e370a054c03516a202a2252cdf71bde37d44fb8de684231f3442a40a9815207e601a82f91eba245415990ef0c263d0487941cb839623c468c8a1483972cbc4af40a9806a0c0c0548035060a01b45bc808b0eea37dc6f78df50a7e072c6e140a9969a2de4036803501520c0c1828df71bde37d429f81cb9fb243644da8bb1026102a6032803900760c0c1828b81122a1dd48058def172e37d2045c0a9006b022c611808b21de00d40458b7900ca00ec7ae837d122a3cdc30982b281172de401a806d01160c1c0e581f9000e32544e089151b8607543f782491c6e247a0fcc3790205072e3108b79009a325417e81cb06f207e20e5c2fd009a01947ca802d007609a43ba81ca81172de4045803500da08442c4881b04460de44e0820d20de083c293800721e60cd64908c0884232de4045803510362704801820f041a2cf4003810306f241bc00f89150a4e046c1ee408b806a01b45bc804d060e0bf4045837903f216242c38211066a2e144a188eb15b609dc499433590aa0b6448583ef11c9084605d8df719fe37a401484a3059e1bbc5538d390cfa3a9c6f941f9969a07546fb8cff1bd237d46f580291b86129425182cf09961b945928ad30cba3c2c77f81f8811700d417e8f8d1f2a019401d82110b1215f4910834b074e022c177cdeb1b0237c42d782e3928e376a108c065005a00d417e830700da01345a681cb86be37dc67f8de91bea37ac01484a3059e129c37286e70cba197c3a382e30796316405081cb07d61be448e41cb899a14f4569408b85b2215447283e5143d00d65bc806d006a022c25681ca81172f8401a8615056600d404584ad00da2de40e5d16b23e62112045c8a3017600d464a87f8806b00d40458f5d16f20bfc61184dd056212bc108408b861200fc44d403596f200d4045800723120c244e080ad20de072c3488c53114e2452045c873006b01b45bc82ef0176022c01a833505fe4a3434e89091c4a340c70480291cc21bbc33e915b189e38642b38db88d3b) (q (ReplayFast.packedGroup 6 0xd5a1e0c9c50782298a4e2c3d707b2184c7b14499938a1262060ccd50182341251dc2f512920df251bc2f515cd028e0af80a2945f44ec5cc8253113528a6690849c942f43fc01a4a15906e0d6a507c151083d28360318034916f17d445b49f7a04e082c82949f58fce40a44ca49ef812e2a624f5c3c317d5277e1f28aca938f0a3452749c582ba057c67849c386b628ec58f499789c2311a4cac7a1046110e621c8adc9323388469180bf19d126362fd8f96931307147f54985a2aa3b4a4c0ca91061d25be89d913f250247341ae49678bde17d42c087e492c734a40ac8cf686af0d5c1aa80b723c922963888979114a092c42f4169831a06140b4495f8f423b3a4acc7f52069254654881db1eda01041ae494f83b63df47dd488b8b2e222c7dc4949906e0d7246cc9630866236241bc0b3106d24860c18c3687470e8c1d38a89205d1f964f687e48f9306a43e4491b932a0c4a484c1af23b923fe49389630526236247eca1109b923d60ac8d268873187421c48eb96222b241478aae90b3184c42c4747839e165c10183dd0c261d1a45dc4cb1e2d216630d862115b90556475885881e703cc0aa48b78afe17bc25a87e48c4b186c310862515b9221e86985970471218e11c8597129921664e389c51312260443186b912dd2136818861b050d19d65678ab31365142633a8508883f175420f47ed9086259a246c48d0fd9212680f87809087261413c826b131920ce1b78f3a8cf7343433d8b268c2f03ac30b4823864a113a35bc02b004a3312024c13500910e9645e901e80ef1f747c1404380ee010a024c0490d6e0e92024c04909ae0e942a786530902203c0c38a2c8fa3035412a46bf8ace088a343c06f187d19d677282ce8aeb064c64d455987322d022a8c1b1034e21221d2c049074a2d0c56c43a5809215442ac8313061e0d7c1b782d70d7e14441d288bd0d0d156626b8511043a305478a88228aa301242ba8313141215642a8825d11ea1f4440745758092305406a84d7101e155c2aa854f0442087478a82551bd2307c6678d811bde33fc6da82b90aea00940178cbb1be219d46ed46fd8dfa43741f783ed126d122e5698acf07e62472024c48b00920c3c47d8ba48f2b090413789da891704d402490bd09151afe12e8b470d0f30543ba45238afe1272245c049061e44048b8856106be0dbc16b81d5074b45c406a8a09182a1dd485f8b47111e221c4778775074a2a4c0d887951086213405085231b8e1c3c35f86870efe07ac067404989b601243298f5d09020ddc88c848b0306158c3ba8e570fd1122e41982f70092194c240837703063be42b187e90916395c7be448b8ca63be423c80d51fb23d7423583ad078209546678deb1be234e46c3848a906701243298a39106601247ae848106ee44640c18a970eea1124134483380920ddc02486530ac63b4c0c18ed91df22a5c80c878b01aa1fa41858833139e15cc1ed48339eba0e4c4a78c5904aa4484419484f935a2b241468aae874b213c13b83a4909f213c13c8858809304d4024488f8a5632da42bc0a91fc9215610a80988093136c024481d942e09044f7421580ea085427f4049809230545a6479584ee09f485d45538b560e7e29590cb116d01260248fd90092305448f840101aa1bf41cf824709f101260ea8b770092156c2a982fb09ae1e5448a881d170a095c10785a28f2b01242ad855305f60c0442b8855122a2ddc1d684d70a72207426f87948093223c54b804909ae0bdc48a83b5970a0ed2024ca9706162a442cb80490a5622de3f988a180321fda447c1d5111e1fa426b88a105ee38dc48a488f89ae22dc412888e916f2a5c26b918f0ac6305406a891504aa48dc6c08def0b52290447e48a190ae21541d685390f2a137c447c5830939215e6718d9d03ce37da42acde919ba079c6ca484d920223da40ec49d103a15d41eb405f932e017a419ccbb1bdd1ade1bb83128d4724d44288365125518a608b8b8524a607820bac17510fd18661ad80b7203516fe65d8cdf1bdd16be508849c847314d405c82388b5331d47b345a389663b5229ec0551159142e45e826489f7463c7be4057804a015a27bc4a1094639c2275c1590d6d133e41c84a589ee13ec4ef444995220c2a20ac05503521b421dac50f07b90e062a58f250c450cd60d591de85df0dc45f642e3947a406a15dcee10b2e0f5c1ec84bb0a1d095e54981db1522077408f925284a71fec1aa421192f21c4410884cb00bf017c555829115ed00fe2d1803e819335d412b83bb019108d655c8ad5051a26e20c5c18b109a2b8c1488aa2842325e438884cb132d00fe3f7858d0a2600fa0c5c84d05260a3455f416791320d94563413b82762c8a0a6cacb123a0fac569413b87d2462c58b41058a3e14744bf40d79d3a374c74c813b1c81034e6048943162a0f94499408b877a0ec46b0405f932e269a01fc5f50bde14f201dc367132500e60c58832806b00fc01c862505fe06541ee8035060e0664314835b030e1864769830507020a7c14e814d0076025c48a85870b120cd43518c2b176e30841de885680770664314835b05460a741fc889b185500e601a803f05fe059c01c80d701a6332c4fe895d060e053401d805f18461624045405f806a00fc17f81671996025c0698307029a0c14589889319ca34c4642833113823d0c7aa8f4f0b1a) (ReplayFast.packedGroup 6 0x2262a280888673151475141bd80ba035437140918122134209bc1110265018e1b5915880bb018c02e81bd026e04443f58958866709244cc43318eaa40fc71181ed1b110ba6233903084cb237c49e8c6c84a325348ae8238849f2c9459b8afe84671fac63841cd8512424c5144155839a05540d4889e83c7064c07a88368337118c224417f952e41da0aac1cd02aa248a0b7c9a1135105a692385511365057e00c83951a2d05560d88b8a81af211c19940d19fca304c11940c1934e268c1f3899e802b005436140b788b6117c2308b34814722b41f388aa807f10cc4594017802e035c7ec401781a2005c28985ef0bea02dc060803f02aa263428a82a311fa498c2fd89670b02209c8598c850fce10e42bb83a306fa226c0c6821f205e237405140d1802e144c2f785f5016e030401f898d0a2a0a8c47e87e5116e42cc1be830881830a9c2cd8412807f00d400b80b7054617d42f7851511fa030401f8035002e17bc2fa8515016e0a8c47e92630eea498c28a85fb0a02259c2c091d92166321450487e7031a061410f816f02fd030605b82a3002e14543f2857f116e0c448598c8506fa06145e840b7802e144c0608017016e03440aac51318a9035e2c5801681a3005c05b8bb50a2a0fe44c685fb044205c409887ed1be634e42c58fd902aa0efc6f440c1854e166c26c886a816f005c28a926307f217ec11081310a2a498c0b88035043a144c2c389670a163e9c1328775141203444b440819bda36d4068866680fb0604099407b83160844714401780f63f6403d807d227a308c89d913f16c247341108499002e07741fc808102e204c44cc896d130e066c4be4081a27644fc5b08b99010220143de845681030fe401a85a9125a038c27c407b810201f410e82210b1244fc5cc851716723b4405b83c5078e05c40608f5d24aa11ec01a818503c601ec1fc40c18a2e4a0c5cc893b01ae28bc44d82f905ca04d406040b792360c2401a8a17000e3da440287bd11be057c44b408186be02040b48f5d0b0601f489f8b610a2e2e648e682211da2201405b8035078a078c1fc801700f6257c0c68a5083c705c419d85a91a2905a604085830b120d7c0b480b79eba160c03e913f16c2162459c8517173214041108805006a0c3c7b48825138a1dd4504874c810301f42c1913f16c2162459c8b99239a0df405b822106fa162404081e3078a093c01a84e30d39093e09a830f05ca24520f1c3c9146e2b0c51d40818786020205bc0b705d225ba040ca0f08a600e40408a1a82bf2294481407d82be01f426d85550a9e31147ec82a30542061c0ca8f7d009204cc01a407d82be144456283390b1a3f642e08035195e01840f08beb0ade3d7c88c8571182a279422b821d00fa25ec2eb893b03c6260c0c5885f1326389c1f08a7a82bf09442c1815f066204d418182f900c2093c4668511043a25ec62a81da8663160c407815f0a222b141e389e7078a0bac48a415f82be094626b8d1082bf144456285c1006a018488c8123075a30542c1880f13ca057c1278251061212f41738007203e105c11081310fda0cc220bc3ad0786114c07f8f1f0f020cc66f78df51bce34e46f48cff1252065c26484ea82bf170417e836f06be00d42c1880f1f5a27942888ac500c2446460a821d044225ec4c88c5503b6251c198878102be25c420b898286631e04729833112f1251e1d6842107861e0419889791c9a394471889471b250cc64c1833110bd170602481cf04062914407856f0ae217044ec8312948b135c25e830e943720645e349fb93d603d24fcc33917d6107a4edc1af200a031a4c8c0350bae2134143880f0fd2443c30d825105fa12fa4bdc4e31fc90a160a782848e5307747b685bd1751105e4c9805f07ce256c4bd8131135d0cc64c9805f07ce06c431d84710e5e1ce479786e10e52266c52c81131501090612089da80fb106c55d841700fa2efc19840c190a6264450d80c09207264c108871110be0d9c71144998b42463c92587f28147028c24c87ec917f144c3f144598b3616ec26c845882d30f1c89b408182d202023f2c57f0bde17d43f2488d876622fa046c1e9011921a648188689037035444642eb8b4e0baa2acc4410ab10b0e04b881a857f0afc161410d8c7e0432394c9f90e51108e22f842292af0ef44ab4983930627ea45aca8323cd10960128ade81af035c74144038806109445a46c385d22852293c2b30d860ac20afca4502be0574676442586ce109224cc4990a4d0eae0b6814302920eaa522cd4b1ca6056c6854a1b818a030c660400da2620032051ce4f1a1e398c73480a31ccd15d62ba826682ff481c5058a1b144605fc43844d389a608e2480ca7111310036354830f1e5600322a8c1ad0aa1169624985a5231d1e863d088cb8fde3b3a42ec061003d189630986248be7240452f426587fa3e9c26e8ce522d612bc13285f30eea37cc6f38cff01a2333c0af896910ba01544654a3f8362441a277c4ef051528f630991d4938b15d413148978f02379a402c8051f3921a68d38b2685d70bac1eb485fa39e217c44b828d10d114c64b088d7052624920b3c16715a10d568cf8998828b0b9c298835481030514040497387da0f8c58a40178a2e44fc89d882524a2005a19dcd011a7637f4701833b1c0125c64b9897707ce25c24a8c597129a25421abc3591522))) (q (q (ReplayFast.packedGroup 6 0x1e522cac2a511b5158e20985628ab307048b64515853218c42ca860e8a272bd421989a4899b03ac6ed4259a442034a09cc5130ba6133428a80171eaa04e44e0805d028a2d343aa8de70ab208747bc4139802e01740a28f55141a145428982c523b2347c09c8259043e2d34529898903a91d5600b8a0d0beb088462d45d3802e05147aa85150a26206c2e981cf0966339410188be8ba7017416289c10ba608d46108de70eaa2d322e9c29f0ba61d542fa88fc8eab136454e461f819e3d1441d40fd81fa190431b8b2a81fb2b443198ad4801f009c30f8159001e03f21d4cbfb0816125c1a483a916ae27f2371c4a10dc50e5e1cb88208e9743647ec46e398d200244dd46c38946329234ec035142e01741fc869b86061582020c1cf04064484020804515d91a2e10e852684c7047413143ab99ca2c4c28542c7804a0eaa05ac285016a0b1a33ac4130abd175e248801701aa145a288c0ad0a21174632987688b5f0ef41dc8d428aff06d45ae90e710ba1aa20b6c1b502da05c4354807102862172283ca0d235511a6234827704fa2aaa234c91904f22442215c5070a6d081e02e8b4c805b00240168207044a077a211cf25166d0b1e83d877c852f294c0f981f119cd09be5298235884609bc146842b123a16bc14b8469046a162c4278559084609bc14685d71f0210ac48e92090c7215fc3248ee70f1e2b2c56682c70a3a320c563429788d208d42c5842304de0a342eb8f81052e19244ba4297884609bc146842b123a174402e829706be24046468ace8ba3108c137828d085624742d7d1190aff11a411a858b109e175c7c083ed0ce90a5e211826f051a175c7c08f4b0b2a11a411a858b109e1564215891d24122ff431c805d052e0fb4567878f19062b34563845d0b9614740818ec88ab3108c137828d0afd09be234823504de161c7c0426f953e10ac489805d112a156490486410b5e3d2c2ca826f0f961b6c3b385b50ab22fca2d7c5ad0ab22ff454f86e30b5a2a7c215891300ba22542ac920908d208d48c28aad0c8a471433a83e71561156623482350856244c2c38f81223219d42c585d08a1314545a9442b8bae3e0423482350b161562163c29708560b1a12cc01708d2096411a442388d208d4284842310c201744678469046a0fcc4d981c50b5e2f4442745af8846218402e869c858f172c22e82c68847266436192090bae3e042d789b30d1611a411a874b0f1e26c422e898f0b961d347a5824d0d360d7c14a8ee7135e108c903474d8c820a5413785950ef61f2a3a5c9990d8648242eb8f810b5e26cc345824d0d360d7c0d7850123ba1b8e13c92068d8711a411a850908d208d428a8b5308d208d434d89990b160c044279207048e09e427c469b88d208d43a5869b240d1a761f888ce8d37266423482350d3609e4284469b9332482423482350b0e3e042d78bfd136646144d5858b109e153c1f189ae8d1714744d58469046a16b4322c64906da48ec64185fd8a9e273a2d7cf8107e6233c02e8861049a0d9c2348235240e09e434583e70c5626ac4d78421002e41c4851457f802e017401a85af044215fc07045af8b5e175e2348587046917461f6884e8b5f0174245455987e2213a284c587136d11a62348aeb133111a61498468896f3d9464a87f8896321641eb44af832e286413c8928895b01740de8925170a488454d448981d6255a132c11504c9112e0419062884b08343cd80a887fb138c11b43ab8a82127c21284890a11070e50680168373171414881c2807320d401c41958b16161c80086fc8273191409c4155819a20f40aa418792022b3a0a2c01702672834684404b8bae025c00b8587089612dc2eb8097026602548008b13112645ac26e8ce50b5e12bc2588a2b21e60514183837d1f06012c3cc816d003e06141ae8f130ba215640234145812e400448d8195028a226c0c3419593863c7a0c3c09521e640042f08ca1030e05b41d58819079201842564187812e06140dc823707f238247128d3f1c3200ac61d4133853a0a8c0c3819507f2161c09983fc8baf112c0b885d7031f063c41745d78bee17c42c388fc8b5f17dc2f88a2d0b5d112e3238515102617f42258fd909ae175c338c5810939175e32385150a4a175c2f7c3070ac5175e40986470a2a17f422584db092e175c26b8f1b2002012409a85ef041e1bdc62545ef84ae011a2ebc6470a2a0dbc76c45c18c7a16d2025c18d0286012a2cdc92d161a2be458788a9082a28722bfc379002d15de32a8fc88aa3147428f8a6a8a9f153c2a840e78b36039a2b7c0170abd15561248277055d15461b682e5246e41641ad454f86da0b9430a89848a8b017401a80e08a23017401a80e48a0f017406a8c6304ee46a2275c0290a0e4192268d0b311f113262648acf035624ca264c1b3121d126630a8ca688fb1ff491c4449941a408221cc0d5087231fc43f443981aa42f443d8a0708fa03542248875087221dc08b9101219221e47af837f20ee15841a1886f05fa3e0c42d876f16a6220223ed10101aa16b41a1903102e9112606a90bd13c510e621c80d50c9a157c85e887b07ea0f8443a44398ac203541e583770d35105e4fe8dd8874f10ec1c8882d08fa186c82e40f1874e03c4099441381aa005a0f1c18d03c5016602c867122a50efe1c8893a8747017448a436b873a115219dc05d0df9) (ReplayFast.packedGroup 6 0x1744c18303002e0cc404886830ac2150c67d87bd02b21f9a007c07f001e0794697807f0062070c341800f03ca36a4251805b19f600a416786ef0bbe00c401a81231b22260c075815901f5003e03f805b1a2600c40e18e5f09ee00a416786ef0cfa177c01a8123130612140078d5480b700c403f8035044202fc0f28e5f1ce213dc10d8dc5044e355472f802b00b6023473240bf80fe00c401a8d2f1b5200ac1108db309460ef40468dad228e08fc02d821b1afd02361de808c80ff00c401a81f303d201fc67c80591b3a34ac2a0849f0122365401583bd228e365c046c0750119024601a869d0436138c118408d80ba048c030801f01d213a40ab809880ff016404181e903e600c403f8d92811706d4403407f844600d487f805d04a901660e18031806201640f98a0880b301640188ccd03ca282202cc03103e22822018c031141207dc0f58d8e8063332466b81ed141100be29490d30c3100b629e8a20804300846ac80311a7600b46b28305198a352c0f8802f1abe031409a812b109500be0108d590f1e00b669d80591ace15040168d5f005e33140fa80591ace127c0108d5905ea3f646ad91410e8a197446983c51ac100be01083031ab100b669d80591ace1504260803106be15840168d2d03d200bc50b843907f2030c677821b0ea900be69d802d1a5a07a402c84c11ace1504018802f198900b602c84c11a76359c2a08031005a33140fa802f818a10e2016c05909820d7c2b08d3b00423564018803d1f2a0be434e81e10fde1fdc8698d4b026e07cc0e0819080430084662802d005e0b240468308805f00bc0168d65012201fa017c0bf19de00c40108cc5005e0bf47ca803d0c520eb404583b90ae629340788b571ac502460168d6500b2359c69d85410042331417e8d5b0dce197c0488630817f00b46b280591ace34ec2a08021198a0bf46ad84a716aa02460f98d4a80b7128c3588764805b0084662802d00b6356c046c0071a75016e16b8021198a00bc231822500b2359c6af90d31a76016c67782750df6159a02dc02f0042331401a869108c6016c4768b7109c61e6c42b405b9a7600bc0188ce500af308c081402f9a7601646b3802f1aca150469681e90946015c69983d10e8a3b14352808c80af34ec696802f1aca12a402c8d670a8207a45aa821b19dd00be6968d3b1a9607940e48021198a01646b384a305720bfc6ad84ab005e08944128f8f0d4e015c24e8569091e139c2728d3309c2357202bc0350926138c642402f805a00846628a171a7600c41fc82ff006a34b46a581e500b22a5c80f90772232136c0ba88b5103a174c584402d80420c1c662402180b234ec0108d67058e3592010cd3b00b2359c251876d0dde19f40168cef017e0244010402d80b2359c251876d0dde19cc0128d3b0dca3b14374875100ae00b469681e7005e090402d402d80b2359c259821b1a66139c776802d1a96092c88f405780b2359c251876d0dde19cc3728ec51a76086c69984e7042e34b4259802d0482015a10bc02f0f29024600491a503e2352a018cd3b006202446b28a0d198a03546728d2d005e079c5068cc504b6356405d8059234a359a048c25b1ab201646b38a0d198a0b1c69d40318b5a01646b3825b1ab2128c05d8d4b0afa0a746b28a0d198a1adc0fb80310122356c69684bd1522165c422821700d90a765068cc50256037412d8d59141a331405d80591ace136441c84df094a34cc36987d70dca00bc762802d1a59096e12d8d651a9643bc5a8828180ba03541d5877484b7096c1408d5f1a7601646b3853f01aa07d4511428180b2359c24f82f51ab6129c1818cc5050233bc10d8d3b0e9e34ca140c2f51ab60c0c66280590f0e359a12dca0d198901660e18d3b198a01646b281f50502356400b80bb0dc6096a140cbb10501016602c8d5f0aae04e428b8d3b002e43bc279405986be0162140c0170a0e358c00b80d5141a0de409c8cbd0442175c5cc893b18b62a1212dc22119dd09060958d4a8407082c4fa4163885a170c09f81a50dbe1a5436a816102c6404420380ed0cdd02d610580b48333355c22b418f857a01ac33040dd8406063c120821b01ba0662120cc1104b60374120425b853e0a7412080970469063e1018c0b18420a7c14e82350436063a101c2a3183e30746108203053e0a84140825b14f10a8e1018227054606645068b7713c1066610181cf03320a7433c4241981a303c10182a105460a740f2825b13e6090443640dd941a0372048c02f004a1284254809085c744bc17147e7934a091c43344fb896613ea21cc43910f91d3e2a08eed0e9e23023f2c7e502ba056c68d47e591ea3a223ccc027004600ac65f479583ce46922bfc1a52299095601a8255041608342bf82348cf3095476b810280cb28340324059844219e2018c03100b119e62a280168043008433c45679aba159c699478f860235923c3caa51a750c36548901b06191aee81686ba8efb3cbc3658bc0845b147c116477b84e207440fe47698c721e1a0f0c493195e07823aac7e7132a08c40c9818d1985036e71b83d71dc225741ec8bab0c26186c038807303061e8406d473f88e617dc22b4631894245022aac1ab0aa9183e1b7873e85b7044461c40b38166489a0edc1e10926232c0ed41b3836611ac46a805d147d0afe16d82be821b06c408645d384f2)) (q (ReplayFast.packedGroup 6 0x1fc626889b00fa01645f68291135e03461f588ce80ff00ec293868b043601fa061c35f006a02fc00380570b5a00ec0688501002e04e405690ef2362031481380fb196a075406184c90a32132c63040d186be034403fc035017e001c01d82230402082c062810324c63dd403f837a81a302fc00380570076086c29380c301a20fcc49a8249123903464c58056818b00ec05690ef236208d205fc00700763d7408180a3838a0de4288407f800e015c906824b215901f655a824b11290166459824b1655001e60a807f00fa00ec02b861300b228844ee80a307ce287c83b80070189028e309839f007501fe06a801700fd016605f805901aa01f402b803b0aa6028a05fc0bf00b2035403e874900ae00ec1f980a310a2005c03f8fc70c263b5c2cb9076817f016406a807d00ae00d400380a320ee005c309807e80b3035403e80570b5a091c05f801700fe184c0688035000e0162068c0d5002e01fc309807d00ae16b401d88c3091641dc062cfc70b2e3b5a05fc24700fa015c2d6803b0aa6230a045c43307a901fe01d852b0abe3be41838301009200ec77c852b0abe0bec18384d700fe01f402b8135118901fe2958b85076a0344107862480fb035401d8653002e28e202bc07f00fa136c03f805721de01fc6ab812b084203540b48083011602fc03e8a0d007602b48d880c500ba01fc264814f08ae15ec0c89003204a0804828922a825703540b48093011602fc03e8a0d007602b48d880c501fa017403f817302ea030c07d812b06be46340e485350322318c29b815f04920e4c09d41c980761f840b441918a5e20e2095c1a5052601745ec8f0d0e72038c37087df025505d6618807e82e701fc618814f81aa283401d80ad2362031402e891d03422b440b48083011602fc07e80c301f605cc54f91c7029d05ce05a803a82d3022c06a80bf141a00ec05691b1018a03f402e807f0a8a262462d8c7106be132406180fb08e21ce4370812b15a227dc0a7c4710e621d5c11a8a9f025f17147b0412b80ba0a4c15588a701c502fe05f8ad481f7030c0628091086602fa062c14f12d9030e4638a20817f2cac1248a268123256c567408b811604bc06e808b00fe01f401d906f0966400c10787e28117498c03f807d0076040c29584d5102e2fe4601820f01a101fe512808b00fe0354458824724c62b4a045ca2501222cb401d88b10496091c5948ad3211219541a1905520d62c9453a8ab7136e05a431a808b06be030c8118ef8811726dc55b9037165901f601d807d0116289459680bf1162092c1238b2915a614ac826857721124154835835f0a022c9455b81b9136d02fe0458a2501230354594824921de2b4a045c07d0116035404880c5025602fc07d90ef118e33d40afc24907de2c320a7c333136903ee02e80d501f504ae6ab808a81f724d412490ef1239031602e8035017a00ea05fc08b00ba00d4048803b015a2dcc81280bf02e608d414b40bf8fc200ea048c08b1aae022c02e88e5144202fc04883ef143902fe513805d006a00ec05691b112da288421980d5144618cc80190250402280c1bd8543081902465b9803a8117015c01d864d0a5615ba03ec07d0116023632384648117161c03f407d807614ac03e807f96522894124824b15a63d54458407d807614bc29982a6807701fc03e80d500763d744568a21047a299203fc03b00fa0d0c611807f03a60fcc01d807d0686035447c823d10a101fe03e80d51162289411e8a6880fb00ec03e8c2321fe3d746e1407d80fa00ec61190ff1eba272203ec07d048a08fc438407d80fe00ec02e807d0116308c6e1823f218e2992045c07f0076017403e8a211846433a03fcf5d007501f649a88f9047e239202dc15f06d60f6a02cd077118500ee3e889c0806314a42b1400f80b200c401a800f192a0ff2007c03b006200d44c18a1700b2138c4f28231190a086c2c1800e807700c401a805d002e016405a8983142e016c18183fd13ca0cc42b088270075016e0188035038201642718231041a322202cc05b00b200c417c803500c2053c83681cc80b30164018805b0d36016c018830300b201f462389830062016c50b82f9006a0cc410c8fd900ba226c86c823480fb016c11191230062016c1818561066200d402e8983142e0be45d889e5250a495401d858b0b02094c201407b8142027c4bf89c7133500ee388803b10bd016e018803521fe016c4c189e50469003e018803511be003c03d848d00fd01ee00784f91086258c0f68e0f077a351202dc07d006201ec02d803500ba186c308861d0bb6127425f82fd05ce0cc4646889a80fb00c401a90830fba01f4144407b806200d44c190ff00b6003c2b885730afa160c2c0808b00f641b4030814e80f700d487f87bd00f5022e01a821b050e01ec0da8fa305b6217202dc031006a0d0c0458221043646f4880856105fa2d4c143898300b602342c188ea811b01743f484bf093a085456088548117003c02d898300fe00c401a88df0686003c02e80612232005c04591bd0ac231fc5a9822310860dbc246813109fa114c1e180fe80ff37d46f48cff1a72376c250815901d6228a02dc00f00b615cc1db405b80620eb401a805d0822005c32d400f806200d40078a1700b6260c02c83030d3a02446cd856104060ff43de88270e21016e03f81e51a5e00c40078a17006a) (ReplayFast.packedGroup 6 0x11841d8816b08762be2155c29d02b605dc004847503ca03b40778029179e0aac64083bd06f6321a0f2c40b06920792155c0ef179e0ef414e800906da0c1c5bf9275055632020bbc17702b6002414e846108be0db457c82ab05b62bea0bbc17701dd056e07782d302b605de1de83b917bd056e076815b24da1bc437282cd01dd056e16980ef01da117422d8c9717a605dc0ad84370e562342169c00902d610f421d842101de03b41d3926d000e1bc43728f9905a60ef45dc42d381da03bc0038009053a00a4306860708c20b4c57c8b110a920dcc58643a7801205ac21d829d08c205dc13ac36d15f105ae004829d08c211740b5417781de0ef45e9416b86da2bf2004c45d08b62c74004829d08c2117c22d8b1515fe0dc41b788ad164605ac205839d08b6117c58a846115fe0b944a68a6502ee24cc83b8621129105de22d846115fe117c58a91c5151a05dc3e48a2082d7117c22d8b1508c22bfc17289f11266177459283f11616117c22d8b1508c22bfc17285d904e9002600480ed08b6001c4d9815702b630ba0abc007177100260b892a3053a092c22e845b163a4a8c14e836f0842055c07780ed0c1a181c22f845b0886002458a800716462c9c172816b193a1524250927e82d703b4077802908c2117c2518f4d24fe1b94275816b18f90026221844125460a741b7842102ae03b4077802908c2117c1a2840b074e128c7a686e50cba13ac00482df179e49ac64043a781de0b240bb860d0c0e180c22d8be71916254c1378b4b169e151c7ac85e685b7118422e817b068a2bf40acc3a70c2605620bdc3d7147a0f620b5c00924ed0566308815e81df03b40778bcb02f605640b582db02ae009c22e845b163a110458583b318de0ed42058c6a85b703bc0bd83b705ca05ac07681591796116c6398ead07b20eec16d43b7a54605ae07680ef02f60564230845d0a9e05ac57e4159979611841db854f02b226aa1dbc45b136605660ac8c5e82f705ec948846108be0db457d416b887e05240dd816a81df03bc0bd43b5a4da3b7c5fb40ef86060bd41808fd9075a0f140778b6f16fe2e24938838e81df03bc19983a9a4ea3202077cbdb177a118422e80ef1d660bd45e7417b8f821f141d48bb101da1ecc0ad846108ba0ed41db817b13790ede07687b302b6117422f854f02f6272a1dac15b08c2117422f845b137e27444e682e5103e3f621d4cbb102e10e3e88e8253172103b60768b94869f120c1a7871a86d715b4077838e81db03b41b58ba0873f0b1c1b682aa87271284168437b89423f7493440ed86f60eb43d683c5174e03b493487190bbe0c0c5b6802322510dee1b58fd917410dae1de87ad06d62e841bd8b6d07262e8c1838bad04df09bc5fa439385fa1eb21bdc36b17421eb422f845b06662e8c09383f70e3e1bac3c182fb17590dae3d6830305ea2db45d1833388be116c093840f04a50a8617a829c80e701d403982a0852f118422f845b07ee1c6c38f865d0dd60a5a169c2d306350cc6183829c85df117c22d82ef05550c26506928485df2c2c2a78b0685b70b1c58542cf88c2116c05b839116610b1e22e845f08b62c541c88b1c85730bd417d8c768557118422e845f15f62bf41c88af8854f447412982a3995a0c1c5c442a1982e0c8c635429f800e309214ec0070f850a5e01982de84eb1894870425b800e096c00b426f9de2447212dc7c308c2116c1bc837115fd0956125913884a7118422f926484970dc400b42478d761dfa120cb4d19e6038a118c05d01aa296c02e80d504ee09ac486422f835e4842113c1170d823caa006cc8305f60bf400642199fb20c3a10ac3730a52194c2b142038982003a051ca61143a080c02e80a3042a161c1174215858a4764056805d006a46c415280d50b0e339413740a3815a017401a91b101462c2c06a8b0d006e01744968a1d0406092413b862b07d22c1c06a8a6105de474a101c2150406085e5e48ac8842b43bc52b805d0b5a028c48f4203a1de2b820fac63d0d9215fa0f5c86113560d944da40dd81ba0ea206dc0dd01b5010e06e804283d3037425841e781ba12da0f2c0dd082d074e06e8728839b037457641c981ba2e1a0d6c0dd09e9069e06e8adc834b037451841a381ba12d20cec0dd1459066606e8ec283230374508417581ba18b20b9c0dd033905a65068f9482bf43241c891f8829f03742e785228277255c73c412b81ba133a081c433034e2f647968caa81f721245a640c581aa10aa061c05d01c502fe2c48198817b186c4eb407f923a0154505407d835a06844d94059851e244a02bc1a3034a247402e8898807706ec2238fa320ea007a003c0070076017487f8102807700d405f80570b5a00ec03e805920aa01fa03ec007007602f47ba810280b301f4100805906be02fc00380570b5a030c9318d2506f6370c1f9824b21de22b2061c0bf00ae16b403fc48b00ae16b400380bf1b8609240ea407d80b202fc003803b1fc60df445c807c80b300ec03f8527006a00ec03f8f21017e001c02b805911362fb44624059800e02fc03f8f750076415493180351e420804061805900ae349413e8e4e818731341bd407f800e040c2a2821b00fb015c2d680070206016401a80bf007631940ea8ce5052d016601a80070076030c02c8103018a42444fb4059818602fc0038057007643bc9318f7520aa)))) (q (q (q (ReplayFast.packedGroup 6 0x336003808f119e017443081af054a02944d78593052a18e415191df0dae1b6400587570a3e14744be89ab06da274c11a820b109a221a047c5ad0d8a01464db827b0c66178412d82510356001c8ef86df0e1a1a1429c83cb0a9e26ac12a886103d6188c0508bc5019a1de40358051222e19dc0474255941a3fc40e2837904a9096e0d5800704f6477c36e875d0bc20fac4d7854f135614748c2870310c20d7c5068ff1038a09561a88c4101c24634309805b80b61faa0a8c15104a30fac4d741518cae25b47f890890a9e21844da8415135502964cc805d10c20294026815112da261c5c285ab238a0b5c17f89ab04aa1f4c13c89b522e226da052c99904de266415185ad014a001c31e805d10c206bc15786db0ece0a844d989f120ee0fb44d68239098245fa11cc58f0b69054602e8861000e045c026825b12da09ac12a89ab0a9e255485182e5136626dc31083ed0c5626b41af8bab1429026e1a1811701361ec47cf409b936a09444db896d000e01345a38987013609cc4be877d03a21aac5a4409b837e026c4da825100ba2184003804d02a208e441889b284a306fc675888882a325b47a18307001d026e02e886100c2026c0508199135605441728250847326dc0df896d00ba2184030804d084216c44d981b1068626d465486d113560b948e28629130e3ad44be80b9129a08e40cc815122b9096e4b6825b04f209be4db87d5044d096e02e886100c2013408b82551356153c4aa90a305ca26cc4db86210c5211b4003805d10c206bc12a89ab04b60abc36f8685022e09bc39683ed013625f44d6835d047214148ae40a5800e26dc31e805d10c206bc15786df0e1a1cd415089b305ae0b944d58255067a029402683ed062a10844d686a90b16106449d42a185420a8e13c896c85432f54026805d10c209542a789aa844f26d42cf8227053f045c02e88610f0a0b5c4d9829f12aa26aa14fc367035e190400380a10a3a188c1c0888316d61c3c26086e12426179466889b8853b167c113c1c1044e446a14bc64f190509be12a89ab000e48c412dc6410c8626d442089b284ab06bc00380a104aa1de478e86f90c0219fc4db870720e61e1212ac337017607ac1b18253a23226ca125c1810f69087e23184251d9d07ce68e897316320f8459241f19c4607dc66941e583b6003a0cac4db02ef104c63f416b8b5e0eec69e415b86de0bd417e804911f63ee20abc5c3016d00fe430803f115903be20981350ffe191c2f740ed999e37c469c888d1bd503764f681de8003000428a40d980021d3205bc0011ed501ce000910c8097000434c403380021a7a006c0010cd1002e000873c801316043fd400593ca0652001c3b11c01000600080050006002c0194005800a055c01583bd08be116c09383f70e3e1bac16884a30012000400182fb04421eaa000c00d0016055c00283bd08be116c5c88c571866049c0f883f70e42177c33980010e2d00ce17d87be801b002c0ab800d024e04a45bd400b82ae0cc400587bb001a04a43d7400d82ae00141de802b08be116c38e839280170bf4001c0030f4600240058b7f01b2055c00283bd0056117c22d8c4902520fdc38f86eb05a2128c00b8c8a8017000c0ab8005077a00ac22f845b024e0fdc38f86eb05a2128c12d8c8a800b055c001800518ce1e8c1818fd916fe0f141d440058542055c3e082fd16fa49d463782b90012002c039800518d60d1479a840b18e60eec16783790d2e0262005c157024e117c22d800b0e0100161918005182d002e38f83fb0b66310a002c21b0011000e001800b000a2f8a005c0dd223a19743a284a7000a2f0c2d98f7303e62ee2002c0dd0006118422f845b077a09bc62b812907ee0d3c14b400380160b5c00180050f56070c18540058006002c1838005172631ec5f383bd06650016002800b05ae0024230845d08b6005c04b8093049601741bc80b7167624fc1c890f30b4e182a002c003000a00243d38cb1001a2e2412986f50dfe00cc6498323043e3062019c25500110036002803280070014006800300670c1c3d34003801a283400580090ae600cc3e080030f524a1402590d9058d012e0048a0d250a012c2c685b90b6e06b441c4033860e00360058033001a0eb40768b7d06662f2a076c3ad0066001425182cb0dca19741cf82a68067002c3e080330f7d003600680dd80160a7a006c005000600cc5c4800d07720bba019c4a304a61974372876c801b00245c48b8d01ba2e0a001c46108be128c18d80030de20b7c3728ee880170014005830324461e9a005c0051fb20eb41e28bdb06662e22002c005001a0eb41d9800a801b001400687150de600cc3e08bcb06662df488e830718ed00ce00687150de600cc1808303071d00ce00687150de61f1419987bf060a44743dd400da4d20dac5de400b9fb22f2a002c46108ba117c1d8800d07120e1c002800a801b118422f87150cc61bcc37582dd05be120c01940098012003415580ed01de00a4230845d08be0ec40ad8389070e002e00584870bda0b7a0adc0ef001a0aac00483b101da00a4230845f0e2a198c37986eb22e60b72004c00d05560a740ad8177001211d40f280ef17b60ef4199826f0545003614e815b02ee002423a81e508e603bc1648461068a0cb40d182fd001a05ac5ed8b89024e24aa0b5c29d0012056c1a2817701de) (ReplayFast.packedGroup 6 0x52c0e383c70b123884479815d13ca25da0e3ca3511d2161c61189e50e49052e11980231bde07c417c8e13001e05a44f284e3007a07843148a171c4616cc6ef8dff02520e2c70f83c5039220ac0c1814b0316161c55e41299a7e048c09381c6804734fc6f7812904660c1466981350046377c07582f71c26094408086890e260cfc70f83c51259094689182339bbe37bc70484891a7d089e37b9124843f3a7c1e68e96843b30d484a8392841f06cc24a89a282b7056c187411d8696047485f820d8fd6476a104cce5020e406a0fdc91d126a2144628892a82e71cdc65c832f240a01e40b9403b888e3c14515861307ba0bb401d41eb800e247449c883f1261077648e89390ede24c20acc43b02b1071e01a8cd2834703740074089811238aa0a2d09107a504e600b81a3027244fc10e8a0d028a024c1108d0918b62e642778a851276071a0d1d0ef002d02ae0558119823208ca0a2c145002e283404985fb1732114c89f8457078617d420f41918322068c1874093802e077406a8a0d1fe23bcc1bc81c50c261854188831306a22e6428b8793092228340708c4101260bcc8f78d1683bb0774209864f0c922ce20eecff1002d071e00382351c0501f603e89368087010c4af4107820e14ac0e38135020d071e1fe84e3043e1a42083c1070caa194c2ad8613011e14ac06a81c705ee07740f58013114107ae01a90f310a616fc3f9877483bb041c04781c705ee194c309852b16e235220e3c0350092041c2ad830b1ed200d4024808f020e083c329855b0dfa245491b888b0615041e2098ef9060e04d404784131df20ddc17d8107041a083c4734107811e104c77c830706020124111852b01aa2dc410d8099020e168a0d5c1b10c3d044e0898fc10ef505de1ff803482bf0a4c3bb4151800e34e2096c1d10efe182412f410b89b61dc47e481dd001d03462c187e8819b03440bb80cc820f00140eb852b084a223c40c8ecf023203664fd8b1e81a3136c066d06b169902f63218635102102962f885f702e9026e8e288c4811f035400b84db071901f61bb865300fa4064013407d8ca60ddc06a80171df223e403e865306ee035400b8ef911f2001c42881af0b5a0a945a6914d0dae3cbc36f86d50db61ab404d808f122604f415284c1000e035442881af0b5a2d348a686d70db61ab44728295013e003408381fb03a22414052858f04d10296260800701aa21440d7914d0db61d9c2e0409b91f2001c0e78a91005e029c495408f898216b45a688e5000e023c48281d103f5023e32980d509ae02f42d6801706ee465413486210b5622f410989cf00a213fc91d843b062a24e4809893080fb03544288007035e16b41528b4d229a1b5c79788e5002e0ddc329855d191e20cc28c892b0efe044c0e78905232a09a2028c9e71229009e0138051135e03440358051135e009c1f3825280d725b40358051135e009c2d689b519520fac1f383e3119e26cc4d6805d058221844dc8f5d133246144d5836d24aa108421d808f0b8626c2035c06b133201444d780271eba0f9c4d9406b8546009a028c02700a226cc03580a507e6233a035c06b119e026c0df8f2a80d7009c362805180a201ac467811701363ef2035c05102a2009a028c051014a00d2028c0511332009c05288cf04f6001c31e807d128a0abc36d86ad12da01ac26081fe80d7014403584810306279c1bb8313002e323c8f783da80fb014405288cf10c201544b6406b800e266402880a5128a009c31e88cf04f60abc36e875d0dbe1c34430854f135602841e587b70f7226d40f582510a3a152c80a91850c4608bc27284c3098a0b5c88b806b170a1bd437989870dfe123c2e380d880a3017446780270d8a017446780d5136a009c2d68ff11de6195c4dc80511331009e0d58999019a233c08589b5004e001c096898704da0cd436f873508d601f431f89b707d20fbc4d789ad0b3e16140af847106be11f41b0415f884224ec0af839105d617520d5cc23136d04b6013846b019a233c03e810b136a26dc1f483ef135e26b45c28ee1213a47142c282d706fe26c44d58361137224ec2e1851d21ee22747f3872e819b26dc08589b5004e11ac0968999053e03344d7412d87fe26da085c10b025a25b406a886100aa0d0c467412d936e042c4b6812d130e41a40c188a6825b001c83481bf006a233c1388cce8217042c4d589b70826183a085c0d510c2028401383631332190c4b68741119e02944d789b7004e03361f08226804f26dc4d9802712da12040e3899909b60ddc06688cf01aa21840d4800704ee042c4d5812d12fa06ac4dc8637055e1b5c79781131216261a0d5c4db0af20d4a096c37709b61742085c4db2459009e4db89b3019a233c00389b51eba266414a8641035625b413b85550db61b7c36b868f0d5a1a1436a8d5710c20154128836d0a9e487c4d78421021604b41f289ad088a10ec4dc80171362170c12a825b12fa027c5f8803519b2276c00680270282082212dc35909a60c540e7840503fa0f3c29d800a84ab01543a0872d02f225f483e840884a321844da8641000e26ac0f58778844f16244d640cd819a3d744cc40cd819a446411389af136a190402e8861035e25b488d835f000e14747da898704d6477c1ef87790db607bc64840cd852e26aa047c007011e233c02e8861019a26cc1b382a30c55)) (q (ReplayFast.packedGroup 6 0x1660008933012624e403c89350f3a1e7c42887cd00fa415447c810d17b23d44013842f24820164496407d800201e43e68933012624e44898f75004e34940dc81030402112a02cc0891229002e1be802280033d74003809312720164013891d17ba1b643ab86d71e5e0a4c000885100fa01e449a8633025217ac49885c50015000677a8d57000101f60808d5700fa2142080c4210b6200065a6800080fb001c049893900b2009c2108435125a16c448e8bdd0dbe1c34216893100f224d4327921f24361164495818109222f1418a8a848003000403e8589125901f6049893900b2009c7ae891d052601f40f5400b8016244a03ec093127201640138435000e3d7448e8bdd0dae3cbc14980011aae214400589130b8a0aa2005c079126a45dc5ba807c80033d7402c8027012600041d68939086a001c48e8bdd05261b5c15481eb1e5e171448989cf22ee2dd42a7820111f208ac4954001926e016401380931272001c49680011e8624745ee86df0daa049c005892b020211e423d861503020614765835b062a0b9c80983971261040602c8027125a00047a18127001624ac2a7892f10a2001c0498939123a2f7436f86d50d2a0a4c02b8421087624c40ee876b027e40448258161070a021c18f89650201049e02c8027012624e44968f43123a0a4c0038bdd01760d440b1843b1261002e19b8057123a024c49c8079126a1e743cf800710a21a8c005400180b2009c049893900f224d43ce879f000e0d7c1bc836d10a2491c495851d0142002c48e85b1084210ec49885c3027e1c2418c831711ca1b4459b80530ec21d6c3ae86d50e1a1d5c0008407068229fc48282d7170a24bc076c383057d002e050851d0c660a545ee8779230a3cfc3a1822f0dbe1b5c26284c30a06021c38683411d5619ac336873b06421644005405980f224d44728f5d123a016449690d921f60de41b68937169a21448f1892a80b301640a280ed1eba247403c8935000e049c6ab86b510a20d7c4844127828a03b47ae891d11ca01e449a8007126e132c0938762828b0eb403c814d126903b61d68079126a01640a280ed029b1474495836d0a9e1ad44e74145875a0d7c35a82f100f217f435140599eba2474049893900f224d40998b4d01c62144327857d121643e47f78839025610844988ed100b204a2076c079126a0eb47ae891d11ca001c0768851035e1f2c3a183df0dbe24dc342870d0d6a0db449580a106820b5c7ec894a824f06bc42880ed941a27ba06dc09312720a3c14989130586009a04dcfe311f1024e2c58079126a23942c389370996498c5a6891d000e1bf4800802700ae07d430486450e863bcc351407d84023d6c47c4079982a090403e8933123a001c78586df0e6a190c03c80d510a206bc04989150dfa026c0448471148204c41cd40898112250204dc07d01261bf464f80790119024e03e8933123a001c78586df0e6a024c4a183f50c9a01e433a4093923a01f4499864301aa21440d7809b012611c41af8363125614a491c409b8b3e19342e685790fd205d2049c939128210bc496808987220bac04d407d80f2024c85e407980fa136c03c407d89b62474499864311ca03544288007126e2d345cf86db0ece135c03e892b06c618ac48a86fd0112026e4a081c721bd022626b84c10472053a03ec36f126e24cc47284c1123a245404d8bed120a3df447c802d00920134523407980fa2472035c0550ef100b60168051800e008c01cc301007100b61af8b5100a200b47a1878b169a3f640a8830500d62d441e0814d049a049c03e402d805a01ae17b8050805b0144182813501aa01441828b5100d60d7c00389150dfa08cc5208933005a333a035cc1501aa09042578fc717d1014609880070072008c2b0805100d601e444d84e3026a0be462690d306b647f400740799fb200e403583c724a901ae01a8039000e008c7ec8051026215845a885a9126e1f347a1874b24762474013893905260572028c13100721584003802300ba283407090911fb20c440288bb10b520d440a2815d21de318c49a8027043608d4173839701123de44344051941a01740038b510b5224da01ccb5102620c0c17a80391fb22ec41e28051230e05ec0f4895d07b2186c310910100f231c451b832906f9014609a805100d500e67ec82f506062ec401c85b105663054877831d0c2a1a1c1be4039800e04d45a885a9078a2ec4041813101da24bc8c380db103e0f6401c9071001e238a076c135000e16a449b8b4d07ce03b2136c7fb1f1106b624881ad083d00de33d8036827322445468367151d04c6209813880d7001c098817100d509a61de8150843b128410e425f81aa04e20c8c5bd0321096e24881d90a15095626b849c8427084c1434089867202220efc04909660354890810703bd09360038cce825306bc126812884a316848e1875f2346409c27d8f64815702ac1a541c78baa2da2094c637055a1b1a031cfd90b120944182830300c604a47ec83c7141a071c44d8253a4aa00d20e3c3050606071a031c303060a070c2b08303060a070c0318b2884a33f6418182f9141a09440d2c18d030a138c0d242518b0634c2119d29b0ffa0e5450a41f1800e38120e4c0070045071e0e1856082bb379c2d98e048297119c2ba41299c9e16cc74240239a7e08cc0118e23025237bc6ff85b304a2) (ReplayFast.packedGroup 6 0x1b342cb90f50f0a2c1a018c05b07fe2b2450e8b0b01722c44079810d023e1934018808f15220144187411f80ba22a4089cb0d24be2794013410d943a016c07980b916222c2c1ff8ac900ba22a426d84d9161a3e4c92f8f83004d03ce585805d1152001c007820319c2136c5458b0d133a3ad40118c0514c102e62c3805a81130174000405b800e02e4011808901aa22a450e83771616016c18382fb0aae03cc02a800106862b240a6862b084207cc08b90771f0641c401b40f381aa22a4003802306ee2c2c0d88b0f06de2be478e8ebd0dfa1b741a18b9f1591016e04480070172008c1bb8a1d001e016c01e82fd006a18a40f9405b943a003c0e7808901aa22a400380b900460dbc57c8b0f06ee2c2c02d80f300aa00041a18ac9029a18ac5cf86d703e63cbc08b80a71f062984914803681e72c3c003802306ee2c2c31d836f15f203544548cd70dfa16cc1a18779159102e6044835f02c2022402d835f01aa22a405c8af90062446450e8001000e01542b1852b14c21494260825502262a2c7698129124102e602d8089042a00c61af80d50062292a044c0b901e62c2c044899c81e702e41af805b191a016c50e8b0f00022c341f58b0701e6153c57c40f3882a3fc445440b981e602e4003802306f20db42cd40f380b603cc15a8ac881e7017445480b9000e008c5868baf029a461413a40b9800e2c3c5868639143a2c2c37e805d115206c405c8127159102e637e82b500b7043402d80b90dfa017400e80f28173016c0868baf161a28740038657159203cc00087730a3a02e457c405b821a18543098b0f06be047c32b864901e600d400083eb160e2c3450e854f15f2105445483510a8a07148c68c41012e016a08fc35f133a474c02e928d00020b943c6410d8ca61bf432980d50c8e2c2c32a8ac9115206bc50e8b0f173e1b7c39a811f1496184c086411f8c2618bc003802308e207cc37e8037022e1b0423b410da14607ca079cb0d1592053402e88a9175e461457c8613161e18f400381af055e1b6c3b390a3160e164c2da40b986da008a00ec007115228745868c23161e02e453086b901be027c54587610eb21a14797856b045a00040e781bf003902e6003802301720db432b82b50b3502e6587800700462c2c1be83f3017242cc00081bf03e60aec086811f1f5a045c0cc8fd112a23e2c7c180f282c304c42b04111822203d20adc15b062504060c089f8808716bc0b58e0c803f040401a80610382010c09b801e808704041838035191a1854309862f223607044f28f4305fe283402684c100322854021882907f2008c07d802710e6059c0ff80570d5d010e00c80350966118c7c980428273279401a4101941a040462681610272058c139826b21a205dc0c341638202283401a8c4d02c204e4183889b05fe434c0b181d1000e013426081fd0d561b2c87a8171022e138c8054171962e22ac1b38b1482c729945338367110905860808a0d006a0c1c44d82ff21a6118c6708b1321a6118c1d24101800e04020aec4e31a610556050851d0355053e04a806c829b287413c8b0e8293004c0eb8814828b23c40fc4003800637e209ec69103cd02de09e85c5016d04a67ec819a824f09e42658743055e1824364411f892e124c28787468237003c12e410da38a0df2080c3070045037e31c88ba81b700a436140af8bb6084a02bc1a100ad026e32085548127001c127408988d60cea03cc6110ac50166869859709a5002e2fc8a33078629341d080f08003000400389330126002c86f8059123a24e4013829300f224d492f88511ff60d7c62e807d122a24bc5ee86d71e5e1b6c36688e50112229c48282d921ea16640be81cf09a10226506918c80fb2834057900b0236047c106400b800224cc03c800b01123172005c0931272016448e809b00160a3c489820b11f201f400084c9126601e449a879d0f3e4974086813310a10226000807901121f3204dc07d00b22474000893300f224d40038bef1ff6214462e8089836e02bc04b80de80fb108403e808302e101f6049893900fa178c2f28001126625040a4842107a6001c02c891d000224cc7ff86d70d9e1b7c342800b0402024c49c8079126a21443e68155053605e404d88f880fb002c02c891d000224cc049893900f224d403e885101b60a3c04489130106082c1d788f881b7000403c807d0f9a214404989331282036c041808881b7016448e80011266024c49c8079126a001c7ff829b11f21b5c3678b030c0a002c1008633184e05e404dc28316ea244a03ec1b700fa001c02c891d000224cc049893901b63ffc36c8757099201e449a8633200e18142f44089884205c2005c00100f2001c0448c630266002a044c089000e026c0db80af01be0dc401140df86be283406f409b812624e402c891d01360a3c0a389128137000403c8851012624e449a8059123a24cc0038fff0536026a044c059123a000403c8935012624e431980830112025c42887cd0202049c5ff809a824f020c0448093127201e449a80970202214400089330bca1e9404d410190a201640008933012624e403c8935000e24ac0fd90810bca1fc2044c08300020164264891d126601e449a8007011224ac631851d1802401c06d88508113020c000893300f224d47f188f9075e025c4284059a1de016203ec001126601e41af844918b9))) (q (q (ReplayFast.packedGroup 6 0x18e876841c8057018c0108d831c0a379c6fc83bd0056087201ec303007902b628480ad01de00d2056c509015a2ec400281de816b04c48de81a2815b04c424c8565026203ca055c1312201029e0d890851e39024e1e480c9002d022688c803480f30c140b0404f8262194c77c402999fe37a4014804e80d3187403c404f9bd637d45748de88033006441440458036072201cca0d0036038201bc5a9000100960038de9199e37dc24d8db4803b0094168401b803600742c3858b00720de4506805d061e011c2008ee705da3f54007401d80363d542c3858b02660de402e80d50982339414080b8803704cc013801b144e024c1af8433003a0a4c01b401d803a2f2400d8a0a803b024c00d801d144a43bc02e9032803b006c1bc805d1486006c099837900ba0074149846e803b0a9400d8093144a04cc1af805d01aa0fcc464808b08661f3c7fd823b003a0dd4022401d86be024c02e8133003628941f988c917b21cc43ab8433025e0072022d0cf11c100de0038ffa803b006c06a8a228037024c099803906f228341af805d01aa02ec022822521de235400e803715ea24944d288091016144c044801b016a2aa200dcbd90e621a4c0dc8f0f0206006c04180db0f3203dc66e804f00d10226877805d01aa08c40e585a1029204644534037800e007404990ef026601741bc835f0112437c01b83f30b120532044c0ab0c5500760038093008a43bc099805d06f223541af8371003a02b4044827721be3fec7f480a70b2902b64ad8fe90a3a2b1a044c01d000e04cc02e8379008a43bc46a80ad06be0f7c8ef85190db6306c11b401d86e2001c04490ef012604cc1bc8a0d06be017405f801d023e29d407c401d825207dc2c4801c817f28340038371011243bc049813312b62b4c08f81f7017e3352053c519204d022602e800107e6024a022c09302660de41af805d008a18fc04480a721de235406f824901f2049c0a6c37914e9037e31f837906be017446a895b08e21ccc3ae835f00ba037c1f98ad2814f0224022809302660d7c02e90ef0252256c02e835f0266024c022808921de04a41bc88d50c7e11c4399875d01be0b8413e85f315ee08fc0aa80a708d1037e47b80df124d04a6124827904ee23fc46c8ffa811305340448128814f147c13f863f06be11c47f4872f03da3cbc391822d014e08a40bc82010cce45dc8088acc82ab2f64398875708660a44097414d86be024c022814d01f204a65e48a5506be024c022814d0c7e04cc02e83791792235423887330eba04a478b414d82660de42c48036825313040ae40ab80ba03547fd82770a6101160aa8bc9012604cc022818302ba0bec910837906be017409481bd015609dc00040ab8116009a022c1551792024c0998a0d06be057417d8045015608c40a683ef02c7162400b404582aa057417d8bc9012604cc1bc8a0d06be017406a8f7d04ae406c1718251008a316c0418163095a04a413b88d70206245a0b1c35f01aa2d140a6415d807228344c0800e82ab024c099835f21de017406a81cb029a05540ae808b07e62d920aec3f313a905561f98af2829b017406a88d712c2022c4924093a1de0de4567837901262882044c2770111024e1b8814d0266022413b8249012601741bc88d506be2bfc28e83df023f13041bc813300722834101830f1f76165c7dc819f152a0464276811f1be5024e1bc8acf02660534049824900ba0de40ea409380ba0de447788d506be477c36e875d06e2024c510414d86f20354591412980ba03544b08b5b07d22d8a08fc3bf006d03462098a96815f099c63688a720e2452a034c069212e2e7201ecfd90272285c17c8583060a04a430d861d01a2420c05787f3093a12fc01e910f04160a12068c3050252184406882f9078a186c1eb80630b16160c2c4811f009a25e402f899304221c4457881b3140201740ae885f114a226c0aa8127043e2b5a094c129049600d2094c3c5078e0a2420d8a0d0b16018c18283c7023e162409480d10e2208444c981b300be2bc44bc82f90b06069469888a511363a84093816e81a3070c068855c82530c140b08658823f0f1c1294113813e0914418410d8fca35da082c01f026903ce4098cc6817335cc48f88d506be0dc41628a6d07be18241ef855103ea0412051c51d1e4e405204dc1e31a61016e0d4805a811f06c43c4407d86e201f202dc09f0f2101562ff86050a9901461bb865309b6328c2ae403186ca3c7200bca1d000e016c028801707fe2b2402a8b0b01e600c40e7808f1e161b6c36680b91622026c5458f8b21ea3eb4583409b80ba22a42d092350225023e1358fb5151501561ff8ac900ba22a488d8fb506be2a2c1358054802f014450e8007006a000400b8f5d159209dc6674055800e008c1bb836d120e2c3200bc001006a014450e8017159209dc126401d88ae00dc66a4017943a016c5e48651003a136c1028017021500764ce801c80a3016c50e805100020154454821700b62874028800100aa22a46ab80d5161a028c026809b0dba1d74047820304860d7c8e9918d12aa034a047ca1d00a2000402a88a901aa2c3404d86d71e5e028c112805b1aae013400381cf1522029c57c8371231a0962028c04d00b62874003805d07fe22a456481af0062193c88c8c8322363ed45868af906be2a2c28e826b23be0f7c36d81ef0406) (ReplayFast.packedGroup 6 0x1c6fb802d1bd2128c1268013075a14e400e86e90ea2086c7768db4805f00b40ad40139fb2004c09a83770df9004e024813500d2034401786530f8e0374009807d008211fa017c161005e011a012c15f004d006600c80071bd1006601e824c802314b427f400d80762b4c0068acb0032282c008803100024464568803b15a6132c0068acb0b2600cc07e8ad5004a001c022843b24aa0d7c1b68ac7014214740518b37062a1d648078073153d01160068acb00762b4c2c980110062000488c8ad1004a001c022836d009629f43c08059021e2954313851f048d012e0088031000207047fc404580662b5456685c3002200c400089e506aa282c88c8ad100762b4c26580fd004e015c0068acb100200940038ac701aa0284368851d01461da4029831706321d843ad86d50e1a1d5c8eb834114fe03b201dc0110062000488c803301fa2b5456889e5004e015c0068acb004a193c7da8c8314fa2b1c14c810f0b32028428e803b0ab22b3409f8156807700cc56a8031000200447da8a7d053200943278c83158e02840068acb021e2794013805722322b4428e859901fa02dc54f8a8702a61152019c031000200345658011058201ac00b4031801a2b2c1f58ad302c600344ef401987c6005a006c00d00220094003854f170a2b1c16b803315a60064000911915a2035450584230c450066018801700660062018c00d00223b841bf8b8505ae153c5638031004e00940ac858b159a2b548eb87270e16188c56883c313cd00ce0068121114d00c60068011004a001c4f281bb000206a40188b850d6a0b5c1af807f238a12045638c3d15a100c64f2800115a600c401d801080630fc400b401987e22b4a006ca7d00220094505804502b22b3400c800100fe038c0d4810900a200340198a5500621a0433f86cd00961b3c56a8acd004e0154100820b209e2a7a025d0fb1e0a1a845698615031a496487840318032000450580e3004a29f40848011008a056403f81a9159a00cc52a800700620d7c78e854f158d00c60088025000e01645638031009e2b42019c299000e027c04280cf06be4364013813f0066012c35e86cd0175003653e8019000204240718a0b004a020c0068a5500b60216340867f0d9a3cbc05d400d802201140ac801900fe009400081a90106021433f8a7d02122b3414c8087158e0284006813f0282009c54f81bb088e42c2043c54f002102160128007018e032c050835f00b22b1a02ac13f14fa0a640128723001a404c050831510c62b1a028c58b00890066008804500a22b4c5058bd5009a0062028c6b324cd0116505804500222f540268089003e426c00c8ad2808b004400b80010a9e2b1c09883f115a600940d480e300fe001c01a805115a2035461e804505ae130410c4019802227940138057004a44642a78ad10da22b1a008c05515a625d400c8acf00aa2b4c31d8011002a2b1c01280db039206c400381351186013417e8139022e3c7401385051d7a2b34399903c80ab282c07c80118032004409a401980022b3c1f7801700020fcc2c48ad28023282c5678ad101de013401288011006001c125801910ba2b043ee80e9004e02445dd8831010e021404e80a10cca00443a98705016601540498acc80ab06c431f84710e661d743978723084e404c30285c900aa0adc263850c8167063c8a1851b056d024e07a8399073a005c1f08aca8123009c5678421086202442149041002d006607781c909c6092c50580ef15a201340128acf036200e417e8019030606d4049894d06ba295459f8b8f14f9024e013863f004a0c541938acd0852109c08985c30b96295456a86ed153d006617e83030072138c1258a0b003e03bc568804d004a2b3c0d88a49033229f45c78a550a6a253400c80b306523e2c24984bb01ae230c04989e510d6114a06dcae5002a036a035c58707c62b4a022c02515a2282c0918415008a2b4c2c380fc808b0004022802500fe489456840458c9601140358a2280b708f402d410b82623f32081c131237903962788172817708f4096407b80f6031203fc07f0049017605d81b300ba039200ac36f002903e6326813119e6042a07bc161005f00bc083825700f300b4024402f806a04c409a82ff02fd005607c807901ee00bc00a8048805f045c7e3900a802b058407b807901f214a400a830d005e49243cb81e1015103de07c816105fe2fa42948a15030a04da03cc07901f23f1c07b8be881f3058401681310c1e14a400a80350412012207bc2f702c103ce1a1803480bb06bc02e401b80360692077c01b030d039600d820e81c3006c25740df8036301a020c01b008100fe00d803e81b7006c48040d58036059a069c01b032d032600d8928818b006c42f40c38036226a05fc01b189902ee00d84948173006c94240998036448204bc01b229101f600d809880db006c456405d80362192022c01b115d00e600d837c804b226400dd0ef141a006c070821b01aa01f405d804523520174631806d007202e400380450176035404b836104be28347e5802480fb01f405f80bb074502fe5a880bf017601742c480d2817f283400d927a80db283400d8207018a030c05f811d04da0d5c1a68a911e222dc403640c58176031402240bf8036169472b81830a2102ee6ab81c5141a006c1a8908b231a424407289fb0fe902e6003803d0b51)) (q (ReplayFast.packedGroup 5 0x1d40084027887a17ec58d401380260412011c0130755007e00980c2802f004c05f4005800a32ca001c0050bf602e435f80050172000c2488521002e17ec1114017802e17c41448996800700142fb8003033a1274192836d1965005e2fb8003014a17c44f6858b0ce2001400b843d08ea0db4113826101c9005e00988230071004603e82228007004c1a390a1087a00e2000c0030b160002005c0130071000e0018001075a086c110807d013202e4033806f00e2420c003800b1eba285c15882b30306184c308826700c6076c49d84531c36350c6f08df319aa363415e86168017004c00582e903b604d400f802b03ca25e2001c0010b06162410d80951eea051c00180070022005c0118077006d008e0b68034802f004c1e38441088e073456086590fb61f7c01a819103a6137408d4011802606340c28b211932111c1e1801b0cb2078c06f891a80071e84465814303260362000c0070436088400080030bc200440108db709ce3f643ec8df88023086c00192631f4e001411a40038006086c0148027002e00442289177046a308c08082b08023004c01480270022008c001821b02ca113406189f913ca0cdc920814f0059004601380290006086c110801113ca002a016c0e30101005e0138bb1002e00841de8df8804f009c00b4029802e000c16a8043089a102c0a240118026115c227873f0be200e404b809901fe004452685730ff6069a001c0170006009e7ec80428007000c005c035006d000e5d88f5d043627940e0813500c2002c14282350005000601381351a8e33646fb81250001009e01a8027007a3842013cd471bca03ac09183bd00260b244ff8c79003e38ba00ec01f0027004c00ac007026a00da009c035003a0c1c055923500c203cc00a82fd060604e4044804d06be004c29c8007001a00b40138647011a042c47680b501f600a2016caff00da2c9451080a104f200ba013c027000e057c0168a2704f22cb2016c0270c56022c01f80a716090076058801d1eba03dc1a18914803b058400a802d0112007400681c909b6034c09c805d000e453436d84c1019201340c4402d805a01e418981070335007618384db003900ce1318064806309a400c402f800e2c9437c806c8027065400980350436004c00a8089027200bc183830505fe07241a18107000e066c18480e106d100be00980350686004c09c8089002a02b4041802f09c6092c0b0835f06122f340818fe505161074003893b0062380a017c01302720224056807d0612115c2298071005d00c64c980c500f602f4047402f8206018a009c1950025007607081c8802704d4016802f002603340ef40138262) (ReplayFast.packedGroup 4 0x2a000401a81510246001c26680088003000401e8131000a16b400d800d00463b9c00789e504961ec413288df149204548188c55101a076421281c108ce002c42e8111000602bc83883990022264c2d981f0802316b4008827902de16cc08680c08007000c4f540118b5a16cc1f38b0912e207c41468a04801f05a4019400d800a16b450b8780800b285c000803d026200d44f2824b000a09947da811511be32bc01180a918da3b9c12d9031101a3e740a5800b10ba00340019070801b03a402f802113f629d409d400b8652002c8a74005800e00143c08035049600f44a7880d13d201844f285890b0e04f4007818b1bf200346ee400f807a1cfc021400d89120082002c035000204c4006857d000a003c0958222801b00d45128013001d002602681310062054400c89ff003a13da002c0050b0e289a002c005002e2794006800912d50036003801102be0032008c0051426002600289e5000e005c0128a20800b15f414e85e122362a1c4f2858908aa193c0e080f1001200142dd81ad060e1a32004c83901cd00162ce81c1026e27942f08a870b12115409a824b10ba0cac20f40038b02001420580110006072400f8009064a029433884b9013500160028011804e10f48ae90010bf6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27978 : (runProg 6 (evenMask 217) (s27978,get4 s27978 0) p27978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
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
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h38 h44 h82 h86 h88 h90 h100 h102 h108 h122
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u122 (R u90 (R u82 Z1323 82) 90) 122)
  have u92 := (R u122 (R u90 (R u82 Z1329 82) 90) 122)
  have u94 := (R u122 (R u90 (R u82 Z1332 82) 90) 122)
  have u74 := (R u122 (R u90 (R u82 Z1334 82) 90) 122)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s27978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4517 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,(R Z5247 u84 84),Z1023,Z1023⟩,⟨Z2312,Z6264,Z2312,Z2312⟩,⟨(R u63 Z3234 63),(R (R Z7516 u88 88) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z244,(R Z4783 u84 84),Z244,Z244⟩,⟨Z1452,Z5602,Z1452,Z1452⟩,⟨(R Z2505 u108 108),Z6579,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3394,(R Z7706 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R Z483 u26 26),Z4964,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u100 Z1856 100),(R (R Z5793 u38 38) u102 102),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2753,(R (R Z6948 u88 88) u94 94),Z2753,Z2753⟩,Z3666⟩,⟨⟨(R u79 Z742 79),Z5095,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2084,Z5996,Z2084,Z2084⟩,⟨(R u122 (R u90 Z2998 90) 122),(R (R Z7308 u88 88) u92 92),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4628,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R (R Z5281 u38 38) u84 84) u102 102),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2348,(R (R Z6358 u88 88) u94 94),Z2348,Z2348⟩,⟨(R u127 Z3257 127),(R Z7548 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4856,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5655,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z6632,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,Z7827,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z557 79),Z5006,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1896 u38 38),(R (R Z5810 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2820 63),Z6998,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3732⟩,⟨⟨(R u15 Z759 15),Z5143,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2128,Z6063,Z2128,Z2128⟩,⟨(R u127 Z3051 127),(R Z7350 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4088 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4720,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1190,(R Z5308 u84 84),Z1190,Z1190⟩,⟨Z2381,(R Z6454 u92 92),Z2381,Z2381⟩,⟨(R u63 Z3273 63),(R Z7614 u89 89),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z366,Z4892,Z366,Z366⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5704,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,Z6727,Z2647,Z2647⟩,Z3546⟩,⟨⟨(R u15 Z634 15),Z5034,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2002,Z5838,Z2002,Z2002⟩,⟨Z2872,(R (R Z7089 u74 74) u88 88),Z2872,Z2872⟩,Z3773⟩,⟨⟨(R u79 Z791 79),Z5173,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2167,(R (R Z6122 u74 74) u92 92),Z2167,Z2167⟩,⟨(R u63 Z3126 63),(R Z7424 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4168⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4759 u38 38) u102 102),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1387,(R (R Z5474 u38 38) u102 102),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6500 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3321,(R Z7650 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R Z402 u88 88),(R Z4925 u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1788 u36 36),Z5736,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2701 49),(R Z6826 u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3619⟩,⟨⟨Z694,Z5055,Z694,Z694⟩,⟨Z2038,Z5869,Z2038,Z2038⟩,⟨(R Z2908 u88 88),(R (R Z7122 u74 74) u94 94),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3831⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R (R Z5213 u38 38) u84 84) u102 102),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u44 Z2243 44),(R Z6156 u74 74),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3177,(R (R Z7497 u88 88) u89 89),Z3177,Z3177⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4541,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1048 u22 22),(R Z5257 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2319,Z6288,Z2319,Z2319⟩,⟨(R u63 Z3241 63),(R Z7524 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4807,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1496 u89 89) u94 94),Z5607,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u49 Z2514 49),Z6592,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3412,(R Z7727 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z518 15),Z4985,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R u100 Z1865 100) u108 108),(R (R Z5797 u38 38) u102 102),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6968 u89 89),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3682⟩,⟨⟨(R u79 Z746 79),Z5120,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2105,Z6007,Z2105,Z2105⟩,⟨(R u122 (R u90 Z3007 90) 122),(R Z7313 u88 88),(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4648,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1151,(R Z5288 u84 84),Z1151,Z1151⟩,⟨Z2354,(R Z6372 u88 88),Z2354,Z2354⟩,⟨(R u127 Z3261 127),(R Z7554 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4869 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1628,Z5660,Z1628,Z1628⟩,⟨(R u49 Z2598 49),Z6647,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3501⟩,⟨⟨(R u44 Z581 44),Z5011,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1913,(R (R Z5814 u38 38) u102 102),Z1913,Z1913⟩,⟨(R u127 Z2840 127),(R (R Z7054 u74 74) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3739⟩,⟨⟨(R u15 Z763 15),Z5147,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2134,Z6080,Z2134,Z2134⟩,⟨(R u127 Z3062 127),Z7359,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4733,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1200,(R Z5312 u84 84),Z1200,Z1200⟩,⟨Z2390,(R Z6459 u92 92),Z2390,Z2390⟩,⟨(R u127 Z3293 127),(R Z7630 u89 89),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z375,(R Z4904 u84 84),Z375,Z375⟩,⟨Z1712,(R (R Z5718 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2662,(R Z6765 u88 88),Z2662,Z2662⟩,Z3561⟩,⟨⟨(R u79 Z648 79),Z5039,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2007,Z5843,Z2007,Z2007⟩,⟨Z2881,(R (R Z7104 u74 74) u89 89),Z2881,Z2881⟩,Z3795⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5177,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6130 u74 74),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u63 Z3138 63),(R Z7434 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4767,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1393 u89 89),(R (R Z5479 u38 38) u102 102),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6536,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,(R Z7669 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z406,(R Z4930 u84 84),Z406,Z406⟩,⟨(R u100 Z1798 100),Z5741,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2717 49),Z6865,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3635⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z5061 u84 84),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5890,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2912,(R Z7130 u74 74),Z2912,Z2912⟩,Z3861⟩,⟨⟨Z977,(R Z5217 u84 84),Z977,Z977⟩,⟨(R u44 Z2249 44),(R Z6164 u74 74),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3199 u58 58),(R (R Z7502 u88 88) u92 92),(R Z3199 u58 58),(R Z3199 u58 58)⟩,Z4456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4596 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1057 86),(R Z5262 u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2330,(R Z6306 u94 94),Z2330,Z2330⟩,⟨(R u127 Z3248 127),(R Z7529 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4829 u38 38) u102 102),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1510,(R (R Z5623 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2530 113),Z6604,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3451,Z7752,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z539 79),Z4991,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z5801 u38 38) u102 102),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u86 Z2783 86),(R Z6978 u92 92),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3694⟩,⟨⟨(R u79 Z750 79),Z5131,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2110,Z6019,Z2110,Z2110⟩,⟨(R u63 Z3019 63),(R Z7329 u89 89),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4668,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1176 u88 88),(R Z5294 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2361,(R Z6388 u88 88),Z2361,Z2361⟩,⟨(R u63 Z3265 63),(R (R (R Z7567 u89 89) u92 92) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4874 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R Z5674 u38 38) u102 102),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2623 113),Z6667,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3517⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z5024 u38 38) u102 102),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1920 u102 102),Z5819,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2849 127),(R Z7066 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3759⟩,⟨⟨(R u15 Z767 15),(R (R Z5160 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 Z2138 44),(R Z6106 u74 74),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u44 Z3088 44),Z7381,(R u44 Z3088 44),(R u44 Z3088 44)⟩,Z4120⟩⟩,⟨⟨⟨Z152,(R (R Z4742 u38 38) u102 102),Z152,Z152⟩,⟨(R Z1205 u22 22),Z5451,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2397,(R Z6471 u92 92),Z2397,Z2397⟩,⟨(R u127 Z3297 127),(R (R Z7637 u92 92) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z379,Z4914,Z379,Z379⟩,⟨(R Z1736 u36 36),(R (R Z5722 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2671 u36 36),(R (R Z6795 u88 88) u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3595⟩,⟨⟨(R u79 Z659 79),Z5044,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2019,Z5850,Z2019,Z2019⟩,⟨Z2888,(R (R Z7112 u74 74) u92 92),Z2888,Z2888⟩,Z3813⟩,⟨⟨Z922,Z5183,Z922,Z922⟩,⟨(R u44 Z2193 44),(R Z6136 u74 74),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3153 127),Z7450,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R (R Z4220 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z4775 u38 38) u84 84) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1402,Z5496,Z1402,Z1402⟩,⟨Z2478,Z6548,Z2478,Z2478⟩,⟨Z3357,(R Z7685 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z447 65),(R Z4934 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1808,Z5749,Z1808,Z1808⟩,⟨(R u113 Z2732 113),(R Z6894 u74 74),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3642⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z5067 u84 84),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u100 Z2063 100),(R Z5960 u74 74),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7155 u74 74),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,Z3873⟩,⟨⟨Z987,(R Z5221 u84 84),Z987,Z987⟩,⟨(R u44 Z2258 44),(R Z6240 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u122 Z3209 122),(R (R Z7506 u88 88) u92 92),(R u122 Z3209 122),(R u122 Z3209 122)⟩,(R (R Z4480 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4612 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1075 u81 81),(R Z5267 u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2343,Z6327,Z2343,Z2343⟩,⟨(R u127 Z3252 127),(R Z7539 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R (R Z4850 u38 38) u102 102),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5648,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),Z6616,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,Z7799,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z550 79),Z5000,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1886,(R (R Z5805 u38 38) u102 102),Z1886,Z1886⟩,⟨Z2806,(R Z6986 u94 94),Z2806,Z2806⟩,Z3706⟩,⟨⟨(R u79 Z754 79),(R (R Z5139 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2116,Z6038,Z2116,Z2116⟩,⟨(R u63 Z3037 63),(R Z7336 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4688,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1181,(R Z5299 u84 84),Z1181,Z1181⟩,⟨(R Z2373 u38 38),(R Z6416 u89 89),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3269 63),(R (R Z7578 u89 89) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4885,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5679 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6713 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3536⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),(R (R Z5028 u38 38) u102 102),(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,⟨Z1978,Z5827,Z1978,Z1978⟩,⟨Z2859,(R (R (R Z7083 u74 74) u88 88) u92 92),Z2859,Z2859⟩,Z3764⟩,⟨⟨(R u79 Z787 79),(R (R Z5164 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u44 Z2147 44),(R (R Z6115 u74 74) u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u122 Z3108 122),(R Z7404 u88 88),(R u122 Z3108 122),(R u122 Z3108 122)⟩,(R (R Z4155 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4749,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1341,Z5458,Z1341,Z1341⟩,⟨Z2401,(R Z6484 u92 92),Z2401,Z2401⟩,⟨Z3316,(R Z7645 u92 92),Z3316,Z3316⟩⟩,⟨⟨Z392,Z4919,Z392,Z392⟩,⟨Z1782,Z5731,Z1782,Z1782⟩,⟨(R u100 Z2681 100),(R Z6804 u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3615⟩,⟨⟨Z688,Z5051,Z688,Z688⟩,⟨Z2027,Z5860,Z2027,Z2027⟩,⟨Z2899,(R (R Z7118 u74 74) u94 94),Z2899,Z2899⟩,Z3826⟩,⟨⟨Z961,Z5192,Z961,Z961⟩,⟨(R Z2237 u108 108),(R Z6144 u74 74),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3164 127),Z7486,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4240 u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4779 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1412,(R (R Z5589 u38 38) u102 102),Z1412,Z1412⟩,⟨(R Z2501 u108 108),Z6560,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3376,(R Z7693 u94 94),Z3376,Z3376⟩⟩,⟨⟨Z472,(R (R Z4957 u38 38) u102 102),Z472,Z472⟩,⟨(R u100 Z1848 100),(R (R Z5789 u38 38) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2743 113),(R Z6920 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3651⟩,⟨⟨(R u15 Z732 15),(R Z5072 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z2074 100),(R Z5982 u92 92),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u122 Z2992 122),(R Z7170 u74 74),(R u122 Z2992 122),(R u122 Z2992 122)⟩,Z3879⟩,⟨⟨(R Z991 u18 18),(R Z5240 u84 84),(R Z991 u18 18),(R Z991 u18 18)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6248 u92 92),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3217,(R (R Z7512 u88 88) u94 94),Z3217,Z3217⟩,Z4496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4519 u38 38) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1037,(R (R (R Z5249 u38 38) u84 84) u102 102),Z1037,Z1037⟩,⟨Z2313,Z6268,Z2313,Z2313⟩,⟨(R u63 Z3235 63),(R (R Z7518 u88 88) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z247,Z4802,Z247,Z247⟩,⟨Z1471,Z5604,Z1471,Z1471⟩,⟨(R u49 Z2509 49),Z6580,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,(R Z7714 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R Z484 u26 26),Z4980,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u100 Z1857 100),(R (R Z5794 u38 38) u102 102),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2755,(R Z6952 u88 88),Z2755,Z2755⟩,Z3668⟩,⟨⟨(R u79 Z743 79),Z5101,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2095,Z5999,Z2095,Z2095⟩,⟨(R u122 (R u90 Z3001 90) 122),(R (R Z7309 u88 88) u94 94),(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4636,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R Z5282 u38 38) u84 84) u102 102),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2349,(R Z6362 u88 88),Z2349,Z2349⟩,⟨(R u127 Z3258 127),(R Z7549 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4857,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5656,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z6639,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3467,Z7849,Z3467,Z3467⟩⟩,⟨⟨Z565,Z5008,Z565,Z565⟩,⟨Z1897,(R (R Z5811 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u63 Z2826 63),Z7018,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3733⟩,⟨⟨(R u15 Z760 15),Z5144,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2130,Z6067,Z2130,Z2130⟩,⟨(R u127 Z3056 127),Z7354,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4724,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1191,(R Z5309 u84 84),Z1191,Z1191⟩,⟨Z2384,(R Z6455 u92 92),Z2384,Z2384⟩,⟨(R u63 Z3274 63),(R Z7615 u89 89),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z369,Z4898,Z369,Z369⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5706,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,(R (R Z6734 u74 74) u88 88),Z2652,Z2652⟩,Z3551⟩,⟨⟨(R u79 Z645 79),Z5036,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2003,Z5839,Z2003,Z2003⟩,⟨Z2875,(R (R Z7091 u74 74) u88 88),Z2875,Z2875⟩,Z3774⟩,⟨⟨(R u79 Z792 79),Z5174,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u122 Z2168 122),(R (R Z6123 u74 74) u92 92),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u63 Z3127 63),(R Z7427 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4176⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4761,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z5475 u38 38) u102 102),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6520 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,(R Z7660 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R Z403 u88 88),(R Z4926 u84 84),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1789 u36 36),Z5737,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2705 49),(R Z6827 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3620⟩,⟨⟨Z695,Z5056,Z695,Z695⟩,⟨Z2039,Z5870,Z2039,Z2039⟩,⟨(R Z2909 u88 88),(R (R Z7124 u74 74) u94 94),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3832⟩,⟨⟨(R Z969 u81 81),(R Z5214 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u44 Z2245 44),(R Z6159 u74 74),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3185,(R (R Z7498 u88 88) u89 89),Z3185,Z3185⟩,(R (R Z4436 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4543,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1051 86),(R (R (R Z5259 u38 38) u84 84) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2326,(R Z6294 u88 88),Z2326,Z2326⟩,⟨(R u63 Z3242 63),(R Z7525 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4809,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1497 u94 94),(R (R Z5618 u38 38) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2515 49),Z6595,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,(R Z7730 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z519 15),Z4987,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z5798 u38 38) u102 102),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6971 u92 92) u94 94),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3684⟩,⟨⟨(R u79 Z747 79),Z5124,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2107,Z6008,Z2107,Z2107⟩,⟨(R u122 (R u90 Z3010 90) 122),(R Z7314 u88 88),(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4652,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1153,(R Z5289 u84 84),Z1153,Z1153⟩,⟨Z2355,(R Z6374 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3262 127),(R Z7561 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4870 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1629,Z5661,Z1629,Z1629⟩,⟨(R u49 Z2610 49),Z6660,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3508⟩,⟨⟨(R u44 Z585 44),(R (R Z5021 u38 38) u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1917,(R (R Z5815 u38 38) u102 102),Z1917,Z1917⟩,⟨(R u127 Z2841 127),(R (R Z7056 u74 74) u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3746⟩,⟨⟨(R u15 Z764 15),(R (R Z5157 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2135,Z6088,Z2135,Z2135⟩,⟨(R u127 Z3063 127),Z7360,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4108⟩⟩,⟨⟨⟨Z139,(R Z4734 u84 84),Z139,Z139⟩,⟨Z1201,Z5439,Z1201,Z1201⟩,⟨Z2393,(R Z6460 u92 92),Z2393,Z2393⟩,⟨(R u127 Z3294 127),(R (R Z7633 u92 92) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z376,Z4909,Z376,Z376⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5719 u38 38) u102 102),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2665,(R Z6767 u92 92),Z2665,Z2665⟩,Z3572⟩,⟨⟨(R u79 Z656 79),Z5040,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2009,Z5847,Z2009,Z2009⟩,⟨Z2883,(R (R (R Z7107 u74 74) u92 92) u94 94),Z2883,Z2883⟩,Z3799⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5178,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2189,(R Z6131 u74 74),Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R Z7441 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4204 u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4769 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1399,Z5486,Z1399,Z1399⟩,⟨Z2454,Z6539,Z2454,Z2454⟩,⟨Z3351,(R Z7670 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z414 1),(R Z4931 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u100 Z1799 100),Z5746,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2719 49),(R (R Z6887 u74 74) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3637⟩,⟨⟨(R Z719 u74 74),(R Z5062 u84 84),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5918,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2926 49),(R Z7131 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3864⟩,⟨⟨Z978,(R Z5218 u84 84),Z978,Z978⟩,⟨(R u44 Z2252 44),Z6234,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3200 u58 58),(R (R Z7503 u88 88) u92 92),(R Z3200 u58 58),(R Z3200 u58 58)⟩,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4600 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1058 86),(R Z5264 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2338,Z6309,Z2338,Z2338⟩,⟨(R u127 Z3249 127),(R Z7532 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4838,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1516,Z5626,Z1516,Z1516⟩,⟨(R u113 Z2531 113),Z6607,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,Z7755,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4993 u38 38) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R Z5802 u38 38) u102 102),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u86 Z2788 86),(R Z6979 u92 92),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3697⟩,⟨⟨(R u79 Z751 79),Z5134,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2112,Z6023,Z2112,Z2112⟩,⟨(R u63 Z3024 63),(R (R Z7332 u92 92) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4052⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4672,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1177 u88 88),(R Z5295 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2364,(R Z6391 u88 88),Z2364,Z2364⟩,⟨(R u63 Z3266 63),(R (R Z7568 u89 89) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4875 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R Z5676 u38 38) u102 102),(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2624 113),Z6692,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3519⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),(R (R Z5025 u38 38) u102 102),(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,⟨(R Z1922 u102 102),Z5820,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2850 127),(R (R Z7071 u74 74) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3761⟩,⟨⟨(R u15 Z768 15),(R (R Z5161 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 Z2140 44),(R Z6108 u74 74),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3091 44),Z7395,(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z153,Z4745,Z153,Z153⟩,⟨(R Z1208 u22 22),Z5453,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R Z2398 u102 102),(R Z6472 u92 92),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3298 127),(R (R Z7639 u92 92) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z380,Z4916,Z380,Z380⟩,⟨(R Z1737 u38 38),(R (R Z5723 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2673 u36 36),(R Z6799 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3596⟩,⟨⟨(R u79 Z660 79),Z5045,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2022,Z5855,Z2022,Z2022⟩,⟨Z2891,(R (R Z7114 u74 74) u92 92),Z2891,Z2891⟩,Z3816⟩,⟨⟨Z940,Z5189,Z940,Z940⟩,⟨Z2229,(R Z6139 u74 74),Z2229,Z2229⟩,⟨(R u127 Z3154 127),Z7470,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4224 u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4776 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1403,Z5503,Z1403,Z1403⟩,⟨Z2494,Z6555,Z2494,Z2494⟩,⟨Z3359,(R Z7688 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z450 65),(R Z4935 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1817,Z5750,Z1817,Z1817⟩,⟨(R u113 Z2733 113),(R Z6898 u74 74),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3644⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z5069 u84 84),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z2064,Z5966,Z2064,Z2064⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z7156 u74 74),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,Z3874⟩,⟨⟨Z988,(R Z5236 u84 84),Z988,Z988⟩,⟨(R u44 Z2261 44),(R Z6242 u89 89),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3211,(R (R Z7508 u88 88) u92 92),Z3211,Z3211⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4616 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R (R Z5277 u38 38) u84 84) u102 102),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2344,Z6336,Z2344,Z2344⟩,⟨(R u127 Z3253 127),(R Z7542 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z300,Z4852,Z300,Z300⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5650,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),Z6620,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3462,Z7801,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z551 79),Z5001,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1892 u38 38),(R (R Z5806 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2808 63),(R Z6989 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3725⟩,⟨⟨(R u79 Z755 79),Z5140,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2121,Z6040,Z2121,Z2121⟩,⟨(R u127 Z3045 127),(R Z7340 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4692,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,(R Z5300 u84 84),Z1187,Z1187⟩,⟨Z2375,(R Z6428 u89 89),Z2375,Z2375⟩,⟨(R u63 Z3270 63),(R (R Z7585 u89 89) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z353,Z4886,Z353,Z353⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5683,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6719 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3539⟩,⟨⟨Z618,Z5029,Z618,Z618⟩,⟨Z1989,Z5828,Z1989,Z1989⟩,⟨Z2865,(R (R (R Z7084 u74 74) u88 88) u94 94),Z2865,Z2865⟩,Z3765⟩,⟨⟨(R u79 Z788 79),Z5166,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u44 Z2149 44),(R (R Z6116 u74 74) u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z7407 u88 88),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩,(R (R Z4156 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4751 u84 84),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1343,Z5460,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6488 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,(R Z7646 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z394,Z4920,Z394,Z394⟩,⟨Z1783,Z5732,Z1783,Z1783⟩,⟨(R u100 Z2690 100),(R (R Z6818 u92 92) u94 94),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3616⟩,⟨⟨Z689,Z5052,Z689,Z689⟩,⟨Z2028,Z5861,Z2028,Z2028⟩,⟨Z2902,(R (R Z7119 u74 74) u94 94),Z2902,Z2902⟩,Z3827⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5209 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2238 u108 108),(R Z6147 u74 74),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3165 127),(R (R (R Z7489 u88 88) u89 89) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4248 u84 84)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4780 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1413,Z5595,Z1413,Z1413⟩,⟨(R Z2502 u108 108),Z6563,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3378,(R Z7694 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R Z480 u26 26),Z4960,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u100 Z1850 100),(R (R Z5790 u38 38) u102 102),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2744 113),Z6929,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩,⟨⟨(R u15 Z734 15),Z5090,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z2075 100),(R Z5983 u92 92),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u122 Z2994 122),(R Z7295 u92 92),(R u122 Z2994 122),(R u122 Z2994 122)⟩,Z3880⟩,⟨⟨(R Z992 u18 18),(R Z5243 u84 84),(R Z992 u18 18),(R Z992 u18 18)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z6250 u94 94),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u122 Z3220 122),(R (R Z7513 u88 88) u94 94),(R u122 Z3220 122),(R u122 Z3220 122)⟩,Z4500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4520 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1044 u22 22),(R Z5252 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2316,Z6272,Z2316,Z2316⟩,⟨(R u63 Z3238 63),(R (R Z7519 u88 88) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z249,(R (R Z4804 u38 38) u102 102),Z249,Z249⟩,⟨(R (R Z1494 u89 89) u94 94),Z5605,(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,⟨(R u49 Z2510 49),Z6588,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3397,(R Z7715 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4982 u38 38) u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u100 Z1860 100),(R (R Z5795 u38 38) u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2764,(R Z6955 u88 88),Z2764,Z2764⟩,Z3670⟩,⟨⟨(R u79 Z744 79),Z5116,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2096,Z6000,Z2096,Z2096⟩,⟨(R u122 Z3003 122),(R Z7310 u88 88),(R u122 Z3003 122),(R u122 Z3003 122)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4640,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1129,Z1129⟩,⟨Z2351,(R Z6363 u88 88),Z2351,Z2351⟩,⟨(R u127 Z3259 127),(R Z7550 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4858,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1606,Z5657,Z1606,Z1606⟩,⟨Z2594,Z6640,Z2594,Z2594⟩,Z3498⟩,⟨⟨Z579,Z5009,Z579,Z579⟩,⟨Z1911,(R (R Z5812 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u127 Z2834 127),Z7020,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3735⟩,⟨⟨(R u15 Z761 15),Z5145,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2131,Z6075,Z2131,Z2131⟩,⟨(R u127 Z3057 127),Z7355,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4093⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4728,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1192,(R Z5310 u84 84),Z1192,Z1192⟩,⟨Z2386,(R Z6456 u92 92),Z2386,Z2386⟩,⟨(R u127 Z3291 127),(R Z7620 u89 89),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z372,Z4899,Z372,Z372⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5707,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2658,(R (R Z6737 u74 74) u94 94),Z2658,Z2658⟩,Z3553⟩,⟨⟨(R u79 Z646 79),Z5037,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2004,Z5840,Z2004,Z2004⟩,⟨Z2878,(R (R Z7092 u74 74) u88 88),Z2878,Z2878⟩,Z3793⟩,⟨⟨(R u79 Z793 79),Z5175,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u122 Z2170 122),(R (R Z6124 u74 74) u92 92),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u63 Z3128 63),(R Z7431 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4180⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4764,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R (R Z1389 u89 89) u92 92),(R (R Z5477 u38 38) u102 102),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6524 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,(R Z7664 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4928 u38 38) u84 84) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u100 Z1796 100),Z5739,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2706 49),(R Z6835 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3632⟩,⟨⟨Z706,(R Z5058 u84 84),Z706,Z706⟩,⟨Z2040,Z5872,Z2040,Z2040⟩,⟨(R Z2910 u88 88),(R (R Z7125 u74 74) u94 94),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3854⟩,⟨⟨Z975,(R Z5215 u84 84),Z975,Z975⟩,⟨(R u44 Z2246 44),(R Z6160 u74 74),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3197,(R (R Z7499 u88 88) u89 89),Z3197,Z3197⟩,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4548,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u86 Z1052 86),(R Z5260 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2328,(R Z6298 u89 89),Z2328,Z2328⟩,⟨(R u63 Z3244 63),(R Z7527 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4810,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1503,(R (R Z5621 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2518 49),Z6596,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,Z7741,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z524 15),Z4988,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u100 Z1867 100),(R (R Z5799 u38 38) u102 102),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6972 u92 92),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3686⟩,⟨⟨(R u79 Z748 79),Z5125,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2108,Z6015,Z2108,Z2108⟩,⟨(R u122 (R Z3012 u114 114) 122),(R Z7316 u88 88),(R u122 (R Z3012 u114 114) 122),(R u122 (R Z3012 u114 114) 122)⟩,Z4028⟩⟩,⟨⟨⟨Z88,Z4660,Z88,Z88⟩,⟨Z1154,(R Z5290 u84 84),Z1154,Z1154⟩,⟨Z2358,(R Z6375 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3263 127),(R Z7562 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4872 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1630,(R (R Z5672 u38 38) u102 102),Z1630,Z1630⟩,⟨(R u113 Z2621 113),Z6663,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3510⟩,⟨⟨Z586,(R (R Z5022 u38 38) u102 102),Z586,Z586⟩,⟨(R Z1918 u102 102),(R (R Z5816 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),(R (R Z7057 u74 74) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩,⟨⟨(R u15 Z765 15),(R (R Z5158 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2136,Z6091,Z2136,Z2136⟩,⟨Z3071,Z7374,Z3071,Z3071⟩,Z4112⟩⟩,⟨⟨⟨Z141,Z4736,Z141,Z141⟩,⟨Z1202,Z5443,Z1202,Z1202⟩,⟨(R Z2395 u102 102),(R Z6467 u92 92),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3295 127),(R (R Z7634 u92 92) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z377,Z4910,Z377,Z377⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5720 u38 38) u102 102),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2668 u36 36),Z6776,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3575⟩,⟨⟨(R u79 Z657 79),Z5042,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2015,Z5848,Z2015,Z2015⟩,⟨Z2884,(R (R Z7108 u74 74) u92 92),Z2884,Z2884⟩,Z3800⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5179,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z2191 44),(R Z6132 u74 74),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3151 127),Z7445,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4208 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4771 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1400,Z5492,Z1400,Z1400⟩,⟨(R u44 Z2465 44),Z6543,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3352,(R Z7671 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z415 1),(R Z4932 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u100 Z1800 100),Z5747,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2727 113),(R (R Z6889 u74 74) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3639⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R (R Z5064 u38 38) u84 84) u102 102),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u100 Z2061 100),Z5955,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u49 Z2932 49),(R Z7133 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3866⟩,⟨⟨Z979,(R Z5219 u84 84),Z979,Z979⟩,⟨(R u44 Z2254 44),Z6236,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3201,(R (R Z7504 u88 88) u92 92),Z3201,Z3201⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4604 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1059 86),(R Z5265 u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2339,Z6310,Z2339,Z2339⟩,⟨(R u127 Z3250 127),(R Z7535 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4840 u38 38) u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5628,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),Z6608,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,Z7766,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z544 79),Z4996,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1871,(R (R Z5803 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u86 Z2794 86),(R Z6983 u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3699⟩,⟨⟨(R u79 Z752 79),Z5135,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2113,(R Z6031 u74 74),Z2113,Z2113⟩,⟨(R u63 Z3025 63),(R Z7333 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4056 u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4680,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1179 u88 88),(R Z5296 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2367,(R (R Z6402 u89 89) u92 92),Z2367,Z2367⟩,⟨(R u63 Z3267 63),(R (R Z7571 u89 89) u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4876,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1655 u92 92) u94 94),(R (R Z5677 u38 38) u102 102),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u113 Z2632 113),Z6696,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3521⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),(R (R Z5026 u38 38) u102 102),(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,⟨Z1923,Z5824,Z1923,Z1923⟩,⟨(R u127 Z2852 127),(R Z7079 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3762⟩,⟨⟨(R u79 Z785 79),(R (R Z5162 u38 38) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2143,(R Z6112 u74 74),Z2143,Z2143⟩,⟨(R Z3093 u58 58),(R (R Z7399 u88 88) u92 92),(R Z3093 u58 58),(R Z3093 u58 58)⟩,Z4140⟩⟩,⟨⟨⟨Z158,Z4747,Z158,Z158⟩,⟨(R Z1259 u26 26),(R (R Z5455 u38 38) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2399 u102 102),(R Z6480 u92 92),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3299 127),(R (R Z7640 u92 92) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z383,Z4917,Z383,Z383⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R Z5724 u38 38) u102 102),(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨Z2678,(R Z6802 u88 88),Z2678,Z2678⟩,Z3613⟩,⟨⟨Z669,Z5047,Z669,Z669⟩,⟨Z2024,Z5857,Z2024,Z2024⟩,⟨Z2896,(R (R Z7115 u74 74) u92 92),Z2896,Z2896⟩,Z3817⟩,⟨⟨Z941,Z5190,Z941,Z941⟩,⟨Z2235,(R Z6140 u74 74),Z2235,Z2235⟩,⟨(R u127 Z3162 127),Z7471,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4228 u84 84)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4777 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1404,Z5504,Z1404,Z1404⟩,⟨Z2495,Z6556,Z2495,Z2495⟩,⟨Z3372,(R Z7690 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z4936 u84 84),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u100 Z1845 100),Z5751,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2738 113),(R Z6899 u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3645⟩,⟨⟨(R u15 Z728 15),(R Z5070 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2066,Z5968,Z2066,Z2066⟩,⟨(R u113 Z2952 113),(R Z7159 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3875⟩,⟨⟨Z989,(R (R (R Z5238 u38 38) u84 84) u102 102),Z989,Z989⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6244 u89 89),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u122 Z3214 122),(R (R Z7509 u88 88) u92 92),(R u122 Z3214 122),(R u122 Z3214 122)⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4620 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R (R Z5278 u38 38) u84 84) u102 102),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2345,(R (R Z6350 u88 88) u89 89),Z2345,Z2345⟩,⟨(R u127 Z3254 127),(R Z7543 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4853,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5651,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6623,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3463,Z7819,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5003 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1893 u38 38),(R (R Z5807 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2814 63),Z6993,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3726⟩,⟨⟨(R u79 Z757 79),Z5141,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2122,(R Z6048 u88 88),Z2122,Z2122⟩,⟨(R u127 Z3049 127),(R Z7341 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4085 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4712,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1188,(R Z5301 u84 84),Z1188,Z1188⟩,⟨Z2377,(R Z6436 u89 89),Z2377,Z2377⟩,⟨(R u63 Z3271 63),(R Z7594 u89 89),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z357,Z4890,Z357,Z357⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5691,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6720 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3540⟩,⟨⟨(R u15 Z621 15),Z5030,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1999,Z5833,Z1999,Z1999⟩,⟨Z2870,(R (R Z7085 u74 74) u88 88),Z2870,Z2870⟩,Z3767⟩,⟨⟨(R u79 Z789 79),Z5167,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u44 Z2151 44),(R (R Z6119 u74 74) u89 89),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3124,(R Z7408 u88 88),Z3124,Z3124⟩,Z4160⟩⟩,⟨⟨⟨Z172,Z4756,Z172,Z172⟩,⟨Z1350,Z5461,Z1350,Z1350⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6494 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,(R Z7648 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z400 u88 88),(R Z4922 u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1786 u36 36),Z5734,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2695 u84 84) u114 114),(R Z6819 u92 92),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3617⟩,⟨⟨Z690,Z5053,Z690,Z690⟩,⟨Z2029,Z5862,Z2029,Z2029⟩,⟨Z2906,(R (R Z7120 u74 74) u94 94),Z2906,Z2906⟩,Z3829⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5210 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2240 u108 108),(R Z6148 u74 74),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3166 127),(R (R (R Z7490 u88 88) u89 89) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4336 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4781 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1414,(R (R Z5599 u38 38) u102 102),Z1414,Z1414⟩,⟨(R Z2503 u108 108),Z6571,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3380,(R Z7697 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z481,Z4962,Z481,Z481⟩,⟨(R u100 Z1851 100),(R (R Z5791 u38 38) u102 102),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2745 113),Z6936,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3663⟩,⟨⟨(R u15 Z735 15),(R (R Z5093 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2080 u102 102),Z5991,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u122 (R u90 Z2995 90) 122),Z7297,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩,Z3881⟩,⟨⟨Z995,(R Z5244 u84 84),Z995,Z995⟩,⟨Z2295,Z6256,Z2295,Z2295⟩,⟨(R Z3227 u94 94),(R (R Z7514 u88 88) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩,Z4504⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4532,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1046 u22 22),(R Z5255 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2318,Z6280,Z2318,Z2318⟩,⟨(R u63 Z3239 63),(R (R Z7520 u88 88) u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z258,Z4806,Z258,Z258⟩,⟨(R (R Z1495 u89 89) u94 94),Z5606,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R u49 Z2511 49),Z6591,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3399,(R Z7716 u94 94),Z3399,Z3399⟩⟩,⟨⟨Z512,Z4984,Z512,Z512⟩,⟨(R u100 Z1863 100),(R (R Z5796 u38 38) u102 102),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2774 u38 38),(R (R Z6959 u89 89) u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3680⟩,⟨⟨(R u79 Z745 79),(R (R Z5118 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2104,Z6003,Z2104,Z2104⟩,⟨(R u122 (R u90 Z3004 90) 122),(R Z7311 u88 88),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4644,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1130,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1130,Z1130⟩,⟨Z2352,(R Z6368 u88 88),Z2352,Z2352⟩,⟨(R u127 Z3260 127),(R Z7553 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4868 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1617,Z5659,Z1617,Z1617⟩,⟨(R u49 Z2597 49),Z6643,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3500⟩,⟨⟨(R u44 Z580 44),Z5010,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1912,(R (R Z5813 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u127 Z2837 127),Z7031,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3738⟩,⟨⟨(R u15 Z762 15),Z5146,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2133,Z6079,Z2133,Z2133⟩,⟨(R u127 Z3061 127),Z7358,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4732,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1199,(R Z5311 u84 84),Z1199,Z1199⟩,⟨Z2387,(R Z6458 u92 92),Z2387,Z2387⟩,⟨(R u127 Z3292 127),(R Z7627 u89 89),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z374,Z4901,Z374,Z374⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5717 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2660,(R Z6744 u74 74),Z2660,Z2660⟩,Z3557⟩,⟨⟨(R u79 Z647 79),Z5038,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2006,Z5841,Z2006,Z2006⟩,⟨Z2880,(R (R Z7093 u74 74) u88 88),Z2880,Z2880⟩,Z3794⟩,⟨⟨(R u79 Z794 79),Z5176,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u122 Z2179 122),(R (R Z6128 u74 74) u94 94),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u63 Z3136 63),(R Z7432 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4184⟩⟩,⟨⟨⟨Z194,Z4765,Z194,Z194⟩,⟨(R (R Z1390 u89 89) u92 92),(R (R Z5478 u38 38) u102 102),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6535,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,(R Z7667 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R Z405 u88 88),(R Z4929 u84 84),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u100 Z1797 100),Z5740,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2707 49),(R Z6836 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3633⟩,⟨⟨Z712,(R Z5060 u84 84),Z712,Z712⟩,⟨Z2050,(R Z5882 u74 74),Z2050,Z2050⟩,⟨(R Z2911 u88 88),(R (R Z7126 u74 74) u94 94),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3860⟩,⟨⟨Z976,(R Z5216 u84 84),Z976,Z976⟩,⟨(R u44 Z2248 44),(R Z6163 u74 74),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3198 u58 58),(R (R (R Z7501 u88 88) u92 92) u94 94),(R Z3198 u58 58),(R Z3198 u58 58)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4592 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1053 86),(R Z5261 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2329,(R Z6302 u92 92),Z2329,Z2329⟩,⟨(R u63 Z3247 63),(R Z7528 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4811,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1504,(R (R Z5622 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2524 49),Z6603,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,Z7751,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z531 15),Z4989,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z5800 u38 38) u102 102),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6975 u92 92),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3688⟩,⟨⟨(R u79 Z749 79),(R (R Z5129 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2109,Z6016,Z2109,Z2109⟩,⟨Z3018,(R Z7317 u88 88),Z3018,Z3018⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4664,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1168,(R Z5292 u84 84),Z1168,Z1168⟩,⟨Z2360,(R Z6387 u88 88),Z2360,Z2360⟩,⟨Z3264,(R Z7564 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4873 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1631,(R (R Z5673 u38 38) u102 102),Z1631,Z1631⟩,⟨(R u113 Z2622 113),Z6664,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3512⟩,⟨⟨(R (R Z612 u74 74) u92 92),(R (R Z5023 u38 38) u102 102),(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,⟨(R Z1919 u102 102),Z5817,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2847 127),(R Z7065 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3758⟩,⟨⟨(R u15 Z766 15),(R (R Z5159 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 Z2137 44),Z6092,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u44 Z3079 44),Z7380,(R u44 Z3079 44),(R u44 Z3079 44)⟩,Z4116⟩⟩,⟨⟨⟨Z149,Z4740,Z149,Z149⟩,⟨(R Z1203 u22 22),Z5446,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2396 u102 102),(R Z6470 u92 92),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3296 127),(R (R Z7636 u92 92) u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z378,(R (R Z4912 u38 38) u102 102),Z378,Z378⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5721 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2670 u36 36),(R (R Z6794 u88 88) u92 92),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3589⟩,⟨⟨(R u79 Z658 79),Z5043,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2016,Z5849,Z2016,Z2016⟩,⟨Z2886,(R (R Z7111 u74 74) u92 92),Z2886,Z2886⟩,Z3811⟩,⟨⟨Z917,Z5181,Z917,Z917⟩,⟨(R u44 Z2192 44),(R Z6135 u74 74),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3152 127),Z7446,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4212 u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4773 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1401,Z5495,Z1401,Z1401⟩,⟨(R u44 Z2471 44),Z6547,(R u44 Z2471 44),(R u44 Z2471 44)⟩,⟨Z3355,(R Z7683 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z426 1),(R Z4933 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u100 Z1801 100),Z5748,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2731 113),(R (R Z6890 u74 74) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3641⟩,⟨⟨(R Z721 u94 94),(R Z5066 u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z2062 100),(R Z5959 u74 74),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z7154 u74 74),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,Z3868⟩,⟨⟨Z980,(R Z5220 u84 84),Z980,Z980⟩,⟨(R u44 Z2255 44),(R Z6238 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u122 Z3208 122),(R (R Z7505 u88 88) u92 92),(R u122 Z3208 122),(R u122 Z3208 122)⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4608 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1065,(R Z5266 u84 84),Z1065,Z1065⟩,⟨Z2342,Z6311,Z2342,Z2342⟩,⟨(R u127 Z3251 127),(R Z7536 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4848,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5636,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6615,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,Z7779,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z545 79),Z4999,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1885,(R (R Z5804 u38 38) u102 102),Z1885,Z1885⟩,⟨(R (R Z2800 u102 102) u114 114),(R Z6985 u94 94),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3703⟩,⟨⟨(R u79 Z753 79),Z5136,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2115,(R Z6032 u74 74),Z2115,Z2115⟩,⟨(R u63 Z3031 63),(R Z7335 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4684,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1180 u88 88),(R Z5297 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2370 u38 38),(R Z6410 u89 89),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3268 63),(R (R Z7576 u89 89) u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4880,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5678 u38 38) u102 102),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2633 113),Z6704,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3524⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R Z5027 u38 38) u102 102),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1977,Z5826,Z1977,Z1977⟩,⟨Z2855,(R Z7080 u74 74),Z2855,Z2855⟩,Z3763⟩,⟨⟨(R u79 Z786 79),(R (R Z5163 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2145,(R (R Z6114 u74 74) u88 88),Z2145,Z2145⟩,⟨(R u122 Z3099 122),(R (R Z7400 u88 88) u94 94),(R u122 Z3099 122),(R u122 Z3099 122)⟩,(R (R Z4153 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4748,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1260 u26 26),Z5457,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2400 u102 102),(R Z6483 u92 92),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3300 127),(R (R Z7641 u92 92) u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z390,Z4918,Z390,Z390⟩,⟨Z1765,Z5726,Z1765,Z1765⟩,⟨(R u100 Z2679 100),(R Z6803 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3614⟩,⟨⟨Z671,Z5050,Z671,Z671⟩,⟨Z2025,Z5858,Z2025,Z2025⟩,⟨Z2897,(R (R Z7116 u74 74) u92 92),Z2897,Z2897⟩,Z3823⟩,⟨⟨Z960,Z5191,Z960,Z960⟩,⟨(R Z2236 u108 108),(R Z6143 u74 74),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3163 127),Z7472,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4232 u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4778 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1411,Z5506,Z1411,Z1411⟩,⟨Z2496,Z6559,Z2496,Z2496⟩,⟨Z3373,(R Z7691 u94 94),Z3373,Z3373⟩⟩,⟨⟨Z460,Z4955,Z460,Z460⟩,⟨(R u100 Z1847 100),Z5752,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2739 113),(R Z6918 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3647⟩,⟨⟨(R u15 Z730 15),(R Z5071 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z2073 100),(R Z5974 u88 88),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u113 Z2955 113),(R Z7167 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3878⟩,⟨⟨Z990,(R Z5239 u84 84),Z990,Z990⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6246 u92 92),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u122 Z3215 122),(R (R Z7510 u88 88) u92 92),(R u122 Z3215 122),(R u122 Z3215 122)⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4624,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u86 Z1112 86),(R (R (R Z5279 u38 38) u84 84) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2347,(R (R Z6354 u88 88) u92 92),Z2347,Z2347⟩,⟨(R u127 Z3255 127),(R Z7546 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4855,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5654 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),Z6631,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3464,Z7820,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z556 79),Z5005,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1894 u38 38),(R (R Z5808 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2815 63),Z6994,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3729⟩,⟨⟨Z758,Z5142,Z758,Z758⟩,⟨Z2125,Z6062,Z2125,Z2125⟩,⟨(R u127 Z3050 127),(R Z7343 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4087 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1189,(R Z5307 u84 84),Z1189,Z1189⟩,⟨Z2378,(R Z6440 u89 89),Z2378,Z2378⟩,⟨(R u63 Z3272 63),(R Z7609 u89 89),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z365,Z4891,Z365,Z365⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5692,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,Z6721,Z2645,Z2645⟩,Z3543⟩,⟨⟨(R u15 Z622 15),Z5032,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2001,Z5834,Z2001,Z2001⟩,⟨Z2871,(R (R Z7088 u74 74) u88 88),Z2871,Z2871⟩,Z3769⟩,⟨⟨(R u79 Z790 79),Z5168,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2154,(R (R Z6120 u74 74) u89 89),Z2154,Z2154⟩,⟨(R u63 Z3125 63),(R Z7420 u89 89),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4164⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4757,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1366,Z5462,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6495 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,(R Z7649 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z401,(R Z4924 u84 84),Z401,Z401⟩,⟨(R Z1787 u36 36),Z5735,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,(R Z6822 u92 92),Z2700,Z2700⟩,Z3618⟩,⟨⟨Z691,Z5054,Z691,Z691⟩,⟨Z2030,Z5864,Z2030,Z2030⟩,⟨(R Z2907 u88 88),(R (R Z7121 u74 74) u94 94),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3830⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5211 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2241,(R Z6155 u74 74),Z2241,Z2241⟩,⟨Z3175,(R (R Z7494 u88 88) u89 89),Z3175,Z3175⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4782 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1447,Z5601,Z1447,Z1447⟩,⟨Z2504,Z6575,Z2504,Z2504⟩,⟨Z3392,(R Z7699 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R Z482 u26 26),Z4963,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u100 Z1854 100),(R (R Z5792 u38 38) u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2750,(R (R Z6947 u88 88) u92 92),Z2750,Z2750⟩,Z3665⟩,⟨⟨(R u15 Z741 15),Z5094,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2083,Z5995,Z2083,Z2083⟩,⟨(R u122 Z2997 122),Z7304,(R u122 Z2997 122),(R u122 Z2997 122)⟩,Z3882⟩,⟨⟨(R Z996 u18 18),(R Z5245 u84 84),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2300,Z6260,Z2300,Z2300⟩,⟨(R u63 Z3232 63),(R (R Z7515 u88 88) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27978 ok27978)
