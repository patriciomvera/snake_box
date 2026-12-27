import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s12139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1044928579018194986) (lf 57349) (lf 57349)) (lf 1663171) (lf 2105591) (lf 117660831318102)) (node (lf 44531361882121) (lf 1712209) (lf 3473729) (lf 1116976278525181976)) (node (lf 4362346525) (lf 778331) (lf 10939293712) (lf 1135043453861691456)) (node (lf 101717107957911) (lf 68727060930637) (lf 119857706909742) (lf 7785406532))) (node (node (node (lf 4630618117) (lf 101160573239352) (lf 4630618117) (lf 4630618117)) (lf 14027399367) (lf 8657838145) (lf 138549404860528)) (node (lf 12282159251) (lf 12470512453668972421186) (lf 3244363) (lf 1008892084880932892)) (node (lf 1324114369164140550) (lf 13060808272824844976194) (lf 117658683621392) (lf 9150593979034708475980)) (node (lf 66524816023577) (lf 16040911055) (lf 100066497790006) (lf 828737102790721544))) (node (node (node (lf 1122313) (lf 1044938475428446268) (lf 1122313) (lf 1122313)) (lf 8634058124478226456770) (lf 3522833) (lf 113254932676624)) (node (lf 10537361547) (lf 1843353) (lf 3473761) (lf 112155286831150)) (node (lf 1941693) (lf 7315693637) (lf 109964250251288) (lf 12818571332)) (node (lf 9224227824150619963546) (lf 7986667575) (lf 1135009371618508858) (lf 91264028819476))) (node (node (lf 13624270987) (lf 14027432139) (lf 3162411) (lf 1117015860944044048)) (node (lf 270351) (lf 1794253) (lf 3539313) (lf 123158724870208)) (node (lf 417813) (lf 16577781959) (lf 963877533110681628) (lf 6376013844)) (node (lf 532543) (lf 16846119099) (lf 113263121031246) (lf 846767993974652966)))) (node (node (node (node (lf 1204357) (lf 7674692309255023198258) (lf 1204357) (lf 1204357)) (lf 11953940561512599404548) (lf 2023663) (lf 1135024766928781398)) (node (lf 3422724115) (lf 53331750412305) (lf 3178821) (lf 9150503878454858579992)) (node (lf 6509830169) (lf 1827031) (lf 123156241842243) (lf 1008919579651211342)) (node (lf 9076653869361651826838) (lf 13429788193594314358860) (lf 136350381572142) (lf 1062958370959122502))) (node (node (node (lf 9463472261) (lf 7674755362948341383224) (lf 9463472261) (lf 9463472261)) (lf 13490512009) (lf 3195139) (lf 83567178874896)) (node (lf 10330428900450345598996) (lf 14430036119) (lf 3244369) (lf 1008916278163537948)) (node (lf 1515657) (lf 1925351) (lf 10939662352) (lf 8265105228598277226574)) (node (lf 16711622809) (lf 13577380161132323209296) (lf 1135014320695902262) (lf 76970377510924))) (node (node (node (lf 13490004101) (lf 114356994572356) (lf 13490004101) (lf 13490004101)) (lf 1679437) (lf 3391773) (lf 138546787123216)) (node (lf 14698373275) (lf 16711950537) (lf 3228003) (lf 100063074844726)) (node (lf 25841409253391) (lf 827461) (lf 981891931351760920) (lf 74773166702600)) (node (lf 35738222026781) (lf 16577781943) (lf 117660831105088) (lf 101159633616916))) (node (node (lf 42333143965709) (lf 14027432077) (lf 3506479) (lf 702645109048705048)) (node (lf 778267) (lf 14698520733) (lf 3449251) (lf 1008918473160097856)) (node (lf 466965) (lf 1117020816129425608) (lf 89620667564060) (lf 101159633674296)) (node (lf 1564859) (lf 68727329366077) (lf 123158725681248) (lf 846767997195878438)))) (node (node (node (node (lf 1204363) (lf 846777889579302968) (lf 1204363) (lf 1204363)) (lf 12027736550504384708614) (lf 8658067569) (lf 123156241973344)) (node (lf 1946361877) (lf 62127843418129) (lf 3293509) (lf 1116976278525575192)) (node (lf 123156108116120) (lf 12987084341976450596896) (lf 89620666875920) (lf 1008926176720978010)) (node (lf 3825655833) (lf 15906676941) (lf 100066497396790) (lf 1062963868517261392))) (node (node (node (lf 4764803079) (lf 8707908139066776682552) (lf 4764803079) (lf 4764803079)) (lf 1044949476249747592) (lf 3293443) (lf 85766202163216)) (node (lf 101715631349897) (lf 2040023) (lf 3227987) (lf 918820093407363100)) (node (lf 32438747488267) (lf 1925283) (lf 878287699444989976) (lf 1135020364117442638)) (node (lf 33539064422427) (lf 16577880243) (lf 918836589504331834) (lf 7453313345080875483148))) (node (node (lf 2885787659) (lf 59928551710789) (lf 3178789) (lf 13422690320)) (node (lf 33537050976269) (lf 12765696389844703002650) (lf 3178861) (lf 918836583665762362)) (node (lf 3959873587) (lf 7047274567) (lf 1116999920173121560) (lf 76972189843468)) (node (lf 68723570860061) (lf 13872528070710259417144) (lf 123158389325888) (lf 103361878130708))) (node (node (lf 918820095354028164) (lf 131405666967755) (lf 3506487) (lf 7600878297068635340824)) (node (lf 1269903) (lf 16980385949) (lf 3219847) (lf 1117005965339246656)) (node (lf 7852236821) (lf 7315742763) (lf 107214597963822) (lf 108858027065412)) (node (lf 11806492703664705601568) (lf 16980599021) (lf 138551888207996) (lf 6936777505910978658346)))) (node (node (node (node (lf 1409359877) (lf 846777892800528440) (lf 1409359877) (lf 1409359877)) (lf 127008023109831) (lf 8658034785) (lf 1135030262339436640)) (node (lf 3691175955) (lf 1008921229322191048) (lf 3227975) (lf 8264979100320919928860)) (node (lf 19596607492) (lf 1843361) (lf 10939269136) (lf 8265069198701746569292)) (node (lf 66524279136281) (lf 7584211023) (lf 918834390481076278) (lf 1062977062656868447))) (node (node (node (lf 9597689991) (lf 1062952873400762428) (lf 9597689991) (lf 9597689991)) (lf 99740291179273090748661770) (lf 3178765) (lf 100059853537296)) (node (lf 6107144219) (lf 16711868617) (lf 3318163) (lf 927827292662120476)) (node (lf 1548459) (lf 7315726437) (lf 878301993096364056) (lf 9298167937122211463254)) (node (lf 94905178124558541550665754) (lf 2023543) (lf 1008913531397734458) (lf 846753703544717324))) (node (node (lf 9597722763) (lf 44535388872717) (lf 3326245) (lf 1117004865827602448)) (node (lf 10537361549) (lf 1126021967331803290) (lf 3375473) (lf 918836586081779770)) (node (lf 1089971177395601554) (lf 16040927463) (lf 89620667170844) (lf 12818350100)) (node (lf 8389107741) (lf 8255135803) (lf 136352529055808) (lf 114356994572308))) (node (node (lf 3154239495) (lf 8191291231262545068174) (lf 3350935) (lf 927825091357048856)) (node (lf 8191210140627507527822) (lf 16980222109) (lf 3359103) (lf 1117015860944044096)) (node (lf 30239992635415) (lf 15906726091) (lf 13423370286) (lf 127550328700991)) (node (lf 581699) (lf 1007727) (lf 1135019267223158860) (lf 8707691958588081111082))))) (node (node (node (node (node (lf 90117) (lf 6936804531906789441586) (lf 90117) (lf 90117)) (lf 1459221259950268482) (lf 2105583) (lf 1117010366271782998)) (node (lf 10035172900632860393480) (lf 53331750412365) (lf 3506497) (lf 918844285347528728)) (node (lf 6509830173) (lf 778327) (lf 89620667195420) (lf 927853686846767180)) (node (lf 135802102669491) (lf 13429734148749317144652) (lf 123156241842222) (lf 14966227012))) (node (node (node (lf 172037) (lf 1044936275599589432) (lf 172037) (lf 172037)) (lf 128107132035271) (lf 141304157634784) (lf 1135043458626453624)) (node (lf 12282159239) (lf 12470404365078690807826) (lf 3391821) (lf 85769423683612)) (node (lf 12282290311) (lf 1990885) (lf 117660831105040) (lf 9298167931624653324364)) (node (lf 12416639129) (lf 131407344877774) (lf 1116992774085738550) (lf 846751501300236296))) (node (node (node (lf 9739988966106397196292) (lf 1044943972181000260) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8634004080183119200394) (lf 3424537) (lf 123151745286160)) (node (lf 12550643867) (lf 2040009) (lf 3490145) (lf 123151745286190)) (node (lf 1941645) (lf 893029) (lf 927848735823216664) (lf 74773166194696)) (node (lf 9224227823600260169882) (lf 16712130743) (lf 112161125400640) (lf 846774590507466772))) (node (node (lf 13624369291) (lf 15906480331) (lf 3244331) (lf 1135030259721961488)) (node (lf 778273) (lf 2072795) (lf 3252619) (lf 13422690368)) (node (lf 958515) (lf 1908841) (lf 981874339434151964) (lf 127550328922132)) (node (lf 516155) (lf 9298289549712696230074) (lf 117661167542358) (lf 7305757421183091310630)))) (node (node (node (node (lf 1335429) (lf 8560136024794692288562) (lf 1335429) (lf 1335429)) (lf 12027736550504854511682) (lf 1958079) (lf 1008926176385433690)) (node (lf 5570207763) (lf 62127843434513) (lf 3195205) (lf 9150512885654113337368)) (node (lf 4362346513) (lf 1827023) (lf 10939662403) (lf 113263120351310)) (node (lf 9076653868811560468630) (lf 16980484331) (lf 136352529055790) (lf 111057050419274))) (node (node (node (lf 9396355205) (lf 8560199078488010473528) (lf 9396355205) (lf 9396355205)) (lf 14027399305) (lf 3219847) (lf 1008889885857349648)) (node (lf 10330428896601853558792) (lf 1108007568553853078) (lf 3293521) (lf 1135017067730141212)) (node (lf 1908921) (lf 1892547) (lf 136350381572112) (lf 9150593980134220103758)) (node (lf 136351858475160) (lf 7852679251) (lf 102265520652346) (lf 6936723446222775697420))) (node (node (node (lf 13490135177) (lf 1062977062656868420) (lf 13490135177) (lf 13490135177)) (lf 44535388921925) (lf 3490077) (lf 112163608428560)) (node (lf 1286173) (lf 16711753881) (lf 3211625) (lf 9150512902146787754038)) (node (lf 61026049810471) (lf 15906709733) (lf 1008913529116033048) (lf 1044909887320743944)) (node (lf 68723839311931) (lf 16577650871) (lf 119857706909760) (lf 103358656905236))) (node (node (lf 9887797112474035109892) (lf 1695823) (lf 3522863) (lf 7526974227183351070744)) (node (lf 86441664369572614215221262) (lf 1843405) (lf 3506553) (lf 112157702848576)) (node (lf 958521) (lf 7449976939) (lf 1116999920441557020) (lf 103360468910140)) (node (lf 1564855) (lf 114852675792889672658419772) (lf 13423108208) (lf 1044926379994939430)))) (node (node (node (node (lf 1335435) (lf 7453331383668640809016) (lf 1335435) (lf 1335435)) (lf 118211393167559) (lf 8658067553) (lf 123158389456992)) (node (lf 1237015) (lf 62128917192721) (lf 3342661) (lf 85766202310684)) (node (lf 1368227) (lf 12987084341976450596896) (lf 10939121680) (lf 123158725001312)) (node (lf 8120639543) (lf 16980484301) (lf 107214598045750) (lf 127550328922194))) (node (node (node (lf 2617368583) (lf 909830483788464188) (lf 2617368583) (lf 2617368583)) (lf 1663051) (lf 3318163) (lf 918820090991050768)) (node (lf 12416393353) (lf 1761433) (lf 3277139) (lf 9150503880653881835548)) (node (lf 58827831894059) (lf 1990851) (lf 89620398587928) (lf 8265123247394833252438)) (node (lf 32439015923739) (lf 16846315699) (lf 963872585778118714) (lf 7674674273965792755724))) (node (node (lf 5033271307) (lf 42336231399437) (lf 3195173) (lf 927853678659469328)) (node (lf 85835946946058649289785356) (lf 12765696389844702937114) (lf 3195245) (lf 1008908577555349562)) (node (lf 102816619585683) (lf 7047274535) (lf 1135014318682636312) (lf 909804096918732812)) (node (lf 4362575901) (lf 2056315) (lf 10939662400) (lf 114354578554900))) (node (node (lf 3154255887) (lf 131405532717255) (lf 3359035) (lf 819738702581776408)) (node (lf 1564827) (lf 2072781) (lf 3375485) (lf 981902372551442496)) (node (lf 958485) (lf 7181262891) (lf 102265520603182) (lf 111057050353732)) (node (lf 11806492703664705568800) (lf 17249050861) (lf 138551888470140) (lf 828755794488393770)))) (node (node (node (node (lf 73733) (lf 891813885987291192) (lf 73733) (lf 73733)) (lf 8486430125394151096454) (lf 8658034753) (lf 1135030264486920288)) (node (lf 3691175943) (lf 123159329751244) (lf 3260743) (lf 837755300114546716)) (node (lf 30239724199943) (lf 843877) (lf 13086752784) (lf 927853680941187148)) (node (lf 4362543129) (lf 7584210991) (lf 963870386754863158) (lf 630578715964833800))) (node (node (node (lf 10134560903) (lf 103361878196284) (lf 10134560903) (lf 10134560903)) (lf 99740291233316286277107722) (lf 3293453) (lf 1008906378532012048)) (node (lf 3959644179) (lf 16711868569) (lf 3375457) (lf 1008892085954936860)) (node (lf 1400973) (lf 7852597349) (lf 878304192119652376) (lf 1117015860944175200)) (node (lf 94905178124558541550600218) (lf 8121147479) (lf 102265521045562) (lf 891789696731480076))) (node (node (lf 10403029131) (lf 59928820162573) (lf 3162407) (lf 1117005965339246608)) (node (lf 10805813389) (lf 1843419) (lf 3457393) (lf 9150566947541339553850)) (node (lf 1089973376418857106) (lf 16577798375) (lf 107212853215260) (lf 6375899156)) (node (lf 12685107357) (lf 16980598971) (lf 138549404860480) (lf 765703200681836582))) (node (node (lf 5301985295) (lf 8781650092566125297806) (lf 3375425) (lf 981868287690801176)) (node (lf 1318945) (lf 1135030266031079580) (lf 3383707) (lf 1135030259721961536)) (node (lf 65424633258023) (lf 16040943819) (lf 112161125400622) (lf 127550328922180)) (node (lf 614467) (lf 974943) (lf 1008919577168183374) (lf 7674692304856976687146))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 828760195756130354) (lf 9518817189505810874372) (lf 9518817189505810874372)) (lf 11953940561512599404548) (lf 2056439) (lf 1117010368419266646)) (node (lf 10035389081661512728588) (lf 44535523155985) (lf 3522881) (lf 927851484602286104)) (node (lf 2214797329) (lf 778319) (lf 10939293760) (lf 981896882375311436)) (node (lf 7010591510958326464662) (lf 13429788193594314408012) (lf 123158389325870) (lf 108858027163718))) (node (node (node (lf 4630683653) (lf 1062950674377506872) (lf 4630683653) (lf 4630683653)) (lf 114912455614601) (lf 3162371) (lf 702645106632753168)) (node (lf 14429905047) (lf 65426781003799) (lf 3359055) (lf 1116978477548437532)) (node (lf 1515687) (lf 1876163) (lf 119857706909712) (lf 1117004865827897420)) (node (lf 16711622839) (lf 62129722695761) (lf 1116999922186387510) (lf 74774575874056))) (node (node (node (lf 1188959098322862084) (lf 1062958370958917700) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 8634058123378647646346) (lf 3490073) (lf 7516717072)) (node (lf 14698127515) (lf 1646745) (lf 3514795) (lf 1135030259721961518)) (node (lf 15906349197) (lf 7852564549) (lf 963859940656201752) (lf 74773166587912)) (node (lf 1548349) (lf 16577880279) (lf 112163272884288) (lf 97864319909908))) (node (node (lf 7453250302387237781643) (lf 13758980237) (lf 3309867) (lf 136347495825424)) (node (lf 221207) (lf 1794205) (lf 3375481) (lf 136352864600128)) (node (lf 7852154901) (lf 1621357445551800420) (lf 1008895937198424092) (lf 7785406484)) (node (lf 516151) (lf 2072701) (lf 119860190797914) (lf 7674692302657953431590)))) (node (node (node (node (lf 1138823) (lf 8707709977384637136946) (lf 1138823) (lf 1138823)) (lf 12027664488512300269574) (lf 9445859000902036996286) (lf 1117012567442522202)) (node (lf 12013723795) (lf 62128917192781) (lf 3227973) (lf 8265105198911463276568)) (node (lf 6509830161) (lf 1585337444088922192) (lf 89620398407696) (lf 981902379933450326)) (node (lf 1515577) (lf 15906726093) (lf 138549404860462) (lf 1044946171204460618))) (node (node (node (lf 1105927) (lf 8707773031077955321912) (lf 1105927) (lf 1105927)) (lf 128107132035209) (lf 3227907) (lf 1116976278524854288)) (node (lf 10330428900450345582600) (lf 1843415) (lf 3162451) (lf 8043699236229295472668)) (node (lf 1908873) (lf 1990891) (lf 136352529055760) (lf 9298167932724164952142)) (node (lf 1531963) (lf 8255332435) (lf 107214866481210) (lf 6936777489418304241676))) (node (node (node (lf 900803497552822404) (lf 127551134302276) (lf 900803497552822404) (lf 900803497552822404)) (lf 59928820162635) (lf 3359007) (lf 113263120072720)) (node (lf 15944730714125) (lf 1117015867253129368) (lf 3309929) (lf 1116992771199991862)) (node (lf 11142328850567594852366) (lf 15839592677) (lf 89620399128600) (lf 1062924286098661384)) (node (lf 4094124061) (lf 2039929) (lf 119859854393408) (lf 909830483788398612))) (node (node (lf 13758472331) (lf 100949364644900102929465358) (lf 3359031) (lf 8264843990133075312664)) (node (lf 1319055) (lf 2072801) (lf 3539321) (lf 1117004865827602496)) (node (lf 499733) (lf 8255283307) (lf 1135014318951071772) (lf 103360469024828)) (node (lf 11806208975238779568160) (lf 14020102025499227619388) (lf 13423370352) (lf 1062940778772856870)))) (node (node (node (node (lf 7158066364012550996100) (lf 8560136028093227171896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 127007486189767) (lf 8658067521) (lf 1117015863829921888)) (node (lf 3691192343) (lf 12396716473473078771788) (lf 3162439) (lf 900822190524940316)) (node (lf 1400995) (lf 1843409) (lf 100066497314832) (lf 1117015866312949856)) (node (lf 35737953558553) (lf 1135037413930598604) (lf 109963377926198) (lf 129749620613202))) (node (node (node (lf 2617434119) (lf 936852081955340348) (lf 2617434119) (lf 2617434119)) (lf 99740291233317385855918146) (lf 3211529) (lf 85769423388688)) (node (lf 1269787) (lf 15101255881) (lf 3359067) (lf 9298077833243826683932)) (node (lf 1342130966160039946) (lf 8929278100447367282850) (lf 107212584632344) (lf 981902374027870294)) (node (lf 67623924949035) (lf 8389599349) (lf 981886984287633466) (lf 8707691942095406694412))) (node (node (lf 2885902347) (lf 59928551710733) (lf 3227941) (lf 1008918473160097808)) (node (lf 10478020867438799962132) (lf 16846119115) (lf 3244397) (lf 102262098100282)) (node (lf 133603213631667) (lf 7986798631) (lf 89620667023388) (lf 76972189958156)) (node (lf 8389140541) (lf 8389615707) (lf 13087146048) (lf 127550328700948))) (node (node (lf 5301739535) (lf 113813078204559) (lf 3473723) (lf 109961363849240)) (node (lf 1826971) (lf 1679517) (lf 3391869) (lf 1008923970718318656)) (node (lf 1499191) (lf 16040960235) (lf 10939269166) (lf 114355585286212)) (node (lf 1597507) (lf 1056863) (lf 963882483530252364) (lf 7453313361573549899818)))) (node (node (node (node (lf 4630585349) (lf 909828284765208632) (lf 4630585349) (lf 4630585349)) (lf 8486466154191170060422) (lf 8657969249) (lf 136350381572208)) (node (lf 5838921751) (lf 123159329751240) (lf 3342663) (lf 109961632284700)) (node (lf 56628540203047) (lf 876645) (lf 13423370256) (lf 8265123241897275113548)) (node (lf 8120705081) (lf 7449731119) (lf 1008906383028650038) (lf 74771354255368))) (node (node (node (lf 13355786375) (lf 909830486607085628) (lf 13355786375) (lf 13355786375)) (lf 129207314784459) (lf 3457297) (lf 1116992771199516688)) (node (lf 6107389979) (lf 1843401) (lf 3408225) (lf 9298167905236374257692)) (node (lf 1941675) (lf 860261) (lf 89620398735384) (lf 1135030259722092640)) (node (lf 7010609527555859234970) (lf 8121147447) (lf 1116994973108994106) (lf 1044912086343778316))) (node (node (lf 11476770955) (lf 59928551661581) (lf 3211559) (lf 1135020364117164048)) (node (lf 846764701413228684) (lf 15101288653) (lf 3482023) (lf 9298167921729048674362)) (node (lf 466995) (lf 15638257863) (lf 109964250284060) (lf 14965833748)) (node (lf 16980091067) (lf 16846315739) (lf 138551552344128) (lf 6936777503711955402790))) (node (node (lf 13892706439) (lf 8781650092566125265038) (lf 3408193) (lf 1008889885857677336)) (node (lf 2214830105) (lf 1826911) (lf 3506559) (lf 136347495825472)) (node (lf 65424633159703) (lf 16846250187) (lf 117658683621422) (lf 129749620613188)) (node (lf 680003) (lf 909407) (lf 1008923977362178134) (lf 846770196219133994))))) (node (node (node (node (node (lf 1106053) (lf 7305757427780161077298) (lf 1106053) (lf 1106053)) (lf 1459221259480481796) (lf 2056431) (lf 1135024764781297750)) (node (lf 10035389081661512728584) (lf 62128917192783) (lf 3547567) (lf 1008916277895102488)) (node (lf 4362346521) (lf 1827035) (lf 112161125400643) (lf 1008918480139583564)) (node (lf 9076653869361651925158) (lf 13429788191944845590604) (lf 10939662382) (lf 1044943972181205062))) (node (node (node (lf 565253) (lf 101162854940728) (lf 565253) (lf 565253)) (lf 15638012103) (lf 3187075) (lf 819738698689216528)) (node (lf 1253401) (lf 16577650887) (lf 3211601) (lf 918844285615964188)) (node (lf 1368201) (lf 1876131) (lf 123156241842192) (lf 1135019264605814860)) (node (lf 136901614297241) (lf 13577380161132323242064) (lf 1135007172595253302) (lf 846753699786293260))) (node (node (node (lf 1188963496369373188) (lf 1044946171204288580) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 8634058124478159274122) (lf 3375389) (lf 136347495432208)) (node (lf 12550627467) (lf 2039961) (lf 3162467) (lf 927841584031465526)) (node (lf 129754989936780) (lf 958565) (lf 963877532842246168) (lf 891787499385962504)) (node (lf 4362575931) (lf 16577880247) (lf 117658683621440) (lf 846777889042399252))) (node (node (lf 1155085) (lf 15906513101) (lf 3359023) (lf 138546787516432)) (node (lf 221199) (lf 16980336845) (lf 3424633) (lf 138551887888448)) (node (lf 499769) (lf 1621361843598311524) (lf 1008913529384468508) (lf 846777891391242296)) (node (lf 516143) (lf 70926889492541) (lf 123158725419104) (lf 8707709970787567370278)))) (node (node (node (node (lf 1204359) (lf 846774594265645106) (lf 1204359) (lf 1204359)) (lf 12027736546106338197510) (lf 8658067577) (lf 1135026963804553306)) (node (lf 12013756563) (lf 53331750395921) (lf 3260741) (lf 9150593950447406153752)) (node (lf 6510092321) (lf 1585337444088922144) (lf 107212584452112) (lf 1008923977697722454)) (node (lf 4362543159) (lf 16980484325) (lf 837769597188259894) (lf 114355585302608))) (node (node (node (lf 2617319431) (lf 8707800052675719594040) (lf 2617319431) (lf 2617319431)) (lf 15638012041) (lf 3285391) (lf 837755296490422288)) (node (lf 101715094462601) (lf 1761481) (lf 3195219) (lf 8265060165114212745244)) (node (lf 1400875) (lf 1925315) (lf 138549404860432) (lf 1117005965339525198)) (node (lf 33539064487979) (lf 7718199347) (lf 109963646361658) (lf 828739301813977100))) (node (node (lf 1138699) (lf 44535388921869) (lf 3490079) (lf 123158724870160)) (node (lf 18143888187405) (lf 67626072629275) (lf 3342697) (lf 109963645550650)) (node (lf 11142328850567594819598) (lf 1892455) (lf 107212585173016) (lf 76972189450252)) (node (lf 8389107771) (lf 13872528070710259515448) (lf 123156241842240) (lf 936852081955274772))) (node (node (lf 13758603405) (lf 114912858300615) (lf 3424567) (lf 83567179055128)) (node (lf 1269911) (lf 1843357) (lf 3187075) (lf 1135019264605519936)) (node (lf 958525) (lf 7315742795) (lf 100066497314862) (lf 103361878417468)) (node (lf 96718788228421268288241696) (lf 14020102025499227553852) (lf 136352865214584) (lf 91267250290726)))) (node (node (node (node (lf 872488965) (lf 8707709980683172020280) (lf 872488965) (lf 872488965)) (lf 113812943986823) (lf 8658034801) (lf 1117015865977405536)) (node (lf 5838675991) (lf 12396644407632502292496) (lf 3211591) (lf 7527109337371195686940)) (node (lf 1466531) (lf 2105569) (lf 102265520603152) (lf 1135030264822464608)) (node (lf 66524816023607) (lf 1957999) (lf 109964250497078) (lf 7785406546))) (node (node (node (lf 4765048839) (lf 1044938474622844988) (lf 4765048839) (lf 4765048839)) (lf 99739700883462732043010058) (lf 3293449) (lf 1134992876326060048)) (node (lf 3959660571) (lf 16711950551) (lf 3391835) (lf 8265069172313467502620)) (node (lf 1342130966965346314) (lf 1876069) (lf 819744752580083736) (lf 9150593984532266614870)) (node (lf 67623924883483) (lf 8121131109) (lf 1008908582051905594) (lf 846753700323491852))) (node (node (lf 5033517067) (lf 59928820162629) (lf 3309861) (lf 112157702848528)) (node (lf 10478020867438799962124) (lf 14698504347) (lf 3342701) (lf 8265060181606887161914)) (node (lf 837769598262853778) (lf 6912794663) (lf 837759151358033948) (lf 1062926485121916940)) (node (lf 68723839311901) (lf 8389615675) (lf 136350381572160) (lf 7785185300))) (node (node (lf 3154239499) (lf 8781650092566125297862) (lf 3506491) (lf 918817891968090136)) (node (lf 1237135) (lf 2072733) (lf 3416479) (lf 123152819290176)) (node (lf 31339772698647) (lf 16846266603) (lf 13086752814) (lf 6376013892)) (node (lf 565315) (lf 1007735) (lf 1008918477656555596) (lf 8560118005998136262698)))) (node (node (node (node (lf 106501) (lf 936849882932084792) (lf 106501) (lf 106501)) (lf 8486466157489704943750) (lf 8657969217) (lf 136352529055856)) (node (lf 12282175639) (lf 123159329734856) (lf 3162443) (lf 918820090991345692)) (node (lf 1324114368627269638) (lf 876647) (lf 112161125400592) (lf 1008918474234003532)) (node (lf 8120639513) (lf 16040943823) (lf 1008913531129298998) (lf 6936777487219280986120))) (node (node (node (lf 7305658333200028598407) (lf 936852084371357756) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129207314800843) (lf 3490065) (lf 112155286831120)) (node (lf 10537361555) (lf 2040033) (lf 3440993) (lf 102258876825646)) (node (lf 1548429) (lf 7852630117) (lf 107212584779800) (lf 9298276029010826690656)) (node (lf 9224227824150620029098) (lf 7986896951) (lf 1116999922454822970) (lf 76973599129612))) (node (node (lf 13624254603) (lf 12249124497688531386436) (lf 3227943) (lf 1008926169741606928)) (node (lf 270359) (lf 15101288605) (lf 3506545) (lf 112163608428608)) (node (lf 499763) (lf 16040911047) (lf 918823944650850332) (lf 114355585286164)) (node (lf 138551150198940) (lf 16846250203) (lf 112163609403468) (lf 828753595465138214))) (node (node (lf 113259295359110) (lf 8781650092016033906830) (lf 3440961) (lf 83570400428056)) (node (lf 2214830097) (lf 794719) (lf 3539327) (lf 138546787516480)) (node (lf 93696104730989123407855638) (lf 1941613) (lf 117660831105070) (lf 12818743364)) (node (lf 1630403) (lf 115457138689183988937637950) (lf 117658683834454) (lf 891806189405896746))))))
set_option maxRecDepth 524288 in
private def p12139 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4621c1c33d02310c7e18f838283f7014c1b781fa911f0d4c43a425586a20d9a0fdc25503f5223612e82088e5f0f2c397488b8692009c08c445d88ba114a276c3cf08f311e4276443b805210ea3bfc371070e074404340098012003c02647598efe05cc3ac436586a60d9226ac4d50705135e1c1888509ad22261d2836490f70d441b240a7814e21ea443c315053d110601384410231221622c8118910710bc24d443d884210f2313c627032e18a2392c43508a60462142c7250e120a14327443b809a0036006807080d710ec035488186a207e243fc379072921f6028806a825f0dc4097487b879a06aa43cc39b074d1c2e0ea823883c7078c1eb844c8ca3107c27cc10b09f11936328864d0e120a2c327464d85260a1c32646518ca21c2c14487128867009c219820287630ecc1d84299862a0a62438c0b707ae06e2218c1dd08611cee1a482068e5f0294155472b87760f3a332c10703aa10540cd81ee8cc3030c0e0465b8cb61cec33282890e5d196e32d829305161caa32dc661050e196a04ec09d10e113de08784f68e4b0a0c147864c8cb31c943308665051a1962392c879051e0a4c39248798e760a44390487781fe104403480c090d311344344471813a0f04075847102fd12e617f809709720c4a43ac02f024121ce04880fd01a921c61e0817e90df02741e084868db70f5c1ea86da90db11fc0f944b7896e12f2249c44b09051106249820681830e0422040bf817e030400a486989b20e9a432c08510a6130418843b18762103242fc39d029921762158452888301cc1cd844090b301cc04243ef87de215e263847c89eb043c27a44e389c60e9a262c41d098a0c42249c459092502860508188909f0f8416c45bf852613d227fc07309f307c427c8084813f027c0c444fd820213ee20f81f089f310fc24144f7884207c227ac42103e213c642d831289df035c42f831289c311e42704445888a120a271c31309bf130c26f44dd885e123a262c3ef098e12f225cc42d0975121e075844e888302141d3844109c107a61f6833f07dd005e0f4801687130bfc1c4443d83c221621b9c1e7087908e60f08868840b07dc102420b83ee219209ac373026907ce0f081f2829b079c0a641f983f2082a108c1f90421053e0f3814e83f707ec11c448583c2213a0f7c1e103dd07b60f081ec841b07e4106420f83f2083a150c1fd05410a8e0fe82a285a70c04169426d860a09b223cc487090911ae243846a8883121c22040eb898a03aa225c4c5089510fe262843e888b1314222445988f21162255c4b9095510ee25c843a89b7137426d44c789ee13d225bc4f7096d128e27b84a2889b13ec226442d89f610b225ac4fb0969129627d84a488e713ec239446d89f611b2254c4e30951128627184a0894f13c4253432189de0c82212c4ef084912b627784ac87ff13fc1ff444f89fa0ffa226c4f907fd0c86263832081d7113c075442d889a03aa002c42d000910a62148004884b109400241b983c606e20ddc1e303750b4618082d0846f07ec11b423b83f608ea11ac1fb04690c3e17f830e861b0bfc1864439821e16fa1edc1e907b50c460868310810f0dcc043430b84022172184c1f70871090e1008242860f07e442b427f861609fa123c201048d0906100824084f30c2c13c4277861609da13ec30b04f9061e0f58186831307ac0c4418b83d6062a0e1c1e9038506fe0f481be837b07a40de4157822e055a0acc11702b108760ff821c85570c24155418583d606120adc11702b5087e0ff821e843707fc10d42458402091216cc30705b113a605484bf088713a42214653804a081a237c4e908dd081e0fb82068b7f0bfc210830e89cf0a3432944c98202072405b80d488c7043c23143db87b606fa189c2ff0625119e0f5809f0309119627484e688bf117c2b5446385fe1084187885b03e1117e2ec81c90b7d10de25c8436887b01cc0a741c183d20702218c1e907b607021d4c40f076a0fb2097c051026d021e02b8136802f0a4c086841d05fe0e6c0f38073035a12ec26084fb09ba113423384f9087a136c435814f010a021c1d383a9025e0d4c0178051002e0dc419c813708ca118c25c84e30862132422f80050642048404c83bf01d60ffc05a83d3038121ae1cd81e700e60532434c41503dd0c4617f841d05260c42433c1f704ae08161a08204826b015c09a417f83ca05fa245c4350915219600e82048ca70a4c143865290c711ec430c4fb08cd217e25e844989ee1122121c05f0485217602f824490b30bfc08788590622216e24184c3898a130a42cc10f03e5134619084d1070d215e1ab8037042110d6278843490ab00a403844d589221152101c1f70405134626884ef098d08260fb82088923138c26a4433892210cc22b8118893f127c277848888730d1401282088713040c075830f089a13ec25d4385893e13bc21c431d87120c741c244cb863e0d9213dc30b04f5118642a8460892b13bc24f4427884e1252259c4ef08c110be21784b2885710ac26544978856125a42ac4ef09a11176278845c88b713bc22d485389ba10f2050c0a3014200520f8c1e103e12016402882d04ba2072402c25504a620920aec80510a605ac0ae880e900b059c402485390a620160b7815f1009214e4018163103121460cd819d0aa11e6e00d8023003e1e6a427c10f03dd) (ReplayFast.packedGroup 6 0x1e4c11f836906b2080e1ae8202847f0bfc2f3823c843702ec048821f05c2090c10d825704b21d5c1718394843f0b5415682e3055e0ac410f423d86b60f1419a421f8e82001c3bd80bb05fa108c0c4420390260b32048c32906f2017c11e823f04060ab410d8257060a0bfc15982e5055e1d6c14180910d6d086e18282ff055a1c62101c00705460c1418187990f2a1df41a282a1095e125c0d38001003a08343a68789045e086a02fc30105fe0ab41578710800f0a8c18082fd05fe080c1d2805f06961d0414a8249049a096c3b98751000e0a9c10f837d06f6103418b8285042608fc388428584920abc142421f85521d0417e82ff10ca0c2c13a821305ae03e418c8712800f1dcc18182ff000e0c2c17182db0e720fa41b14007860a0c0c17f8329063e08fc10f872905be001a18fc30106061cd214ac2a304060e9419d830505fe0a5425384ab09a6133418f833886970a8c101805f0ee2080c151805f046e0d2c24d405f8676017a1a5c42f069512360b98760875712a424c42038756080c151833b0f2a009c0d34203804e0a8c19d820280a70084029849f04110eae3be83ab054510ce24d842f05410eae0a083aa86c704fc3b540bb81760a8c1a6c1730eb50d2e150877680bf095c02f830505fe095c1d28294840f0c0418182ff0e1a0af439940bb81760d8c1518207069905160b78755028a1db2103c337004e080e0d3816f02821db2029c3050602014a05dc2a30406081c1a580bb0e9a095c01382050e9102ee19b801d034e1e5412b80ba840f1d2c19b801d034e1e4a101c2a304060dfc096834c84070cdc01381a704060d2c3ca420382e61d8a0d3c20709ba0a8202fc1a7040500a6014805e87571d6c0b8876a85430eac180830305410dbe1d583010606224422884ad0541081618083030756081426e82a085471d9418083030f0200943cb808b054610bc39d4235860a0c041b78234846f0c14181888081770cdc219405380a608da038c0310419017e02f807080ab12cc02a813701761092142c637050a1c1c1448702834f12a4246409f834e027a409c0f704f902ae0cd80aa86c30d84206418983120da20f8c10b03e10f461e881f28f6b107420986fe8c8f04143234417882e226a060c29101811ece3da87b304ae096c3d747b38f66097440f47b5905e209412c87b48fb310641874445849a207211dc41d04761112270c4e10ff113ee27d84e189c20e9a338c33d06860d244254197832e19c2371c845041e1fb2336c66d0fb11b1e37186df051a1b820ccc1990d8d1f6644488988b4b1f642d247f9883e07ca3fac34908651f6644e81a1112d0e9e20f83a689c71074271466d9112041c080866c8b4b16942a8417f82fe03940dc44ef821a01a4277464983b2192225cc0b909711c2e01b81208c73075431c462f83a6071c31746d59022205c128881288f30ed4207810b033a1c2c23c872a8c9705b43ec4647820e03f4318463d86ea0e5231cc1cf0da918b63168647033e18a2316c19b033a18b231bc2850c95189e3fa87f304a21fe201fc03f0c4e06840cc8638807f191c31681950c79004e0ea81d30c6d002e005801300e1003610b803e800f001c006428385061a1a44ec897032e14e2448c01f112116962ec81950b491b3e0e686ce911f106c0f746a388b6223a34dc69b0daa0734351489b8832106c37b4889821e040c084866890a30c0c444453f90a217640cf853e913319f407e86a08963025c258469b83a6071c34d4877822a045c2e588770b550e2605c8388912f14fc0cc8592890b11e4242411f833a047a279c09103a603f40f7847f0906110c22584f28d07104c048868281df101c204815501de062a276c1a10cca0ed427643a1881e0e82444c3bb03c50e8608183a081df03bc0e146858226045c0c343a183b20e82341c0fd061e12fc25e8443089213ce44480a887430ed4341830e873f13cc1f6435986b20da2167c3a1073d09b6167826c8963041c04881d309611a0e25f84bd08ca131c1e783f707510a0e34182830d09201623284c7076a201244ac41906250296052818a900b0fac1fb83ce886b03bc0c54429886a10a2222c41d061902ae083809103a6111405547b1900a1ed43d782510f61047e0e9848a81bf0d5c08f40ad80460462055c0ad01be02aa444c0e501a90b3615582cc8d9b1b340cf81930ce51b3636681910d211bf633f819f0df921de06481c287a311e41e84871881e0ed41e744f188320424189429d821e0a72274c4e90625122e21c885b09090a7621084f10909082e11583150539011600e80450916082a432c2650485086e01e821a8087006c0214471860611c225cc10909710ce619c888890b30a4443b44ff821613fa392c10d10c916fe00f81188a8f042c42c4123821a16fa051c0a3024507460e88870890b1084242418986b20d6c206417f877a05fa091c1230311010e392804287630ec40ad45458a8a151c19a46258202042c0838624873f0e7c19a486580e60a4c432489380c60b5c122485f8206035a26fc4190e550e0e00d8382896302a4222c44503dd1286087842103e6216c21c423b89be0e9a026c0290099083e01b8357041d000e128836f096210bc250848f0476000c102473b891e1cea03dc07b10bd0ebe1bc824083830f8406481c0823f00dc08f43ad875a0ebc0dc48918686)) (q (ReplayFast.packedGroup 6 0xbcc14f417180c6000c0b881e305e6177c28e82410982214c2bc82650a8e01a417b855c83c70b140314171858a147414985ec823f0bb4001406380c6000c17b82ed0a62152c08f826480c7025c0cf83bb0006099420d81070962018c436819f088611940548171079d018e083841b033e07bc24184c305ee0bb421c85668007000c31180630aa6067c132841b09e615b4083819f04de0bbc30d848b0fb212fc2218465015205c4166406380060b142f94003856e018c15982c1000609940ea84628007079c30b85fd04f2103c18182ab0006139416c88708007080422681e307aa000a031c2b703ce0ccc192832f065614fc031855105ae103c43884e504ee152c156854506060b4422681e304f509de16b887109d6130c272840f03ce07fc10082ff074214c4172854907aa11341868397073a0a0413b406384ca0b7c29f81d500c60aa216fc53f04ca1054279427b87aa09ea15bc2b70b150aa6154848b0c2d0ade16f82b704c9018e0ea83b5081e13b408383f700c50ade207853509da0eec1de82b685bf0acc16082df0b1609941da840f03aa15fc2c284850e550b7e2c582d9833a099216bc333064a0cbc19581ff07760ef42a2872f0a7109e60ff83bb077a09e216ac52d00e6162a169c1e70af10aae155861284f7080413d42d18736153a137c1ff012e025413742cd883207fc1e784df077a09ba15bc1ff0ae21cbc2bf427784ee150a001c60b000616e2155c39b0b090aa6177856a854f094c41e42a583ae21cc2498664853301a4392429787aa10541f642958336099207ac0f50819061e1e18186850b030c0de428380360d0c26b427d86ae1c2a137c5a90e5e1822132c26504de1742132c5d50a3615dc392851b04ca177417982f70b8a01a42ad426f84ca0bb42ee426584de09942ad82f50b8a0e042ea426f8baa09bc2e885770736146c086829309c509be13282ef0ab5099613e826505d61742132c28505061764207826f0aee079c10082ff02060c3c25d84c3089e078c1324285852e15da141c2950506174420982850b9a0f5405c82b10b92040c17f857703ce0c3c1c484bb096a0b44152844d052f0e6c2ea42958aee01cc28d428585c209f2141c2eb04fb17142ea857710b2146a0b1c16302bd09ee2a480030a7509e62cf872f0bf909be0ff83bd0776164c39785c884cb16b41ea80030b9909661f983f1081909561ba8377081909361a48440848f0e441c68334848b09444144191848a06440c7867e848b19cc0cd86c88487098c43f4241821a2252052c3cb014908f611e84ce82c7058c0b781730f85057e0af816102da203a0afc7d102be1f1204fc3c3013d08fe0e484fc844f0e1c2308086843f0c8c1ca421b862612dc1694219851e13ba071c1cf01c5080e0ce819b0d1107e61bc8244834f0d2419e8822832702fc06e418984de08841308298825f04bc2598451112105fe1a184d5112101460288424828b10540ce823908fe201423e40f7867a0e0c42e825481c70ed41eb840f02a2064c1cf846d08e605fa05dc31110b61fe2031c3ed10ae223a030c64f05221c4a02fc3ef03dd001e13b8279081203dc15540038192213a000c063060a0bfc001805f00020b8c396400180c6001c18182ff000201840fc400185620a0405d800100c60abc02f800305fe038c13b81ff028a0b8c30c40e380be018c0018001000e02ec17e82ff0806101c205818905c20b8c0d387228007018c18082ff01c60abc388806301c60abc18282ff0e120a0405d800100c6038c15782ff000609dc0ff85e70289000e05d800101c60abc1f2800705460c0417e8403080e102c15881890f1a1e4c17082a10ef618f4001879881c70c0c17f806301c607e618182ff0e1e018e15e8062834f1e34125877a80c70ab416d8062828b09dc13d821901e20b641ee83df0669038e0038061858a0b0c346873706060bfc37a83fb01c60fd4030405f80be081a030c1a107a1000603082a3000e087c117821b060a0c0c00087770e921e141a2801d0062083421384890412219c12c81450f290006151800700c2086c10f822f034e10cc00041a78ee2080c3a34001860a0c0c0fc820d0636000401881a70e89087e10d830506061e1c3c9877b068a069c15080011106083210dc229044e1d2c3bd879304070074048c345034d0186030830305fe024416d870e81230184031c30106061c32030c00701760c0417e82ff05020244101821b00c608fc120824500c20abc3bd8741048609f410f83190e21090e18082fd05fe100c2038189056e1c4211fc21b000e0c1418182ff049209943bd8751047e089c11787710e8a020401882970756083211fc20306020bfc1568710847b116444840638436080c0488007017603c40318245048e09943bd823d050208fc15b835906d20d7413e423f86020bfc388423d8ea20c0417f82b5045e1d14040865e843f0aa413a80f884370a8c1a282030122086c1248265043e0a84217848f06120824010874e843f1234151421b86020bfc185821b0eaa0964156871c84370d14150842f091e086c12c80210411086e1a2874f004a069a101c2ad04360a8c048821f05c2080415982b1055e0b8c11f82a1085e123c00380bb05460bfc14083950bce080c3cc876304ae0c22101c36906b208f4101423f855e0ac4159821b0122080400380bb0502) (ReplayFast.packedGroup 6 0x10fc26c808502ca0e9a05ac055013a072405b84f708f6218423981bb07f20f640a680730a5214940e182e70a3d01be08b811500aa0f6c04e85b70a2e16ec435846909860c4202ac09d022e04540da818d00aa176c310852f0736107c08581f300ea000414985f10c320ad403785c1037e06f40bd83d3016a05f42d3406f80aa06d4310852f0bb602741cd841f031a042c0f98075052618642f882b50c0e0a442fc82dd0c1e000403981e7017a0f6443781790346169a02ac1b500de0154080810b020e144428681c5034606a428b851501c614aa02ac06f082a06d40c68117022a07cc02a83d307f20f541eb81bf0b6a16ec28b807505220a4c2d882dd0b6d01560378415036a06340f9847b025604a404e81e700aa068c0d481d501d2041406080f70a55041604e8113022a0e6c30e83b50ffa052c3f440c188f6105404e81e70182187407bc3bd076a1dbc22640c188f6105404e81e700ea000422680c1077a0f0407b860281d311f4263847b082a02740af85a10b460e6c03a83b507d60e94420405580de10540da818d03e611ec04e80e900aa057c082839b02f30274039818d03e6120c0f3807502f200040d280eb0a6e165404b82b90b35041608285a082f30274039847b0906079c08b811300ea0004149844d01d60ee4049818b0b4616542ce83bb056a166a0afc09d022e044c2948515073602940bd818f0a42145c428852a80ab01bc20a81b5031a07cc074848302be05e4286850108f611cc241844b00de06d4095812903aa015428b81c510e614420bcc1f308f602740f3817900ea0004060844c82f3027403981f30906079c2a6809501d60bfc18186110bfe0ad42f5415f813a079c1fe839b0a521534039809501d503a623d847300de06d40958129013a045c08a80b5037a03a41cd85bb0a52142c0e5810500aa1682082c117022602940c785ff08f21872074c117022a02d40de80e901ce11f4263847b10c201bc20a81b5025604a404e81e7029e0534226835502be04141e083bb03aa06e40d9879f10ea11740bc41b98b1e063c2de4179882a006c08c81d503d1041623d886101ce02740a68117022a02d40de85210b6617fc082807482bf11ec08b8115016a06f42398113014a05e4280851702be14520bcc1170226029423d809d03ce1054074844d022a02d40de847301ee16842dd850b02bf072c02a40f788f62184073809d029a045c08a80b5037a01d4145829301ee041415a85ae820b072c0d9879f101602041d287ad0286203207bc1170226029408a80b5037a179c2fd85b70b3a084c0e581b3077a201c3cf80f7101501d624084db090610fc04e8115074e05942a3406f836a045c1938331022a14642e98075020a02d40de85ab016e02f42ac85cb00de051c1748394820b06d403a85d3082202741cd851900e606e40f38117022604142c880a5031e068c2e385d70a7a0c0c1dd8097090d04160da80750ba614640dc812b025204142ac815f03b205e417585ce820b10440dc8505013a045c08a81c500de16ac0a381cf02a20dfc02a879f0f5a11d404084db10f101d628c8075020a156429e81c5034606a42d5859101c6175a0dcc3d307aa0f5c43b417d88f602740f3839b083e113406083c10a41030623d88610906079c039810b06e605f4075406f88220274033806f0182170a02ac09d022e044c08a81510fe21f7440581b90f3e04cc08d83830036015422841b5822e05720c7c117022607820bdc117022604540df81bd080a10d20bcc09d022a1314392816586fe019c0a3415f864e0cc408a83950016051a086c1e5022e044c08a88090ff61f940d980c9836a05e40bd8486813f09a4005409d8b0e027404f85730192155417c857b031e15d40e382f10b060a3414e40c9813a15d42c381d305da057c2c1409f822e04540ee83da813b15d42c681e30aaa04040ed848308f6112c239809d0b0203242b981df03a207bc0b2810c813b15d408081db08fa131c241844b08fe11bc0c781d7022602e41ea829707520a9406a85890a66059404f82bb0ade02742be41ef899215d20c7c5750226066c0ce818f0a66162404f856e83c716342ba81c50ae6072c2c3851305de048c2c141e1834a061a0edc57503aa045c08982390cca06340c7853308ce15ba0e2c117022a076c14241c3851a13d20afc1230a25043608b815e81930324086417183aa1ad208fc103020203fc321410d822e04541f081c280eb040407f8518800701d408f8003057e0b0c2f4851d021a02ec132407580ea17b208fc29500ea1504163800280eb0b0c0014063873621a2003c429008d000e1328007023e185c296858b00060c4430f4003800e14b408f8617000601d40e281f5002e187a001c0070006018c176861680c7001c16a852d00c60a4c30f406383c2001c031855100060b8c30681ff08420a742d2872f05ee181425c856a80eb001c00182f708bd018e00382c50bdd001e00382c5000e0acc03185e2800f07fc0f7872f023e05c400182e3040209bc0f1800708320bfc32682410a3a12ec08685410bda179416985970bc2129404a83bd073201d4216826d0899090627882410a1d042608484e883c709bc08f81e3000509be15781ef823e05c403180030c020bcc2fa82f70ac215fc14c852282e3018c2fe82af0bd1018e001806305da05c416285e883c7))) (q (q (ReplayFast.packedGroup 6 0xa041c9812902820dfc0c682ed05ee049414f82c5044204c6336810f049a048a081c6eb0d82040c37440938de6024c33d41238fc220dc3d1811706a6032400d410f8d36030c21e84e307361afc0e68692814302840b9810e81430a9c3dc408987e2028404483a281b7036c08fc24d02da05bc3eb411d849a1eda07cc24d0eb1036e12680da80c303e436384a100c1046e1d98660822f0d241a3833d1099044e08986fb09c61bfa089c43d022504563fa883a81eb03d40ea81c70db9044e270873c821f1e9c12987cc81cf099c14f40d781ce02c2013c08f004e076406b410d8dde10f4391410982de209a009c0130c9218c2083c109020e19f2084c19f03361be2083c19d0d1d0036380800d0d4903160628825088a207a082c7f51021040e1cd84e2811b02340ad40f781ee1b9c0ec869c81f31c1c25086de81ef07540e986aa81eb1b4c0e786fa81e7071c0ea84a10db903a636c86eb03961c9a073c16f0c95038e37486d703961c8a047c08f01c6198c145872c81c70a1c149865c81c3038437781d90d3d03860e9817080e701cc06e40db906620d412787b6811f199c39e82890e610236046808e81b3036c06c40ab815612843738675001a1a7206dc4e70cae0a2438d402781820a4c14380130c81008e0138022817707ac05d4023803e008c3d440d98caa1c64145871e81af1ae431a82890d750356358872703ae1baa069c32d043d02160028084818b031412b8244818b20b4125882e818303040ea81d90d41030635e81d30df5026e06086fa80fb1a1403e408f811e026a061c0c303a6073436940c38d42071c34c40ab8e2e1a1c37080ab0d51017e20a805e814b07540a24073818a03cc03980c3014902ae20a80aa819300c401787e2814b02941f140c1876a1be205fc6e7076a1b9205ec2c3058a06aa05dc09d00ef0f241e380768173036c06c809a816b20640b987c6816302d441f40af816202bc04d40b78de2065436540b582e61f3a053c371044d02661a286528113026404440a581320952050c09904b1027e04c83b0813b0264206409b81f20266126878302e61d7204bc2490fe9011e19e8046812b080c376819f0ced024e04b8108808f00bc00dc3830036114422b845308b610dc215812102ea0d9c053804681130d7c1b040038006091a042c0030325020e00180be80fb000c050407980060b3a00ac003002901de001833480eb098c1d7407381e603d2029c25300a501be08780ba80d310843da400180021d7a02ac0010ee9010e0008790803300043c7400d83b21a0a005c1e508e1001e03e800c800b015417b805505da001c2ac8005022e045402a83db039a16aa003c005022e045402a83db000e071c2ab400783a6001603a8007000a16442108055013a04542d081c30b320e4c0a380670a2a0a4c27f4005800e01a40378117022a01541ed800b0aae010c2d58117022a01541ed809d000a05242dd8421022e045402a83db038616c41c9814700ce021428b4005822e045402a83db013a16ec27b81c30032120c2d880e700e601e403b844b0009010e08b811500aa0f6c04e839b0b75002e08b8113001605443ee401989ee218c0a7400b80de02740988133000e01a417f805507ca079c08b814b0292047400c8083084213dc23d800b011202dc0db82490726140c226880d077e0d0c268400b89ee120c08b809d023601a417f805503ce03ac04a809902ee200c005837f0726050c3d6812b0252007c405879f067a0e0c02184510126141c212400b822e20341a18115028e019c210812900161e7c12480430506021614984f88107045c03482ff022a01541ed8559014a14642e9841d0526086408685c30726027c0a34019813a05240a582ff03ce06cc00c80c880d3043c08185588033108420e85d2800f01d42ce806f013a045c08a805507b616dc098856500d202dc284809d03ce173c293811f0c2208fc039865109060004225843f01d6034c04180950136026400c800680d3015408a8067028e0e4c2fb80690a4d01d60428527010a173c2b280b50bee045c08a805507b616dc037809d022601a400587ab0296184411f829100e902d608b81130202045402a83db0b6e02dc1c9814700ce149c05a848303e207b420d818d030e185205ac44b01ad021608b811500aa0f6c0428089016a155c05e82e70ac502d608b811500aa0f6c05b80b905ce16d2044c117022a01541ed80890b6202dc2af4089822e045402a83db014a022414784f4814b16ac05b855881270a3c21084f900d2024a044c089016e1442044c117022a01541ed8516810b027404280730a32027404280730a220274037808509ee120c22581130292045c3ee80e102c20352002c113022e1f7402a83e5022a09241c981470fce019c1b8834301a614041c3808900461244002408580aa02141c984630ab2174c2e1841d04321462049c10f013a15a405a855e810b04540a38067010a024c2ac856902461442049c2ff022e044c052809d03ce040c06b842d0892024c23e818509ee068c2e380970a790216223847b10be021205ac39b051a13ea042c4f70ab101be03780850b9e159404e85270c2221ac431823e810b01bc04e8115016a14642ac85d300e603fc20e886b052611a4430843f09b202140b28878816b027408a810f016a14442b48073073621ac149846910c2) (ReplayFast.packedGroup 6 0x1601780310145000e014812d0286000c42a805d025219c4415883110461fdc034888b003a114422a84b3092204fc3bf881480070cf442a805d00b2016c001804b00ca009405684510966093440e87f3010e04fc0d6801b1021000e093804310aa003c027800300ba04a409f8017008e1b54313824d067a207441287df10360d4c01b805308a212cc213845b000a00b4043821104fa05240d8800a80a702b40124047867a00743fa8105103a1fcc4128047035a0764053404f82520314031404390aa016c02e8129050204fc0a180c50fea04144128047074a10c406a403d8dfa066c0ce869080770f0c03e40398c76190c0ca862a8063100420284090cc2017a017c15702360562012c24d0f910086135820a803b008434f801d0d5e013c358401d80421a7c00e841b0c66042c0f9847d098e0bb435a80e1076a0b6c14b86ac80431a7c0ce801d8d62007401082930c65008634f80210cd600740cd843c80431acc16586a6803b1abc35982c90d4d00660b4803a80030004075400780020ffa001c225007a0132000c2a3069a001c00c8001062a0c0c17f8003045600e4159870e8007000418a800305460bfc00e809100421e1411081890e0e01cc128879480430a8c00e80910ec20264244842700de1d2200ec01d004a1d0a003c007054605cc3a740198002001c00182a3049209a413087570ea21d4c035849509120c243a74001854605cc0004007800e0a8c0018043003201540108030800f0a8c003802f067e01c4010825d040a014c3c5826100ea0b6c14f407586021c12038c2a3005e0dbc3bb403184ba0812017c0030efa00841518345000e000c3ca82a1085e123c0178208800f000c00380710ef9001e151833f060a0c0c03a822d044601c43a2877100620834003849c80eb01d4038877a80eb01c403a822b0e8901d61c18451084e08dc110877080e30a8c010809100061e540388489084e01d4110878480eb08dc0378793045a1d22039c0910f15000e151814100e6000c0b5876680e705bc151407186822232037c305060601c2035c251046900e607c803880cb03e4057405f81f2027a01dc16b0075015e11e805e802b09343e5401380260054345401780ca191c00b402d835e015c016406980d20944426806904a204fc0b78836807308ac01c4069849a211a032c0fd01fe040431440638fea207a030c1731099017e19e83a504b6132c0bf403b849a1f5a01cc04d087600e401d80b8809f01bc3194047818e074c0e38696808b0d4c023402f8492221a016c371026d00ae1a981208037006c0e980ba804f0e9441c401b8d9e1a7200bc6250cd100560cb8678801f05040074013816e06840cc400f800600340074011820e18b41478094801f047c05a400d82d2059c0b587d0800f007c44240058966116c09a87ff01be1f6a001c00305de01dc0028003057a03da002c12b02520504092824d000e1f8401787a28007000c00782c300ee05040c6800501ee0bd403c4005800606a4094812b001e0b0c09280770282050c0c680b1023a0ac40308249000a0d3c18d82f5015600340648081008a048a007c0030586039a002c7f5106e1f8402387a280070504002800305ea01dc124818d01ee045405f84a10e2e0ed438a400d81ee08740168007822e093441b87e10f460d4c00d4005800a000c0a0818d00f10016133829f000704a400382c5035601dc0a08143031a04940958231001e0bd417080d70f3609240ba800506fe00440b1821500060554006801301820a4c34d400d8cda0454099801501360034340401588c61cfc36d805e8023023c32d8027076a0452007c00702520b140958231024a01dc21181ab03d605d409e814102860dfc0c680d3001e032c17280110cb2058c0c1801501b601d403980fb002e00ac05286f70522190a015c66305221cf200bc28f051a1284322401582c61e6c0158175000a03640998217002e054c00a804f00d5005e07180e901e60222008c141000e035a007c2fb0222070407886590186058c0ad808d0022003c03f827501b5001e133829b00ee108c0958125050204a409e814102860dfc0c682c5055e088405e817503d6024c1728207000e08cc1bc82710486224c0fc833701ba004407d80ef02c6060c04f809d07a6019400b806903aa1be437a86c30dee105c1dd81e700c5005e0b6801680cb1e6c0874007805600140c681630302001c042808301f603b403280ef04fe0054050839702a603d4089823b0c710286050812281270dfc0c682fb038204c2034c1130d8a0e6c39e401780d210f41898093097e12f410d84430946097c07280a903ee18a433f80170cdd03be0868103087a0294390407780ee0afc0778141031a0e4c14f807881df0b0c03b40c78d3e0734368407584e601d205dc1c70d2901de176807681130a4c31f407782560494063838b07260e3c094813d0282050c0c6807700f3018406b407787e60fc417b800506fe06341628231017a05d40f580770176022403c827301de03c432c80db018503c607880b080d71e6c08b8119049a05bc22b806b0f7d030e061879b0265030e061869b052618bc31f4133822a0edc087c119049a114441b87e10d461e8a078c66d021d031e1c9838f027a050409981c107b610c407880c703f20bb4002829f05360b1411081ab04fe055403c41338256)) (q (ReplayFast.packedGroup 4 0x12c093803d00760642001c129045608bc020801f005e005c0078011009609241148671000600842288453084e116c21580071086049c00e87ea800f0e94422812706a21fb43718367006e00ac13583cd0015000e00386710042114c215887b00061eea010c0230231001e338884b0f7a210c3bc817f0b7e0dac1b8836d08a21154400842708b6124418e81270272001c3f5401f812e0042003c015060e083c06f827d07ce0f04003400b82ea002a00ec03706ae083c090826b050e0a2c0ba800b059200e200bc011049208ac00e401380c21f52008c22b00260af4126822b045e0104094802f00960b0c0084013849a006a001c05710890006000812d00590006410802d034e00bc00b88250026032c00187af004a034406680cf1046022c0fe881102721fcc1b8801f0ed2049c2df87df025e11441a9832100a20eb401980350001000e1348002802700843d7813f00250086016802f002e0094010813902da2042010c3150456007c3f9829f04c20084018402980520092018c067104a20743d881fb070a21f2017c02d024e006c411800f104a0e940d387df06ca133c22c8052805b09343d0402982e6209a003c00708d601ea00ac01502e6210200ec7f5003721240b987d2802f0504009c109102100060008476801700fc366828b0025) (q (ReplayFast.packedGroup 2 0x2c09f800d000d000600481290022000409d813f08760134002815c801704a4000c00f0032002c000401182520924000c0410fea0064000400b8492221c3d94007849a0002001c01104921fd4007822f000604a41158041005e001c09f81670036009c00a4007825208ac1178041005e000c008806d0092) (ReplayFast.packedGroup 1 0x93400180010256004c02281250fde05cc3e0400180021e740b987a48007093400c80288003000c00080410166)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12139 : (runProg 6 (evenMask 217) (s12139,get4 s12139 0) p12139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h82 h84 h86 h88 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s12139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7450 u98 98),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u113 (R u65 Z1704 65) 113),(R u127 Z3249 127),(R Z4684 u120 120)⟩,⟨Z366,Z2030,Z3617,(R Z5010 u96 96)⟩,⟨(R u15 Z761 15),(R u63 (R u15 Z2417 15) 63),(R Z3895 u72 72),(R Z5752 u96 96)⟩,⟨Z1370,Z2767,(R Z4350 u87 87),(R (R Z6567 u98 98) u122 122)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7646 u98 98) u105 105),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u108 Z1849 108),(R u63 Z3274 63),(R Z4726 u120 120)⟩,⟨(R u79 Z550 79),(R Z2104 u42 42),Z3665,(R Z5144 u96 96)⟩,⟨(R (R Z941 u17 17) u20 20),(R u49 (R Z2524 u17 17) 49),(R Z4026 u72 72),Z5812⟩,⟨Z1413,(R u127 Z2849 127),(R Z4458 u120 120),(R Z6819 u98 98)⟩⟩,⟨⟨⟨Z141,(R Z7731 u122 122),Z141,Z141⟩,Z1918,Z3399,(R (R Z4851 u72 72) u96 96)⟩,⟨(R u79 Z646 79),(R u108 (R u106 Z2281 106) 108),Z3761,(R (R Z5455 u87 87) u96 96)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R u49 Z2547 49),(R Z4084 u36 36),(R Z5915 u98 98)⟩,⟨Z1497,(R u63 Z3037 63),Z4510,(R (R Z7058 u74 74) u98 98)⟩⟩,⟨⟨(R u65 Z233 65),(R u110 Z1952 110),Z3517,(R Z4899 u72 72)⟩,⟨(R u15 Z728 15),(R u110 (R u106 Z2379 106) 110),Z3832,(R (R Z5713 u36 36) u96 96)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R u113 Z2634 113),Z4168,(R (R Z6147 u74 74) u105 105)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u127 Z3166 127),(R Z4560 u36 36),(R Z7343 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7581,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1737 u42 42),(R u127 Z3257 127),Z4692⟩,⟨(R u1 Z414 1),Z2039,Z3632,Z5027⟩,⟨(R u15 Z765 15),(R u127 (R u79 Z2446 79) 127),Z3959,(R Z5764 u36 36)⟩,⟨Z1392,(R Z2779 u22 22),(R Z4362 u87 87),Z6595⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7660,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u108 Z1853 108),Z3319,(R (R Z4740 u72 72) u96 96)⟩,⟨(R Z588 u44 44),(R u108 Z2224 108),Z3691,(R Z5153 u36 36)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R u113 Z2530 113),(R (R Z4038 u72 72) u120 120),Z5824⟩,⟨(R u84 Z1440 84),(R Z2884 u24 24),Z4468,(R (R Z6891 u74 74) u98 98)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z7753 u98 98) u122 122),(R u84 Z183 84),(R u84 Z183 84)⟩,Z1924,Z3452,(R (R Z4858 u72 72) u96 96)⟩,⟨(R u79 Z660 79),(R u108 Z2285 108),Z3769,(R (R Z5605 u96 96) u120 120)⟩,⟨Z1141,(R u49 (R u18 Z2551 18) 49),Z4104,(R Z6007 u105 105)⟩,⟨Z1503,(R u127 Z3062 127),(R Z4532 u96 96),(R (R Z7108 u74 74) u98 98)⟩⟩,⟨⟨Z262,(R u110 Z1965 110),Z3542,(R Z4910 u96 96)⟩,⟨(R u15 Z734 15),(R u110 Z2383 110),Z3861,(R Z5721 u96 96)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z2694 u120 120),(R Z4178 u120 120),(R Z6453 u98 98)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3195,(R Z4576 u36 36),(R Z7352 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7633 u98 98),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1789 u36 36),(R u63 Z3266 63),(R Z4710 u120 120)⟩,⟨(R u26 Z471 26),Z2046,Z3639,(R Z5054 u120 120)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z2478 u46 46),(R Z3978 u72 72),(R Z5779 u36 36)⟩,⟨(R u26 Z1397 26),(R u86 Z2798 86),(R Z4426 u96 96),Z6647⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7685,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1867 u98 98),Z3325,(R (R Z4757 u72 72) u96 96)⟩,⟨Z608,(R u108 (R u106 Z2271 106) 108),Z3701,(R Z5162 u120 120)⟩,⟨Z1037,(R u113 Z2536 113),Z4052,(R Z5836 u120 120)⟩,⟨Z1455,(R u113 Z2953 113),Z4478,Z6974⟩⟩,⟨⟨(R u1 Z200 1),Z1930,Z3488,(R (R (R Z4865 u36 36) u72 72) u120 120)⟩,⟨Z688,(R Z2318 u46 46),Z3810,(R Z5654 u96 96)⟩,⟨(R u26 Z1236 26),(R u49 Z2597 49),Z4116,(R Z6063 u98 98)⟩,⟨Z1510,(R Z3096 u44 44),(R Z4540 u96 96),(R (R Z7127 u74 74) u122 122)⟩⟩,⟨⟨(R Z295 u72 72),Z2006,Z3578,Z4983⟩,⟨(R u79 Z748 79),(R u110 Z2390 110),Z3868,(R Z5730 u96 96)⟩,⟨(R u26 Z1307 26),(R u49 Z2707 49),(R Z4320 u87 87),(R Z6535 u98 98)⟩,⟨(R Z1630 u24 24),(R u110 Z3211 110),(R Z4586 u36 36),Z7412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7642 u122 122),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1808,(R u63 Z3270 63),Z4718⟩,⟨(R u15 Z524 15),(R Z2078 u72 72),Z3645,Z5134⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R u110 (R u108 Z2493 108) 110),(R (R Z4006 u72 72) u96 96),Z5792⟩,⟨Z1404,(R u63 Z2814 63),Z4434,Z6703⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7695 u98 98),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1894,Z3372,(R (R Z4827 u72 72) u96 96)⟩,⟨(R u15 Z622 15),(R u108 Z2276 108),Z3756,(R Z5169 u120 120)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R u49 Z2542 49),Z4072,Z5859⟩,⟨Z1470,Z3018,Z4500,(R Z6991 u122 122)⟩⟩,⟨⟨(R u65 Z221 65),Z1937,Z3496,(R Z4874 u72 72)⟩,⟨(R u110 Z706 110),(R Z2347 u105 105),Z3826,(R Z5677 u120 120)⟩,⟨(R Z1285 u90 90),(R u113 Z2621 113),(R Z4146 u96 96),(R (R Z6130 u74 74) u98 98)⟩,⟨(R u26 Z1519 26),(R u63 Z3140 63),(R Z4548 u96 96),(R (R Z7157 u74 74) u122 122)⟩⟩,⟨⟨(R u15 Z317 15),Z2025,Z3613,(R Z5004 u96 96)⟩,⟨(R u79 Z757 79),(R u110 Z2394 110),Z3880,(R Z5748 u96 96)⟩,⟨Z1355,(R u113 Z2732 113),(R (R Z4332 u36 36) u87 87),(R Z6557 u98 98)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u63 Z3238 63),Z4618,Z7432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z7567,(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1733 u36 36) u42 42),(R u127 Z3250 127),Z4686⟩,⟨(R Z374 u24 24),Z2032,Z3618,(R Z5012 u36 36)⟩,⟨(R u15 Z762 15),(R u63 (R u15 Z2420 15) 63),Z3903,(R Z5753 u36 36)⟩,⟨Z1371,(R Z2776 u22 22),(R Z4354 u87 87),(R (R Z6568 u98 98) u122 122)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z7649 u98 98),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,Z1850,(R (R Z3316 u96 96) u120 120),Z4732⟩,⟨(R u79 Z555 79),(R Z2105 u42 42),Z3672,(R (R Z5145 u96 96) u120 120)⟩,⟨(R u84 Z951 84),(R u113 Z2527 113),(R Z4028 u72 72),Z5813⟩,⟨(R u84 Z1428 84),(R (R Z2855 u87 87) u120 120),Z4462,(R Z6829 u98 98)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z7738 u98 98),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1920,Z3434,(R (R Z4855 u72 72) u96 96)⟩,⟨(R u79 Z647 79),(R u108 (R u106 Z2282 106) 108),Z3762,(R (R Z5460 u87 87) u96 96)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R u49 (R u18 Z2548 18) 49),Z4092,(R Z5959 u74 74)⟩,⟨Z1499,(R u127 Z3051 127),(R Z4518 u96 96),(R Z7096 u74 74)⟩⟩,⟨⟨(R u65 Z238 65),(R u110 Z1958 110),Z3521,(R Z4900 u72 72)⟩,⟨(R u15 Z730 15),(R u110 (R u106 Z2380 106) 110),Z3854,(R (R (R Z5714 u36 36) u96 96) u120 120)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z2647,Z4170,(R Z6159 u74 74)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3175,(R Z4568 u36 36),Z7344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7585,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1786 u36 36),(R u127 Z3261 127),Z4696⟩,⟨(R u1 Z415 1),Z2040,Z3633,Z5034⟩,⟨(R u15 Z766 15),(R u127 (R u79 Z2447 79) 127),(R Z3963 u120 120),(R (R Z5765 u36 36) u120 120)⟩,⟨Z1393,(R u86 Z2788 86),(R Z4364 u87 87),(R Z6607 u105 105)⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z7664,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,(R u108 Z1862 108),Z3320,(R Z4747 u72 72)⟩,⟨(R Z589 u44 44),(R Z2241 u105 105),Z3694,(R Z5156 u36 36)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R u113 Z2532 113),(R Z4042 u72 72),Z5833⟩,⟨(R (R Z1443 u90 90) u96 96),(R u49 Z2920 49),(R Z4470 u96 96),Z6921⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z7766 u98 98),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1925,Z3456,(R (R Z4859 u36 36) u72 72)⟩,⟨Z671,(R u108 Z2288 108),Z3794,Z5630⟩,⟨Z1142,(R u113 Z2568 113),Z4108,Z6019⟩,⟨Z1504,(R u127 Z3063 127),(R Z4534 u96 96),(R (R Z7118 u74 74) u98 98)⟩⟩,⟨⟨(R Z272 u22 22),Z1977,Z3543,Z4912⟩,⟨(R u15 Z741 15),(R u110 (R u106 Z2385 106) 110),Z3863,(R (R Z5722 u96 96) u120 120)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R u49 Z2701 49),Z4184,(R Z6495 u98 98)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3199,(R (R Z4578 u36 36) u120 120),(R Z7359 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7635,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1796,(R u63 Z3267 63),(R Z4712 u120 120)⟩,⟨Z512,Z2050,Z3641,(R (R Z5091 u87 87) u96 96)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z2479 u44 44),(R (R Z3990 u72 72) u87 87),(R (R Z5783 u36 36) u120 120)⟩,⟨(R u26 Z1398 26),(R u86 Z2799 86),(R Z4428 u96 96),(R Z6663 u105 105)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7689 u98 98),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1871,Z3326,(R Z4759 u72 72)⟩,⟨(R u108 Z611 108),(R u108 (R u106 Z2272 106) 108),Z3703,Z5163⟩,⟨Z1038,(R u113 Z2537 113),(R Z4062 u87 87),Z5853⟩,⟨Z1464,(R u113 Z2956 113),Z4490,Z6975⟩⟩,⟨⟨(R u1 Z201 1),Z1931,Z3489,(R Z4868 u72 72)⟩,⟨Z692,(R Z2319 u46 46),Z3811,(R Z5659 u96 96)⟩,⟨Z1273,(R u49 Z2598 49),Z4120,Z6071⟩,⟨(R u26 Z1512 26),Z3124,(R (R Z4542 u96 96) u120 120),(R (R Z7130 u74 74) u98 98)⟩⟩,⟨⟨(R u15 Z308 15),Z2015,Z3589,(R Z4988 u120 120)⟩,⟨(R u79 Z749 79),(R u110 (R u106 Z2391 106) 110),Z3873,(R Z5738 u96 96)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R u49 Z2719 49),(R Z4322 u87 87),(R Z6539 u98 98)⟩,⟨(R Z1631 u24 24),(R u110 Z3217 110),(R Z4588 u36 36),(R Z7424 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z7643 u98 98),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,Z1814,(R u63 Z3271 63),Z4720⟩,⟨(R u15 Z529 15),(R (R Z2080 u72 72) u120 120),Z3647,(R Z5135 u120 120)⟩,⟨Z934,(R u49 Z2509 49),(R (R Z4008 u72 72) u96 96),(R Z5793 u120 120)⟩,⟨(R u26 Z1406 26),(R u63 Z2815 63),Z4446,(R Z6713 u74 74)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7696 u98 98) u122 122),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1896,Z3378,(R Z4834 u72 72)⟩,⟨(R u15 Z630 15),(R u108 Z2278 108),Z3758,(R Z5187 u120 120)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R u49 Z2543 49),Z4076,(R Z5869 u120 120)⟩,⟨Z1471,(R u63 Z3024 63),(R Z4502 u120 120),(R Z6992 u98 98)⟩⟩,⟨⟨(R u65 Z225 65),Z1940,Z3498,(R Z4881 u72 72)⟩,⟨(R u110 Z712 110),(R u110 (R u106 Z2375 106) 110),Z3829,Z5700⟩,⟨(R Z1286 u90 90),(R u113 Z2622 113),(R Z4148 u96 96),(R (R Z6131 u74 74) u98 98)⟩,⟨(R u86 Z1534 86),(R u127 Z3154 127),(R Z4550 u96 96),(R Z7297 u98 98)⟩⟩,⟨⟨(R u15 Z320 15),Z2027,Z3614,(R Z5007 u96 96)⟩,⟨Z758,(R u110 Z2398 110),Z3881,(R Z5749 u96 96)⟩,⟨Z1356,(R u113 Z2738 113),(R Z4334 u87 87),(R Z6559 u98 98)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u63 Z3242 63),Z4634,Z7437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z7577 u122 122),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,(R Z1735 u36 36),(R u127 Z3253 127),Z4688⟩,⟨(R Z377 u24 24),Z2034,Z3619,(R Z5013 u36 36)⟩,⟨(R u15 Z763 15),(R u63 (R u15 Z2421 15) 63),(R Z3931 u96 96),(R Z5756 u36 36)⟩,⟨Z1388,(R Z2777 u22 22),(R Z4356 u87 87),(R Z6579 u105 105)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7650 u98 98),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1851,Z3317,(R Z4733 u72 72)⟩,⟨(R u79 Z557 79),Z2205,Z3680,(R Z5146 u96 96)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R u113 Z2528 113),(R Z4030 u72 72),(R Z5814 u120 120)⟩,⟨(R u84 Z1429 84),Z2871,Z4464,(R (R Z6847 u98 98) u122 122)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z7739 u98 98),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1922,Z3437,(R (R (R Z4856 u72 72) u96 96) u120 120)⟩,⟨(R u79 Z648 79),(R u108 (R u106 Z2283 106) 108),Z3763,(R Z5505 u87 87)⟩,⟨(R u86 Z1122 86),(R u49 Z2549 49),Z4098,(R Z5991 u98 98)⟩,⟨Z1500,(R u127 Z3056 127),(R Z4520 u96 96),(R (R Z7106 u74 74) u122 122)⟩⟩,⟨⟨Z244,(R u110 Z1959 110),Z3524,(R (R Z4901 u72 72) u120 120)⟩,⟨(R u15 Z731 15),(R u110 (R u106 Z2381 106) 110),Z3858,(R (R Z5715 u36 36) u96 96)⟩,⟨(R u26 Z1298 26),(R (R Z2670 u20 20) u36 36),Z4174,(R (R Z6167 u74 74) u122 122)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3177,(R Z4572 u36 36),Z7346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7586,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1787 u36 36),(R u127 Z3263 127),Z4704⟩,⟨(R u65 Z446 65),Z2044,Z3635,Z5043⟩,⟨(R u15 Z767 15),(R (R Z2475 u44 44) u46 46),(R Z3974 u72 72),(R Z5774 u36 36)⟩,⟨Z1394,(R u86 Z2789 86),(R Z4366 u87 87),Z6619⟩⟩,⟨⟨⟨Z88,Z7665,Z88,Z88⟩,Z1863,Z3321,(R Z4749 u72 72)⟩,⟨(R Z591 u44 44),(R u108 (R u106 Z2269 106) 108),Z3697,Z5160⟩,⟨(R u88 (R u84 Z1015 84) 88),(R u113 Z2534 113),(R Z4044 u72 72),Z5834⟩,⟨Z1447,(R u49 Z2929 49),(R Z4472 u96 96),Z6960⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z7767 u98 98) u122 122),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1927,Z3460,(R (R Z4860 u36 36) u72 72)⟩,⟨Z676,(R u108 Z2293 108),Z3799,(R Z5650 u120 120)⟩,⟨(R Z1153 u24 24),(R (R (R Z2593 u82 82) u98 98) u122 122),(R Z4110 u120 120),Z6023⟩,⟨(R u26 Z1506 26),Z3071,(R Z4536 u96 96),(R Z7120 u74 74)⟩⟩,⟨⟨(R u86 Z283 86),Z2001,Z3572,Z4917⟩,⟨(R u79 Z744 79),(R u110 (R u106 Z2386 106) 110),Z3864,(R Z5723 u96 96)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R u49 Z2705 49),Z4188,(R Z6511 u105 105)⟩,⟨(R Z1627 u24 24),(R Z3200 u46 46),(R (R Z4580 u36 36) u120 120),(R Z7360 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7640,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1797,(R u63 Z3268 63),Z4714⟩,⟨(R u15 Z518 15),(R Z2051 u36 36),Z3642,(R Z5128 u36 36)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u110 (R u108 Z2491 108) 110),(R Z3998 u72 72),(R Z5784 u36 36)⟩,⟨Z1400,(R Z2800 u120 120),(R Z4430 u36 36),(R Z6667 u105 105)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z7690 u98 98),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1892,Z3352,(R (R Z4765 u72 72) u120 120)⟩,⟨Z618,(R u108 Z2273 108),Z3733,Z5164⟩,⟨(R (R Z1046 u17 17) u22 22),(R u113 Z2540 113),(R Z4064 u87 87),(R Z5854 u120 120)⟩,⟨Z1465,(R u26 Z2978 26),Z4494,Z6980⟩⟩,⟨⟨(R u1 Z211 1),Z1934,Z3491,(R Z4872 u72 72)⟩,⟨(R Z694 u46 46),(R u110 Z2329 110),Z3813,(R (R Z5660 u96 96) u120 120)⟩,⟨Z1274,(R u49 Z2609 49),(R Z4130 u87 87),(R Z6079 u105 105)⟩,⟨(R u26 Z1513 26),(R u63 Z3127 63),(R (R Z4544 u96 96) u120 120),(R (R Z7134 u74 74) u98 98)⟩⟩,⟨⟨(R u15 Z309 15),Z2016,Z3594,(R (R Z5002 u36 36) u96 96)⟩,⟨(R u79 Z750 79),(R u110 (R u106 Z2392 106) 110),Z3874,(R Z5739 u96 96)⟩,⟨Z1341,(R u113 Z2727 113),(R (R Z4326 u87 87) u96 96),(R Z6543 u98 98)⟩,⟨Z1659,(R u63 Z3235 63),Z4600,Z7426⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7644 u98 98),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1815,(R u63 Z3272 63),(R Z4722 u120 120)⟩,⟨(R u15 Z531 15),(R (R Z2081 u72 72) u120 120),Z3651,(R (R Z5138 u36 36) u96 96)⟩,⟨Z935,(R u49 Z2510 49),(R (R Z4012 u36 36) u72 72),Z5807⟩,⟨(R u26 Z1407 26),(R u63 Z2826 63),Z4454,(R (R Z6738 u74 74) u98 98)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7711 u122 122),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1905,Z3395,(R Z4836 u72 72)⟩,⟨(R u15 Z634 15),(R u108 (R u106 Z2279 106) 108),Z3759,Z5189⟩,⟨(R u88 (R u86 Z1106 86) 88),(R u49 (R u18 Z2545 18) 49),(R Z4078 u96 96),(R Z5870 u120 120)⟩,⟨Z1494,(R u63 Z3025 63),Z4506,(R Z6998 u98 98)⟩⟩,⟨⟨(R u65 Z226 65),Z1943,Z3500,(R Z4882 u72 72)⟩,⟨(R Z718 u74 74),(R u110 Z2376 110),Z3830,Z5704⟩,⟨(R u26 (R u18 Z1290 18) 26),(R u113 Z2623 113),(R Z4152 u36 36),(R (R Z6132 u74 74) u98 98)⟩,⟨(R u86 Z1535 86),(R u127 Z3162 127),(R Z4552 u96 96),Z7321⟩⟩,⟨⟨(R u79 Z344 79),Z2028,Z3615,(R Z5008 u96 96)⟩,⟨(R u15 Z759 15),Z2401,Z3885,(R (R Z5750 u96 96) u120 120)⟩,⟨Z1361,(R u113 Z2743 113),(R Z4346 u87 87),(R Z6563 u98 98)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u63 Z3244 63),Z4680,(R Z7443 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7579,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1736 u36 36) u42 42),(R u127 Z3254 127),Z4690⟩,⟨(R Z378 u24 24),Z2038,Z3620,(R Z5017 u36 36)⟩,⟨(R u15 Z764 15),(R u127 (R u79 Z2443 79) 127),Z3939,(R Z5757 u36 36)⟩,⟨Z1389,(R Z2778 u22 22),(R (R Z4358 u87 87) u120 120),Z6591⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z7651 u98 98) u122 122),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,(R u108 Z1852 108),Z3318,(R Z4738 u72 72)⟩,⟨Z565,(R u108 Z2223 108),Z3690,(R Z5148 u36 36)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R u113 Z2529 113),(R Z4034 u72 72),(R Z5815 u120 120)⟩,⟨Z1430,(R Z2883 u24 24),Z4466,(R Z6890 u74 74)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z7745 u98 98),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,Z1923,Z3451,(R (R Z4857 u72 72) u96 96)⟩,⟨(R u79 Z658 79),(R u108 (R u106 Z2284 106) 108),Z3765,(R Z5600 u96 96)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R u49 (R u18 Z2550 18) 49),Z4100,Z5995⟩,⟨(R u26 Z1501 26),(R u127 Z3057 127),(R Z4530 u96 96),(R Z7107 u74 74)⟩⟩,⟨⟨Z247,(R u110 Z1964 110),Z3536,(R (R Z4902 u72 72) u120 120)⟩,⟨(R u15 Z732 15),(R u110 Z2382 110),Z3860,(R (R Z5716 u36 36) u96 96)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R (R Z2671 u20 20) u36 36),Z4176,Z6451⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3192,(R Z4574 u36 36),Z7351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7587 u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1788 u36 36),(R u63 Z3265 63),Z4706⟩,⟨(R u65 Z449 65),Z2045,Z3637,Z5052⟩,⟨(R u15 Z768 15),(R (R Z2477 u44 44) u46 46),(R Z3976 u72 72),(R Z5775 u36 36)⟩,⟨(R u26 Z1395 26),(R u86 Z2797 86),Z4422,(R Z6631 u105 105)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7671,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u108 Z1864 108),Z3324,(R Z4756 u72 72)⟩,⟨Z599,(R u108 (R u106 Z2270 106) 108),Z3699,Z5161⟩,⟨Z1023,(R u113 Z2535 113),(R Z4046 u72 72),(R Z5835 u120 120)⟩,⟨Z1452,(R u49 Z2932 49),(R Z4474 u36 36),(R Z6972 u98 98)⟩⟩,⟨⟨Z194,Z1928,Z3465,(R (R Z4864 u36 36) u72 72)⟩,⟨Z682,Z2315,Z3800,(R (R Z5653 u36 36) u96 96)⟩,⟨(R Z1154 u24 24),Z2594,(R Z4112 u120 120),(R Z6031 u74 74)⟩,⟨(R u26 Z1507 26),(R Z3094 u44 44),(R Z4538 u96 96),(R Z7121 u74 74)⟩⟩,⟨⟨(R u86 Z293 86),Z2004,Z3575,(R (R Z4955 u87 87) u96 96)⟩,⟨(R u79 Z747 79),(R u110 (R u106 Z2387 106) 110),Z3866,(R Z5724 u96 96)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R u49 Z2706 49),(R Z4318 u87 87),(R Z6531 u122 122)⟩,⟨Z1629,(R Z3201 u46 46),(R Z4584 u36 36),(R (R Z7361 u98 98) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7641,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1798,(R u63 Z3269 63),Z4716⟩,⟨(R u15 Z519 15),(R Z2052 u36 36),Z3644,Z5129⟩,⟨(R u113 (R u65 Z857 65) 113),(R u110 (R u108 Z2492 108) 110),(R Z4002 u72 72),(R Z5785 u36 36)⟩,⟨Z1401,Z2806,(R Z4432 u36 36),(R (R Z6671 u105 105) u122 122)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7694 u98 98),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1893,Z3357,(R Z4767 u72 72)⟩,⟨(R u15 Z621 15),(R u108 Z2274 108),Z3735,Z5168⟩,⟨(R (R Z1048 u17 17) u22 22),Z2541,Z4070,Z5858⟩,⟨Z1467,(R u26 Z2980 26),Z4498,(R Z6982 u98 98)⟩⟩,⟨⟨(R u1 Z213 1),Z1936,Z3495,(R (R Z4873 u72 72) u120 120)⟩,⟨(R Z695 u46 46),(R u110 Z2330 110),Z3817,Z5676⟩,⟨(R Z1282 u90 90),(R u49 Z2610 49),Z4142,Z6095⟩,⟨Z1516,(R u63 Z3128 63),(R Z4546 u96 96),(R (R (R Z7136 u74 74) u98 98) u122 122)⟩⟩,⟨⟨(R u15 Z314 15),Z2024,Z3595,(R Z5003 u96 96)⟩,⟨(R u79 Z751 79),(R u110 (R u106 Z2393 106) 110),Z3875,(R (R Z5747 u96 96) u120 120)⟩,⟨Z1349,(R u113 Z2731 113),(R (R Z4328 u87 87) u96 96),(R (R Z6547 u98 98) u105 105)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u63 Z3237 63),Z4606,Z7431⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z7645 u98 98),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,Z1817,(R u63 Z3273 63),(R Z4724 u120 120)⟩,⟨(R u79 Z544 79),(R (R Z2082 u72 72) u120 120),Z3661,(R Z5139 u96 96)⟩,⟨(R (R Z940 u17 17) u20 20),(R u49 Z2514 49),(R Z4014 u72 72),(R Z5811 u120 120)⟩,⟨(R u26 Z1410 26),(R u127 Z2846 127),Z4456,Z6807⟩⟩,⟨⟨⟨Z139,(R Z7717 u122 122),Z139,Z139⟩,Z1911,Z3397,(R (R Z4850 u72 72) u96 96)⟩,⟨(R u79 Z645 79),(R u108 (R u106 Z2280 106) 108),Z3760,(R (R Z5443 u87 87) u96 96)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R u49 Z2546 49),(R Z4080 u96 96),Z5871⟩,⟨Z1495,(R u63 Z3031 63),Z4508,(R (R Z7000 u98 98) u122 122)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1945 u46 46),Z3501,(R Z4894 u72 72)⟩,⟨(R u15 Z727 15),(R u110 Z2378 110),Z3831,(R (R Z5708 u36 36) u96 96)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R u113 Z2632 113),Z4154,(R Z6143 u74 74)⟩,⟨(R (R Z1549 u90 90) u96 96),(R u127 Z3164 127),(R Z4556 u36 36),(R Z7333 u98 98)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z2029,Z3616,(R (R Z5009 u96 96) u120 120)⟩,⟨(R u15 Z760 15),(R u63 (R u15 Z2411 15) 63),Z3886,(R (R Z5751 u96 96) u120 120)⟩,⟨Z1364,Z2753,(R Z4348 u87 87),(R (R Z6566 u98 98) u122 122)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R u63 Z3247 63),(R Z4682 u120 120),(R Z7444 u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12139 ok12139)
