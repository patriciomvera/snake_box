import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s38965 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980599003) (lf 101165002326036) (lf 57349)) (node (lf 6936696433977169445004) (lf 3375485) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806492703664705568800) (lf 105564793733166) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9445746397716005126304) (lf 1004417076045676564) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 92918464454791) (lf 1958111) (lf 9002920928561263624234) (lf 92918464454791)) (node (lf 96218610196615) (lf 79170474770448) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027366541) (lf 138550679928886) (lf 14027366541) (lf 14027366541)) (node (lf 132506789404841) (lf 14093639762) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10035172900632860393480) (lf 3211559) (lf 127557845188696) (lf 10035172900632860393480)) (node (lf 30240126951443) (lf 8264979100320919928860) (lf 30240126951443) (lf 30240126951443)) (node (lf 133605092909203) (lf 119861129461846) (lf 133605092909203) (lf 133605092909203)) (node (lf 8855513644349823500462) (lf 1099000917779185732) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416360585) (lf 3162451) (lf 9003074085033454960744) (lf 12416360585)) (node (lf 12953526441) (lf 136350717116456) (lf 12953526441) (lf 12953526441)) (node (lf 51133398278171) (lf 1004379691844468744) (lf 51133398278171) (lf 51133398278171)) (node (lf 8121147507) (lf 108860778528776) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1597575) (lf 114852675792889672658288700) (lf 9002839851673342902292) (lf 1597575)) (node (lf 1319055) (lf 105557613084724) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 1008906378532012084) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1004406082137194534) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 17249050849) (lf 111063023042616) (lf 13624254603)) (node (lf 57728185999369) (lf 9664364560) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028331806795) (lf 12482936890) (lf 61028331806795) (lf 61028331806795)) (node (lf 7315742763) (lf 16376127604) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 3277107) (lf 7748479288848530505784) (lf 3422724115)) (node (lf 31339638579221) (lf 7896134290838605381660) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133264076869) (lf 981897974504915022) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303419347153) (lf 990902975072010314) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 6107144219) (lf 3440987) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 119852807651372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057755) (lf 891787499385962504) (lf 68725987057755) (lf 68725987057755)) (node (lf 2039929) (lf 7748515291257270468616) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1155205) (lf 139104664527069) (lf 93469628776486) (lf 1155205)) (node (lf 6509830173) (lf 16107724912) (lf 6509830173) (lf 6509830173)) (node (lf 127007486173319) (lf 13825065012) (lf 127007486173319) (lf 127007486173319)) (node (lf 1941733) (lf 882798991828877354) (lf 1941733) (lf 1941733))) (node (node (lf 9731940491) (lf 3318163) (lf 134153036005436) (lf 9731940491)) (node (lf 58827831894059) (lf 8265105194513416765456) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092566125297862) (lf 119859653066816) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722712109) (lf 1004421476508172344) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 46732801187861) (lf 3375425) (lf 9003002001051137835064) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 819747494782402600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 47834326425623) (lf 981902372551442516) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577896691) (lf 990910671653404760) (lf 16577896691) (lf 16577896691))) (node (node (lf 51129237069845) (lf 3228003) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221977629) (lf 1008911876090232876) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980353243) (lf 9395757068) (lf 16980353243) (lf 16980353243)) (node (lf 136905775554793) (lf 103363488743436) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13355786375) (lf 1007711) (lf 8560172046994641551398) (lf 13355786375)) (node (lf 417827) (lf 864770297587662864) (lf 417827) (lf 417827)) (node (lf 13893197963) (lf 138546787287092) (lf 13893197963) (lf 13893197963)) (node (lf 16577781959) (lf 12819333180) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956871) (lf 3522833) (lf 114362765934666) (lf 9731956871)) (node (lf 1351139265865949196) (lf 1008892084880769052) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 132506252353743) (lf 9298167925027583557696) (lf 132506252353743) (lf 132506252353743)) (node (lf 1957999) (lf 1004411581708681284) (lf 1957999) (lf 1957999))) (node (node (lf 1499287) (lf 3260743) (lf 9002947964452679057476) (lf 1499287)) (node (lf 35737953558569) (lf 100066832859176) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348821) (lf 8855446079352376918102) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329300565) (lf 7231754255613330292744) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 85837127663781805736230924) (lf 3457393) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1135012671898730652) (lf 138546787287084) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1827023) (lf 1062926485121916940) (lf 1827023) (lf 1827023)) (node (lf 9445854497302812360920) (lf 7674728317161321299980) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 548869) (lf 16846250203) (lf 111060607123476) (lf 548869)) (node (lf 8117414155484147122316) (lf 3506557) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 117659421818926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942181) (lf 1004421474092253204) (lf 942181) (lf 942181))) (node (node (lf 11342585993) (lf 8658067577) (lf 107764085456946) (lf 11342585993)) (node (lf 127004935774343) (lf 7084369458605781860368) (lf 127004935774343) (lf 127004935774343)) (node (lf 15906611397) (lf 1135007169977679926) (lf 15906611397) (lf 15906611397)) (node (lf 136904835899561) (lf 14967046232) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10035389081661512712200) (lf 3162411) (lf 129757136912476) (lf 10035389081661512712200)) (node (lf 92487031319405306755432466) (lf 8043645193033766928412) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089990970752647314) (lf 138552827412566) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 62129722695761) (lf 1004421477447696454) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14563942537) (lf 3391829) (lf 14563942537) (lf 14563942537)) (node (lf 1116998273120780456) (lf 981877083783987240) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 121510733439179) (lf 1004396184519131144) (lf 121510733439179) (lf 121510733439179)) (node (lf 7986798647) (lf 118756383326216) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1089541) (lf 139105067245805) (lf 7969876226739257507860) (lf 1089541)) (node (lf 1269903) (lf 12885450816) (lf 1269903) (lf 1269903)) (node (lf 11953940565910645915652) (lf 12482723892) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315726437) (lf 1004418176765280294) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624369291) (lf 17249018049) (lf 120958627840056) (lf 13624369291)) (node (lf 15637749927) (lf 131951059927056) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929465358) (lf 138550948364346) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960235) (lf 1004410480989077554) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403094675) (lf 3424565) (lf 9002857885863061717048) (lf 10403094675)) (node (lf 64324987412501) (lf 981870486714220572) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972254741) (lf 1135020364117213262) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587536) (lf 1099000918181838922) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10537361547) (lf 3244381) (lf 10537361547) (lf 10537361547)) (node (lf 1548349) (lf 864791188308672556) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 1004417075240370184) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926621122665) (lf 9002956938666584981512) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1613957) (lf 9445872513900345131228) (lf 103365233573926) (lf 1613957)) (node (lf 1319069) (lf 1080977167783411747) (lf 1319069) (lf 1319069)) (node (lf 1035945575395639430) (lf 15033172020) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1004417077522071594) (lf 1892455) (lf 1892455))) (node (node (lf 10537246853) (lf 3211529) (lf 115461874925636) (lf 10537246853)) (node (lf 102816082649227) (lf 9298167898639304491024) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 138551351017536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429734148749317144620) (lf 1099000916973879352) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10182981059645083369476) (lf 3506497) (lf 7748569363040101335100) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 92364614238248) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415315) (lf 1008926169741606996) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880275) (lf 1062972122102333528) (lf 16577880275) (lf 16577880275))) (node (node (lf 33537319477269) (lf 3178857) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311901) (lf 14362001452) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101304989) (lf 801717705861644300) (lf 15101304989) (lf 15101304989)) (node (lf 136905775456441) (lf 114358605185036) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13355901063) (lf 2105595) (lf 97867943788586) (lf 13355901063)) (node (lf 15302197380) (lf 1008885487811002384) (lf 15302197380) (lf 15302197380)) (node (lf 14027415749) (lf 1080987063388209204) (lf 14027415749) (lf 14027415749)) (node (lf 1908841) (lf 14966882372) (lf 1908841) (lf 1908841))) (node (node (lf 13892706443) (lf 3293461) (lf 115462680232016) (lf 13892706443)) (node (lf 91277957943849737030778894) (lf 819740897712701468) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1080987069898670224) (lf 117661569302606) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584210991) (lf 936856481008582724) (lf 7584210991) (lf 7584210991))) (node (node (lf 12282159239) (lf 3195211) (lf 9002956971651933814852) (lf 12282159239)) (node (lf 66524816023605) (lf 7084387486198430908456) (lf 66524816023605) (lf 66524816023605)) (node (lf 12691900407449987498068) (lf 9150593986731289870426) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 112434528969722038816768052) (lf 7231790284410349322248) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 103914386186381) (lf 3178869) (lf 103914386186381) (lf 103914386186381)) (node (lf 516155) (lf 1135026961187029036) (lf 516155) (lf 516155)) (node (lf 106390194929471084095537184) (lf 9932890132) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445854497302006923448) (lf 9002920912068589207564) (lf 9445854497302006923448) (lf 9445854497302006923448))))) (node (node (node (node (lf 286739) (lf 68727732019293) (lf 120956211920916) (lf 286739)) (node (lf 778273) (lf 3408255) (lf 778273) (lf 778273)) (node (lf 565315) (lf 136351119769646) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1062930883168428052) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885787659) (lf 8658034801) (lf 118759201898546) (lf 2885787659)) (node (lf 1035927981531660455) (lf 102264245534736) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1062970472298791108) (lf 9298276005921082507318) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1080992019110461608) (lf 15570108479) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 720655664502898824) (lf 3391789) (lf 134156257230956) (lf 720655664502898824)) (node (lf 133602945163411) (lf 10469670940) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327403610195) (lf 138553095848026) (lf 64327403610195) (lf 64327403610195)) (node (lf 13577380161132323242064) (lf 1062972120894373958) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 972865490509791368) (lf 3424599) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 94905178124558541550600218) (lf 1134999473396285480) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120410684874907) (lf 14966390792) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130775) (lf 134149546344456) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1409392645) (lf 139105067180221) (lf 8560199058696801173524) (lf 1409392645)) (node (lf 1564823) (lf 688195) (lf 1564823) (lf 1564823)) (node (lf 47834057990151) (lf 1135009369000722484) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 1044957720237375526) (lf 7315693637) (lf 7315693637))) (node (node (lf 15944059559947) (lf 9482761497348356702400) (lf 107764756545596) (lf 15944059559947)) (node (lf 12416524425) (lf 8265069165716397735952) (lf 12416524425) (lf 12416524425)) (node (lf 114912858300559) (lf 1135009369000935482) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943819) (lf 1062947375842844722) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 3178809) (lf 8117450199120411656248) (lf 14161207443)) (node (lf 64325524299797) (lf 1134992876326518812) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045589) (lf 9298122896727891165262) (lf 64327672045589) (lf 64327672045589)) (node (lf 1990771) (lf 1099000918584492112) (lf 1990771) (lf 1990771))) (node (node (lf 14698111123) (lf 3408225) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311931) (lf 1135007169977434156) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 1004423672310235144) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926621024345) (lf 8559955859918876213260) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 2617319431) (lf 9335178535360133824700) (lf 115459861659686) (lf 2617319431)) (node (lf 1319057) (lf 7084252365015470014480) (lf 1319057) (lf 1319057)) (node (lf 50033081278475) (lf 113255335444532) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986798631) (lf 1004423674591936554) (lf 7986798631) (lf 7986798631))) (node (node (lf 1140973575) (lf 3178765) (lf 129755526299716) (lf 1140973575)) (node (lf 128654538793098) (lf 6715371533333206204444) (lf 128654538793098) (lf 128654538793098)) (node (lf 62127843434513) (lf 1080969471202066496) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091627) (lf 1004413780195098684) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537312389) (lf 3195205) (lf 8707836083671761879100) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 95668786282536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 1117015860944044116) (lf 135804116164807) (lf 135804116164807)) (node (lf 16309182643) (lf 1099000919389798492) (lf 16309182643) (lf 16309182643))) (node (node (lf 51129237020685) (lf 3178861) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570745373) (lf 16643981356) (lf 68723570745373) (lf 68723570745373)) (node (lf 1826911) (lf 891789698409218060) (lf 1826911) (lf 1826911)) (node (lf 141303956283577) (lf 127552744914956) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 22541129293831) (lf 2105535) (lf 108863060230186) (lf 22541129293831)) (node (lf 30239724216359) (lf 7084333429808762830864) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832722117) (lf 8265006136212335362102) (lf 14832722117) (lf 14832722117)) (node (lf 66528037642281) (lf 13557555274) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842263877932630150) (lf 3440925) (lf 129756331606096) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 85767544537116) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033618214931) (lf 136353267253326) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194343) (lf 972885278027612228) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416376981) (lf 3342667) (lf 8707908145663846449220) (lf 12416376981)) (node (lf 11511308765289750364200) (lf 8265006128515753967656) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 136904298930391) (lf 9298240000213807661152) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104933028069) (lf 91268592222216) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 103914654638229) (lf 3375481) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564859) (lf 1135043453861691436) (lf 1564859) (lf 1564859)) (node (lf 141302345474265) (lf 1004406080929234964) (lf 141302345474265) (lf 141302345474265)) (node (lf 8389615723) (lf 9003074034455920082956) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 1204357) (lf 68727329235005) (lf 8560090972305744085012) (lf 1204357)) (node (lf 188431) (lf 3539327) (lf 188431) (lf 188431)) (node (lf 1614019) (lf 837769590141796404) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 12819152934) (lf 1876163) (lf 1876163))) (node (node (lf 5033517067) (lf 8657969217) (lf 134152364916786) (lf 5033517067)) (node (lf 1384489) (lf 864770298930003984) (lf 1384489) (lf 1384489)) (node (lf 1062970471896088716) (lf 8265006138411358617658) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1925227) (lf 15839256684) (lf 1925227) (lf 1925227))) (node (node (lf 936836693155233928) (lf 3457327) (lf 8560172053591711318066) (lf 936836693155233928)) (node (lf 133053122240658) (lf 131951865233436) (lf 133053122240658) (lf 133053122240658)) (node (lf 51132995624981) (lf 136355548954736) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507192107217) (lf 945866978798223434) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 972878685320413320) (lf 3227993) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 138001394393259) (lf 11677319212) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029609626) (lf 846751503112175624) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781975) (lf 8560090965708674318344) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10000343173) (lf 141304224719037) (lf 8560235087493820203028) (lf 10000343173)) (node (lf 8191210140627507527822) (lf 15033172003) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 981890277923356724) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241477) (lf 12819185706) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 118759872987196) (lf 9887652990688889487364)) (node (lf 1044936279962468488) (lf 981863889644453904) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717255) (lf 9298239979323086733370) (lf 131405532717255) (lf 131405532717255)) (node (lf 15772246187) (lf 1004411580903374904) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 3391803) (lf 8117513249515194957880) (lf 7748434236364146507923)) (node (lf 1499191) (lf 8855446047466539712540) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 9298167932724164952142) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986896979) (lf 1004423677276291154) (lf 7986896979) (lf 7986896979))) (node (node (lf 8043618171440365453450) (lf 3514795) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 1008908577555300396) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492374438441811996) (lf 666609717040283660) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 113643749955258445950812216) (lf 93467883945996) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 4765048839) (lf 1056879) (lf 129753513033766) (lf 4765048839)) (node (lf 15100813457) (lf 92368640737296) (lf 15100813457) (lf 15100813457)) (node (lf 12175328519691862294538) (lf 1135020364117164084) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15638257863) (lf 12819251250) (lf 15638257863) (lf 15638257863))) (node (node (lf 3154239495) (lf 3375377) (lf 120959567364166) (lf 3154239495)) (node (lf 59927477723179) (lf 756690504942682140) (lf 59927477723179) (lf 59927477723179)) (node (lf 1513271053890756624) (lf 8265123235300205346880) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175177957) (lf 990895278490615868) (lf 16175177957) (lf 16175177957))) (node (node (lf 5838921751) (lf 3342661) (lf 9003056046445689634876) (lf 5838921751)) (node (lf 1515577) (lf 92364614303784) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 1135043453861691476) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306159669) (lf 1099008066416705644) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 85837127537679366701088780) (lf 3309933) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139101174472861) (lf 119852807913516) (lf 139101174472861) (lf 139101174472861)) (node (lf 778319) (lf 1004418175020449804) (lf 778319) (lf 778319)) (node (lf 141303956185305) (lf 7231952416195958210572) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 9740061023700435124228) (lf 2056383) (lf 127554758180906) (lf 9740061023700435124228)) (node (lf 88859811084653856798556166) (lf 837748699420852240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832722061) (lf 12214501430) (lf 14832722061) (lf 14832722061)) (node (lf 13282196222757368004648) (lf 13960208464) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 44531361898505) (lf 3359007) (lf 127557442535506) (lf 44531361898505)) (node (lf 1071961176664227982) (lf 819740899725983772) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020455122562727954) (lf 15033172052) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943791) (lf 1044942878508122180) (lf 16040943791) (lf 16040943791))) (node (node (lf 14564139159) (lf 3539279) (lf 9002984000946279481426) (lf 14564139159)) (node (lf 136902151184567) (lf 117659019165736) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354476007638) (lf 105013293342740) (lf 136354476007638) (lf 136354476007638)) (node (lf 136355885498596) (lf 97865662087176) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 103914386137229) (lf 3506553) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806208975238779568160) (lf 11677368366) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 141302345375905) (lf 1004411578487455764) (lf 141302345375905) (lf 141302345375905)) (node (lf 8255266907) (lf 8560036929110215540756) (lf 8255266907) (lf 8255266907)))))) (node (node (node (node (node (lf 90117) (lf 16980598971) (lf 103364025614356) (lf 90117)) (node (lf 8117288054694580748428) (lf 3391869) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557171361) (lf 864786791604420654) (lf 106115557171361) (lf 106115557171361)) (node (lf 9445746397715736690848) (lf 945837291984273428) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 11342520455) (lf 1958079) (lf 9003074050948594499626) (lf 11342520455)) (node (lf 127005338443943) (lf 1008885487811067920) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611409) (lf 981884780365381686) (lf 15906611409) (lf 15906611409)) (node (lf 136904835915945) (lf 14966997074) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10035389073414974177288) (lf 3309863) (lf 129756868477016) (lf 10035389073414974177288)) (node (lf 63225610018867) (lf 9297996768450533867548) (lf 63225610018867) (lf 63225610018867)) (node (lf 1089990970954113218) (lf 123159664394326) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1974385) (lf 909835982755938374) (lf 1974385) (lf 1974385))) (node (node (lf 14563844233) (lf 3195219) (lf 14563844233) (lf 14563844233)) (node (lf 136902151184553) (lf 138549740404776) (lf 136902151184553) (lf 136902151184553)) (node (lf 67626206978123) (lf 666607518017028104) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147495) (lf 111059801817096) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1204363) (lf 114852675792889672121417788) (lf 7674692292762348781588) (lf 1204363)) (node (lf 1564833) (lf 426019) (lf 1564833) (lf 1564833)) (node (lf 1459221260487139394) (lf 1080963973643681844) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1990851) (lf 1004410480183771174) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 17249050817) (lf 114361557975096) (lf 11476787339)) (node (lf 10920940896786378440712) (lf 117657408552976) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 61028331806791) (lf 117660227125306) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449960523) (lf 16375513183) (lf 7449960523) (lf 7449960523))) (node (node (lf 5570207763) (lf 3326259) (lf 7969840217733447778360) (lf 5570207763)) (node (lf 64325255864371) (lf 8043708243428550230044) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672078421) (lf 1008919572671791182) (lf 64327672078421) (lf 64327672078421)) (node (lf 141303419314385) (lf 1044946171204460618) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3959644179) (lf 3490139) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150620029082) (lf 123151745187884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555816989) (lf 1004411577682149384) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528440393833) (lf 9002893888271801679880) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 13221601413) (lf 139104664527037) (lf 8560054953404329705510) (lf 13221601413)) (node (lf 4362346513) (lf 16912449571) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575865442498) (lf 688180) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443547845) (lf 1004410480452206634) (lf 16443547845) (lf 16443547845))) (node (node (lf 10537246859) (lf 3326211) (lf 108864805060676) (lf 10537246859)) (node (lf 90068884478223274941366282) (lf 8265123208911926280208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8191291231262545068174) (lf 123158187999296) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930661) (lf 1044940129259290680) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10182836931262867980292) (lf 3408193) (lf 8707908139066776682552) (lf 10182836931262867980292)) (node (lf 101717107957927) (lf 837761893560320040) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 1008923970718318676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846332147) (lf 1004423677678944344) (lf 16846332147) (lf 16846332147))) (node (node (lf 33537051025421) (lf 3260771) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 1116998268757737516) (lf 68723839311925) (lf 68723839311925)) (node (lf 14832853149) (lf 12818939916) (lf 14832853149) (lf 14832853149)) (node (lf 136905775554777) (lf 107761535320076) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 11208351879) (lf 974959) (lf 9002893904764476096550) (lf 11208351879)) (node (lf 15369314437) (lf 9664036880) (lf 15369314437) (lf 15369314437)) (node (lf 14698504331) (lf 1008923970718318644) (lf 14698504331) (lf 14698504331)) (node (lf 16577781927) (lf 14966816828) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745239183) (lf 3178773) (lf 120959835799626) (lf 11745239183)) (node (lf 1433647) (lf 1134992876326191132) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 9150666030031676768320) (lf 16175079633) (lf 16175079633)) (node (lf 7584211051) (lf 909834883244310596) (lf 7584211051) (lf 7584211051))) (node (node (lf 1761431) (lf 3293511) (lf 7969939303522319876164) (lf 1761431)) (node (lf 66524816023607) (lf 819747496795750440) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882133) (lf 9150593984532266614870) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329169461) (lf 8559919828922833928200) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86322065875085) (lf 3482023) (lf 86322065875085) (lf 86322065875085)) (node (lf 138551150198940) (lf 1008923970718318636) (lf 138551150198940) (lf 138551150198940)) (node (lf 1843297) (lf 1099000914021089292) (lf 1843297) (lf 1843297)) (node (lf 9445854497302812360888) (lf 8560172032700990390284) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 90119) (lf 16846250171) (lf 114359142055956) (lf 90119)) (node (lf 8117414157133615890572) (lf 3539325) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595545760) (lf 119858445107246) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 876647) (lf 990873288258060308) (lf 876647) (lf 876647))) (node (node (lf 756683911430455428) (lf 8658067569) (lf 111062620389426) (lf 756683911430455428)) (node (lf 100617059360903) (lf 100065222246416) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832672909) (lf 8265105215404137693238) (lf 14832672909) (lf 14832672909)) (node (lf 136905372803241) (lf 14765514844) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114908697059469) (lf 3244331) (lf 134155183489116) (lf 114908697059469)) (node (lf 92487031319406406267060242) (lf 8265006121918684200988) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8929206034056095482002) (lf 123159932829786) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 111225898279995991999184976) (lf 990900776048754758) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14564139169) (lf 3424597) (lf 14564139169) (lf 14564139169)) (node (lf 1531963) (lf 1008898681950863400) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 9127321608) (lf 138003542139091) (lf 138003542139091)) (node (lf 7986667575) (lf 120955406614536) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 872488965) (lf 139105067245789) (lf 8117450179329202356244) (lf 872488965)) (node (lf 1564827) (lf 13087801408) (lf 1564827) (lf 1564827)) (node (lf 11953940565910645915652) (lf 102260219002932) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 1004421475300212774) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 17248952545) (lf 127555697705016) (lf 13624500363)) (node (lf 101716168335497) (lf 136349106503696) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929432590) (lf 7896134307331279798330) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846266603) (lf 1004418177570586674) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013707411) (lf 3359031) (lf 7674728341350577111096) (lf 12013707411)) (node (lf 33538930286613) (lf 1008892084881096732) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610133) (lf 8043744299713359953998) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011731837136) (lf 1004418179583852624) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12550643867) (lf 3277149) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026805) (lf 100061195714604) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057749) (lf 1004418174752014344) (lf 68725987057749) (lf 68725987057749)) (node (lf 66528306077785) (lf 9002983960264349253640) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1105927) (lf 9445872513900345131196) (lf 107763280150566) (lf 1105927)) (node (lf 10805813393) (lf 131948912214051) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 16107044916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986815079) (lf 1004418177033715754) (lf 7986815079) (lf 7986815079))) (node (node (lf 702640716170477700) (lf 3260681) (lf 118760409858116) (lf 702640716170477700)) (node (lf 129205167055019) (lf 9150666003643397701648) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712209) (lf 927847081992372288) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314407980) (lf 882808887433527356) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 83418980840616371454885892) (lf 3522881) (lf 7969930291925018607676) (lf 83418980840616371454885892)) (node (lf 100617327796375) (lf 1008898681950535720) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 1080983764853276756) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880243) (lf 1099000919121363032) (lf 16577880243) (lf 16577880243))) (node (node (lf 51129505521685) (lf 3211625) (lf 51129505521685) (lf 51129505521685)) (node (lf 33538661785629) (lf 14630469676) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218653) (lf 846753702135431180) (lf 139103322218653) (lf 139103322218653)) (node (lf 136905775325369) (lf 115458116829196) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 13356032135) (lf 2105591) (lf 101166478721066) (lf 13356032135)) (node (lf 15302197380) (lf 1116971880478507024) (lf 15302197380) (lf 15302197380)) (node (lf 14832771275) (lf 1135030259721961524) (lf 14832771275) (lf 14832771275)) (node (lf 66528037642343) (lf 13289119814) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11745222791) (lf 3326229) (lf 118761215164496) (lf 11745222791)) (node (lf 96218744414351) (lf 837755296490618908) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 119860592590926) (lf 1728595) (lf 1728595)) (node (lf 7449927727) (lf 1004417079266902084) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429642887) (lf 3244363) (lf 8117540277710028996676) (lf 14429642887)) (node (lf 66524279119913) (lf 9150422822457658785832) (lf 66524279119913) (lf 66524279119913)) (node (lf 1549291054346977364) (lf 9298167939321234718810) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 112434676543674628493180980) (lf 7748299118475156291592) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 121506572230797) (lf 3277173) (lf 121506572230797) (lf 121506572230797)) (node (lf 516151) (lf 1080987063388209196) (lf 516151) (lf 516151)) (node (lf 106390194929471084095471648) (lf 14966489108) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445854496202495295672) (lf 9002956940865608237068) (lf 9445854496202495295672) (lf 9445854496202495295672))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889492573) (lf 127553281785876) (lf 77978150488493595035746308)) (node (lf 221207) (lf 3441023) (lf 221207) (lf 221207)) (node (lf 581699) (lf 138550143057966) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1062972117538930708) (lf 1892581) (lf 1892581))) (node (node (lf 5033271307) (lf 8658034785) (lf 120958225186866) (lf 5033271307)) (node (lf 1035923583082487942) (lf 9297996761853464100880) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 990906280788394124) (lf 105565599039546) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1117020816129425576) (lf 15570821224) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7674566190327676371080) (lf 3457325) (lf 6936804531906789441586) (lf 7674566190327676371080)) (node (lf 133603213598867) (lf 117658213859356) (lf 133603213598867) (lf 133603213598867)) (node (lf 48933972369429) (lf 131956428636256) (lf 48933972369429) (lf 48933972369429)) (node (lf 13577380161132323209296) (lf 1099000917913403462) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 972878685320429716) (lf 3490135) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 103916399648939) (lf 9150593959243499175976) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 1004400582565707784) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130743) (lf 7305712368694143107080) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630618117) (lf 139105067049149) (lf 8560226080294565445652) (lf 4630618117)) (node (lf 1826967) (lf 1597524) (lf 1826967) (lf 1826967)) (node (lf 12027736550504854511682) (lf 12885426228) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852564549) (lf 1062940778773078054) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944059559941) (lf 3162371) (lf 108864268189756) (lf 15944059559941)) (node (lf 15637881001) (lf 9150512881256066826256) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967751) (lf 8265105217603160948794) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943787) (lf 1099000916571226162) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013756563) (lf 3277113) (lf 9002893914660080746552) (lf 12013756563)) (node (lf 11363716799950966136882) (lf 8265105201110486532124) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327135043605) (lf 8265123242996786741326) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255348851) (lf 972892974609006674) (lf 8255348851) (lf 8255348851))) (node (node (lf 12550627467) (lf 3440993) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504365) (lf 12482723884) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492374438441861204) (lf 1062924286098661384) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 66527500640313) (lf 91268860657676) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 4764803079) (lf 9445872510601273245884) (lf 118758396592166) (lf 4764803079)) (node (lf 1581217) (lf 85771570872336) (lf 1581217) (lf 1581217)) (node (lf 12175328519692063694914) (lf 981897974504865844) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 6912794663) (lf 1044940128319766570) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154255887) (lf 3244301) (lf 134153572876356) (lf 3154255887)) (node (lf 128655344099466) (lf 6862945485923151052828) (lf 128655344099466) (lf 128655344099466)) (node (lf 62128917192721) (lf 1116998268757901376) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177963) (lf 1004417078730031164) (lf 16175177963) (lf 16175177963))) (node (node (lf 85771907383428) (lf 3227973) (lf 9002983988851651575868) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 837761893560385576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 1135030259721961556) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 1062977068226936936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 51131384569877) (lf 3195245) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187741) (lf 16912449580) (lf 106115557187741) (lf 106115557187741)) (node (lf 794719) (lf 909804096918732812) (lf 794719) (lf 794719)) (node (lf 136905641238745) (lf 129751768203276) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 22541129293829) (lf 2056439) (lf 114360618450986) (lf 22541129293829)) (node (lf 30239724199943) (lf 95667175669776) (lf 30239724199943) (lf 30239724199943)) (node (lf 15906463941) (lf 8855301946572114755638) (lf 15906463941) (lf 15906463941)) (node (lf 13282196226605860044900) (lf 13556768842) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1187857) (lf 3473693) (lf 134154378182736) (lf 1187857)) (node (lf 855780147877691534) (lf 1080949679992504348) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438020456222141603906) (lf 138552290541646) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194319) (lf 1004421477313478724) (lf 16175194319) (lf 16175194319))) (node (node (lf 14563860629) (lf 3359055) (lf 9003056050843736145988) (lf 14563860629)) (node (lf 11511308769138242404392) (lf 9298023796645367906344) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101272279) (lf 9298276029010826690656) (lf 15101272279) (lf 15101272279)) (node (lf 1135043461982863588) (lf 6936723444023752441864) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 103914654638221) (lf 3408249) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564855) (lf 819750793317351470) (lf 1564855) (lf 1564855)) (node (lf 123709890961569) (lf 882786897200971796) (lf 123709890961569) (lf 123709890961569)) (node (lf 8389615707) (lf 91269397528596) (lf 8389615707) (lf 8389615707))))) (node (node (node (node (lf 1597573) (lf 68726792364093) (lf 7231952420594004721684) (lf 1597573)) (node (lf 86441664369572614215221262) (lf 13087408144) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 864791188308672564) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 14966636582) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 8657838145) (lf 103366441533496) (lf 9597722763)) (node (lf 31338833174537) (lf 8265006115321614434320) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970472298741900) (lf 9150449853951027707962) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7449976939) (lf 15838576735) (lf 7449976939) (lf 7449976939))) (node (node (lf 936836693155217544) (lf 3506479) (lf 8560226096787239862322) (lf 936836693155217544)) (node (lf 133053390676114) (lf 136349911810076) (lf 133053390676114) (lf 133053390676114)) (node (lf 64327135158341) (lf 138554572243056) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192074449) (lf 1004418179181199434) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269787) (lf 3277145) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 100059182432300) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 1004406080123928584) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781943) (lf 8117396129536604045320) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1122437) (lf 141304224653533) (lf 8117540251321749930004) (lf 1122437)) (node (lf 1318945) (lf 15033172035) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 1008911876090232884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908965) (lf 14966669354) (lf 1908965) (lf 1908965))) (node (node (lf 9887652997286160605194) (lf 3227907) (lf 120958896275516) (lf 9887652997286160605194)) (node (lf 1400875) (lf 1008885487811330064) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 113262583201856) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224444023324234301610) (lf 1004413779926663224) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 3506491) (lf 9002956965054864048184) (lf 1220629)) (node (lf 31339772796967) (lf 9150593952646429409308) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 9150666037728258162766) (lf 1761367) (lf 1761367)) (node (lf 7986896947) (lf 1062964968028889170) (lf 7986896947) (lf 7986896947))) (node (node (lf 1286173) (lf 3539297) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 12885426220) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305051) (lf 747674510333100044) (lf 15101305051) (lf 15101305051)) (node (lf 113643491687329514818043960) (lf 9002776796880513089548) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 9597689991) (lf 1056863) (lf 134151559610406) (lf 9597689991)) (node (lf 15101075617) (lf 756683907872915472) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233317385788735498) (lf 119852807913524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257831) (lf 14966734898) (lf 15638257831) (lf 15638257831))) (node (node (lf 5301723143) (lf 3408145) (lf 127556637229126) (lf 5301723143)) (node (lf 59926403964941) (lf 9150341751067296202780) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206735) (lf 9298140903429819285568) (lf 15101206735) (lf 15101206735)) (node (lf 16980517101) (lf 1044940129527726140) (lf 16980517101) (lf 16980517101))) (node (node (lf 10256777044238822162438) (lf 3162439) (lf 8560181070686570725444) (lf 10256777044238822162438)) (node (lf 35737953558581) (lf 1008898681950601256) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 8265123247394833252438) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727597867093) (lf 6124949611188743929864) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127663781805736280084) (lf 3342701) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105565801365660) (lf 123151745450028) (lf 105565801365660) (lf 105565801365660)) (node (lf 1843423) (lf 972854491702034444) (lf 1843423) (lf 1843423)) (node (lf 141303956185273) (lf 8560117989505461846028) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1188972292462395396) (lf 2023663) (lf 129753781469226) (lf 1188972292462395396)) (node (lf 88859811120682653817520134) (lf 864770297587728400) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906463885) (lf 123157516910646) (lf 15906463885) (lf 15906463885)) (node (lf 13282196226605860044840) (lf 13959422032) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 18143082815497) (lf 3473695) (lf 129756465823826) (lf 18143082815497)) (node (lf 8781505959233624260750) (lf 7084387479601361141788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222074355730) (lf 16107044948) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040911055) (lf 1044942872669577284) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805747849) (lf 3178833) (lf 9003002015344788996178) (lf 10805747849)) (node (lf 12416639145) (lf 119858042454056) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 122606687084582) (lf 1794139) (lf 1794139)) (node (lf 138554908754148) (lf 101164197019656) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 121506572181645) (lf 3539321) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601592) (lf 95663149187118) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9445746397716005191888) (lf 909808494965243924) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 8255135803) (lf 9002758786880050085908) (lf 8255135803) (lf 8255135803)))))) (node (node (node (node (node (lf 155653) (lf 16846315739) (lf 107762072190996) (lf 155653)) (node (lf 8117414157133615939732) (lf 3416479) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197728441) (lf 113261375242286) (lf 141300197728441) (lf 141300197728441)) (node (lf 843877) (lf 1004418175557320724) (lf 843877) (lf 843877))) (node (node (lf 9731907717) (lf 9445859000902036996286) (lf 101167015591986) (lf 9731907717)) (node (lf 100616656707719) (lf 1080943082922737680) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832771213) (lf 1008906378532257846) (lf 14832771213) (lf 14832771213)) (node (lf 136905372803301) (lf 14497079384) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10035389081661512728588) (lf 3326247) (lf 134154915053656) (lf 10035389081661512728588)) (node (lf 92484965266054652776169490) (lf 105563585773596) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 981902380672499858) (lf 131955757547606) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 62129856946281) (lf 1004417079401119814) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14564139157) (lf 3227987) (lf 14564139157) (lf 14564139157)) (node (lf 16711688377) (lf 927833887852838952) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961242) (lf 1004384089891045384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147479) (lf 114358336749576) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597579) (lf 114852565098911132447113276) (lf 7969840197942238478356) (lf 1597579)) (node (lf 1826977) (lf 1597492) (lf 1826977) (lf 1826977)) (node (lf 1459212463387459588) (lf 1135007169977434164) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1089999768121016514) (lf 1004413778718703654) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 13624270987) (lf 17249018097) (lf 115461069619256) (lf 13624270987)) (node (lf 12416524455) (lf 119856431841296) (lf 12416524455) (lf 12416524455)) (node (lf 61028197556295) (lf 123157785346106) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255266891) (lf 16376389748) (lf 8255266891) (lf 8255266891))) (node (node (lf 5570453523) (lf 3375413) (lf 8560136028093227171896) (lf 5570453523)) (node (lf 33538661834773) (lf 8265069172313467502620) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133264076821) (lf 1080977167783460942) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445818464107210014928) (lf 1062960569982378058) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6107389979) (lf 3539291) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 138546787024940) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605909) (lf 909801897895477256) (lf 68725718605909) (lf 68725718605909)) (node (lf 66528440295513) (lf 9002902895471056437256) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1220741) (lf 139104664395965) (lf 97867675353126) (lf 1220741)) (node (lf 6509830161) (lf 16912449603) (lf 6509830161) (lf 6509830161)) (node (lf 963883583311200390) (lf 14362001460) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007269) (lf 1004411579963850794) (lf 2007269) (lf 2007269))) (node (node (lf 9731940485) (lf 3350935) (lf 111063828348996) (lf 9731940485)) (node (lf 90068884532266470469812234) (lf 9298140877041540218896) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297806) (lf 131954281152576) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930605) (lf 1062950674377728056) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182981046450943836164) (lf 3440961) (lf 7674728343549600366652) (lf 10182981046450943836164)) (node (lf 135802102669491) (lf 864783491727196200) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151126) (lf 1080981565829988436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662547) (lf 1044953867785855064) (lf 16443662547) (lf 16443662547))) (node (node (lf 51129237069837) (lf 3309923) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221912093) (lf 13825065004) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103053766813) (lf 9396019212) (lf 139103053766813) (lf 139103053766813)) (node (lf 136905775554745) (lf 108861046964236) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13355835527) (lf 909407) (lf 8707755006783841157158) (lf 13355835527)) (node (lf 1376388) (lf 79170474704912) (lf 1376388) (lf 1376388)) (node (lf 129207314800843) (lf 1008926169741606964) (lf 129207314800843) (lf 129207314800843)) (node (lf 15503777959) (lf 13154902084) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892722831) (lf 3195157) (lf 127556905664586) (lf 13892722831)) (node (lf 11142328850567594852366) (lf 95667980976156) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101206673) (lf 9298276011418640646208) (lf 15101206673) (lf 15101206673)) (node (lf 7584211047) (lf 1004413780731969604) (lf 7584211047) (lf 7584211047))) (node (node (lf 12282159251) (lf 3342663) (lf 8117513256112264724548) (lf 12282159251)) (node (lf 66524279136297) (lf 8264961092519480180776) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769431) (lf 9298167937122211463254) (lf 66526963769431) (lf 66526963769431)) (node (lf 112434676557187077582389332) (lf 9002641686692668473352) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 103914386186389) (lf 3506545) (lf 103914386186389) (lf 103914386186389)) (node (lf 138551351550108) (lf 1135024762163740716) (lf 138551351550108) (lf 138551351550108)) (node (lf 53332555800657) (lf 1004393986301149204) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445854497302812229816) (lf 9002893890470824935436) (lf 9445854497302812229816) (lf 9445854497302812229816))))) (node (node (node (node (lf 155655) (lf 16846119099) (lf 115458653700116) (lf 155655)) (node (lf 270363) (lf 3359103) (lf 270363) (lf 270363)) (node (lf 1153027620231151776) (lf 123156980039726) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942183) (lf 1004423673115541524) (lf 942183) (lf 942183))) (node (node (lf 1138699) (lf 8658067553) (lf 114361155321906) (lf 1138699)) (node (lf 127005875364007) (lf 819734302656217104) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906414733) (lf 9150593966940080570422) (lf 15906414733) (lf 15906414733)) (node (lf 1117024664621465828) (lf 14764728412) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 88520417976457) (lf 3309867) (lf 129757942218856) (lf 88520417976457)) (node (lf 102816619585683) (lf 9298023790048298139676) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076883) (lf 131956025983066) (lf 51133264076883) (lf 51133264076883)) (node (lf 13577380161132323242088) (lf 1004423676470984774) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14564139145) (lf 3539285) (lf 14564139145) (lf 14564139145)) (node (lf 33539064487979) (lf 1080956277062533160) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439131) (lf 12818907144) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130803) (lf 127552476479496) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1409359877) (lf 139105067245757) (lf 8560172037099036901396) (lf 1409359877)) (node (lf 1826971) (lf 13826023502) (lf 1826971) (lf 1826971)) (node (lf 125357547602052) (lf 1008908577555300404) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047258181) (lf 990883183862710310) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 17248952513) (lf 129754720993336) (lf 7453250302387237781643)) (node (lf 128105521160359) (lf 138548129792016) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858300615) (lf 981886979388637242) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906726091) (lf 1044940128856637490) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161191059) (lf 3424567) (lf 7748515317645549535288) (lf 14161191059)) (node (lf 64325524332597) (lf 1080949679992766492) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045637) (lf 8265105228598277226574) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153054011731804368) (lf 1004421478118785104) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14698127515) (lf 3318163) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026797) (lf 1008906378532012076) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555767837) (lf 972852292678778888) (lf 53332555767837) (lf 53332555767837)) (node (lf 66528306077753) (lf 9003056017858387312648) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1006706695) (lf 9445872513900345000124) (lf 108862791794726) (lf 1006706695)) (node (lf 12953329821) (lf 1008923977362178134) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 16643981364) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 1004421475568648234) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3293449) (lf 120959433146436) (lf 1171471)) (node (lf 102266259726474) (lf 9298239956233342550032) (lf 102266259726474) (lf 102266259726474)) (node (lf 62128917192783) (lf 981890277923520576) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788191944845590572) (lf 1004410481660166204) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10182981059645553156100) (lf 3547567) (lf 8117540273311982485564) (lf 10182981059645553156100)) (node (lf 135801968418983) (lf 1116985074618040360) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 1117012562409111636) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315731) (lf 1044956066809110620) (lf 16846315731) (lf 16846315731))) (node (node (lf 33537319477261) (lf 3260777) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810925) (lf 15033172012) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353181) (lf 882782499154460684) (lf 16980353181) (lf 16980353181)) (node (lf 141303956283625) (lf 118756651761676) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 7305658333200028598407) (lf 2105583) (lf 103365502009386) (lf 7305658333200028598407)) (node (lf 1867908) (lf 1134986279256424464) (lf 1867908) (lf 1867908)) (node (lf 15906513099) (lf 105565330604086) (lf 15906513099) (lf 15906513099)) (node (lf 66527500754985) (lf 13288333382) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13892706439) (lf 3326231) (lf 120960238452816) (lf 13892706439)) (node (lf 131403384971431) (lf 864776894657495068) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618231379) (lf 123159127523406) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449731119) (lf 945863680263340100) (lf 7449731119) (lf 7449731119))) (node (node (lf 14429905047) (lf 3260747) (lf 9002983993249698086980) (lf 14429905047)) (node (lf 66524816023593) (lf 105564391079976) (lf 66524816023593) (lf 66524816023593)) (node (lf 1549304248486510676) (lf 9298276025712291807322) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 112434676557187076642734132) (lf 9002677715489687502856) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 121508719730843) (lf 3309941) (lf 121508719730843) (lf 121508719730843)) (node (lf 516143) (lf 1117015860944044076) (lf 516143) (lf 516143)) (node (lf 106390194929471083827036192) (lf 1004400583371014164) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056315) (lf 9003001976861882023948) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1106053) (lf 68727329366109) (lf 129752305074196) (lf 1106053)) (node (lf 221199) (lf 3473791) (lf 221199) (lf 221199)) (node (lf 614467) (lf 1135002771931168814) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1099000914557960212) (lf 1925349) (lf 1925349))) (node (node (lf 2885902347) (lf 8658034753) (lf 127555295051826) (lf 2885902347)) (node (lf 1035927981128999046) (lf 105562780467216) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1062963874826322060) (lf 864793388674187322) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1117024664621465768) (lf 15570108511) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 936828446616682632) (lf 3359023) (lf 8117396152626348228658) (lf 936828446616682632)) (node (lf 102266796662930) (lf 119857237147676) (lf 102266796662930) (lf 102266796662930)) (node (lf 51132995625029) (lf 136354475212896) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132188991568) (lf 936859779543466058) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 972878684649324680) (lf 3178841) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 138001394393267) (lf 9298275998224501112872) (lf 138001394393267) (lf 138001394393267)) (node (lf 8191345281055680184474) (lf 1004403881100640264) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577880279) (lf 7748434226463977652232) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630683653) (lf 141304224719085) (lf 7969939277134040809492) (lf 4630683653)) (node (lf 1564815) (lf 14362001443) (lf 1564815) (lf 1564815)) (node (lf 12027664488512300269574) (lf 105558753935412) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906709733) (lf 1062972118746890278) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957921293) (lf 3187075) (lf 114361826410556) (lf 24740957921293)) (node (lf 15637749897) (lf 9298086833846011674640) (lf 15637749897) (lf 15637749897)) (node (lf 114912858267791) (lf 9150566947541339553850) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250187) (lf 1004406083345154104) (lf 16846250187) (lf 16846250187))) (node (node (lf 14161240211) (lf 3309881) (lf 8117459206319666413624) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 8265123215508996046876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 9298140911126400680014) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679251) (lf 1004421478253002834) (lf 7852679251) (lf 7852679251))) (node (node (lf 14698111115) (lf 3473761) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504349) (lf 102260219002924) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839366271999406669852) (lf 1062972116733624328) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 113643749955258445950943320) (lf 6789149493632830849036) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 2617434119) (lf 1056891) (lf 120957419880486) (lf 2617434119)) (node (lf 1843361) (lf 702640712344371216) (lf 1843361) (lf 1843361)) (node (lf 12175256455500754599946) (lf 1008919572671742004) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040927463) (lf 1062942977796333610) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301739535) (lf 3293453) (lf 111063962566726) (lf 5301739535)) (node (lf 1053944579064422538) (lf 7084306414808068325404) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1513271053890756686) (lf 1135012667535818816) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980484331) (lf 1004418178241675324) (lf 16980484331) (lf 16980484331))) (node (node (lf 3691175955) (lf 3260741) (lf 8707854098070271393852) (lf 3691175955)) (node (lf 9076653869361651826838) (lf 864783491727261736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 1117024657037197396) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 1062977062656868447) (lf 2007157) (lf 2007157))) (node (node (lf 51131384569869) (lf 3244397) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472891) (lf 1008919572671741996) (lf 139101174472891) (lf 139101174472891)) (node (lf 778331) (lf 936825694683004940) (lf 778331) (lf 778331)) (node (lf 136905641238713) (lf 134149814779916) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 9740061023700435124228) (lf 2056431) (lf 118758665027626) (lf 9740061023700435124228)) (node (lf 56628540203047) (lf 783705505637187600) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713357) (lf 9298023804341949300790) (lf 13624713357) (lf 13624713357)) (node (lf 108807751488355205487820840) (lf 14966931530) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9346855575561) (lf 3490077) (lf 118761349382226) (lf 9346855575561)) (node (lf 1071961176664260774) (lf 1134992876326256668) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102157552558725185994768402) (lf 14362001492) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194287) (lf 990899676537126980) (lf 16175194287) (lf 16175194287))) (node (node (lf 12416376969) (lf 3457359) (lf 9003074065242245660740) (lf 12416376969)) (node (lf 106115288719529) (lf 113260972589096) (lf 106115288719529) (lf 106115288719529)) (node (lf 16711885015) (lf 122604673818632) (lf 16711885015) (lf 16711885015)) (node (lf 1135043461982863588) (lf 93467615510536) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 121506840682637) (lf 3424633) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564847) (lf 837765192095268910) (lf 1564847) (lf 1564847)) (node (lf 141302345441489) (lf 1004410478975811604) (lf 141302345441489) (lf 141302345441489)) (node (lf 8389615675) (lf 7231871355800711905300) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1138823) (lf 114852675792889672658419804) (lf 7748461254658811691028) (lf 1138823)) (node (lf 1319067) (lf 92364614205475) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 12214255668) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1004400584578973734) (lf 1990887) (lf 1990887))) (node (node (lf 10403029131) (lf 17249050873) (lf 107764488110136) (lf 10403029131)) (node (lf 57728185999399) (lf 9150449830861283524624) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 9298023806540972556346) (lf 1695823) (lf 1695823)) (node (lf 8255283307) (lf 15839518828) (lf 8255283307) (lf 8255283307))) (node (node (lf 1204243) (lf 3522863) (lf 7231970454783723536440) (lf 1204243)) (node (lf 1089973376620322962) (lf 138548935098396) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 46734814781461) (lf 138555109113976) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419347177) (lf 972888576562495562) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1946378259) (lf 3359067) (lf 1946378259) (lf 1946378259)) (node (lf 138001260109979) (lf 426028) (lf 138001260109979) (lf 138001260109979)) (node (lf 1810525) (lf 882780300131205128) (lf 1810525) (lf 1810525)) (node (lf 16577650871) (lf 9002839845076273135624) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221568645) (lf 141304224653501) (lf 8707908119275567382548) (lf 13221568645)) (node (lf 2214830097) (lf 16107044899) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 1080969471201902644) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443613413) (lf 1004403883382341674) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887652997285959254020) (lf 3285391) (lf 127555966140476) (lf 9887652997285959254020)) (node (lf 32438747504683) (lf 1116971880478834704) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717199) (lf 12885590080) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941613) (lf 1004418177973239864) (lf 1941613) (lf 1941613))) (node (node (lf 29139004465171) (lf 3522875) (lf 9002983986652628320312) (lf 29139004465171)) (node (lf 65424633258023) (lf 9298167905236374257692) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587207) (lf 9298239990318203011150) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255332435) (lf 1062972121699680338) (lf 8255332435) (lf 8255332435))) (node (node (lf 15944730714125) (lf 3162467) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860061) (lf 105558753935404) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 1004393985764278284) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643749955258445145505848) (lf 97865930522636) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 10134560903) (lf 1007735) (lf 8560136018197622521894) (lf 10134560903)) (node (lf 319523) (lf 819734300642869264) (lf 319523) (lf 319523)) (node (lf 14698537163) (lf 123151745450036) (lf 14698537163) (lf 14698537163)) (node (lf 16040911047) (lf 12819300408) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301985295) (lf 3457297) (lf 129755660517446) (lf 5301985295)) (node (lf 59927477723149) (lf 10469343260) (lf 59927477723149) (lf 59927477723149)) (node (lf 16174948559) (lf 8855446067257749012544) (lf 16174948559) (lf 16174948559)) (node (lf 16980484325) (lf 1062952873400983612) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237139) (lf 3211591) (lf 8560199085085080240196) (lf 1237139)) (node (lf 31339772813353) (lf 1134999473396023336) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 9150566962934502342742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867061) (lf 76974940848136) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85837127663781805736280076) (lf 3285391) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138551351550138) (lf 131948912214060) (lf 138551351550138) (lf 138551351550138)) (node (lf 1827035) (lf 990868890211549196) (lf 1827035) (lf 1827035)) (node (lf 141303956054201) (lf 9002839847275296391180) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1188972292932182022) (lf 2023647) (lf 134151828045866) (lf 1188972292932182022)) (node (lf 88859811120685952352403462) (lf 9664102416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832771269) (lf 131953610063926) (lf 14832771269) (lf 14832771269)) (node (lf 13282196226605860028456) (lf 14966980688) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 44531361882121) (lf 3490079) (lf 134154512400466) (lf 44531361882121)) (node (lf 1466419) (lf 102265050841116) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 16643981396) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911023) (lf 1062957271447494724) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416458901) (lf 3211601) (lf 9003056058540317540434) (lf 12416458901)) (node (lf 136901614297257) (lf 123156577386536) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398278219) (lf 105015977697340) (lf 51133398278219) (lf 51133398278219)) (node (lf 138555110105316) (lf 103363220307976) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 121508719730837) (lf 3187075) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788228421268288241696) (lf 1135002771930906670) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8302034753247350751392) (lf 1004413777510744084) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 16980599027) (lf 93468420816916) (lf 16980599027) (lf 16980599027)))))) (node (node (node (node (node (lf 286725) (lf 16846315707) (lf 108861583835156) (lf 286725)) (node (lf 8117414157133615939724) (lf 3473789) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 869299194305118368) (lf 11677630510) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 876645) (lf 972858889748545556) (lf 876645) (lf 876645))) (node (node (lf 11342520453) (lf 2105473) (lf 103366038880306) (lf 11342520453)) (node (lf 127005875314855) (lf 1134986279256490000) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906513037) (lf 1116992771199762486) (lf 15906513037) (lf 15906513037)) (node (lf 132506789388457) (lf 14496292952) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10035389081661512728584) (lf 3424553) (lf 127558113624156) (lf 10035389081661512728584)) (node (lf 92487031301390908245950482) (lf 864776895999770652) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089988771729391762) (lf 136353804124246) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926084186217) (lf 972886377539240006) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12416458889) (lf 3277139) (lf 12416458889) (lf 12416458889)) (node (lf 16711622825) (lf 963862685006069800) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357895706) (lf 1004393985495842824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147447) (lf 115457848393736) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 873778601320824964) (lf 114852675792886373586534460) (lf 7748515297854340235284) (lf 873778601320824964)) (node (lf 1269911) (lf 12885426211) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 864793387331960884) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1876069) (lf 1004417077253636134) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 17249018081) (lf 118759604551736) (lf 11476885643)) (node (lf 11342766217) (lf 123154966773776) (lf 11342766217) (lf 11342766217)) (node (lf 43435743043599) (lf 131953878499386) (lf 43435743043599) (lf 43435743043599)) (node (lf 7181262891) (lf 846774592856358962) (lf 7181262891) (lf 7181262891))) (node (node (lf 10134659219) (lf 3391797) (lf 8707709980683172020280) (lf 10134659219)) (node (lf 64325524299827) (lf 963856087936303132) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327403610181) (lf 1117005965339295822) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011731837160) (lf 1062972121162809418) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537361555) (lf 3178845) (lf 10537361555) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 837769590141796396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294557) (lf 1004413776705437704) (lf 51133398294557) (lf 51133398294557)) (node (lf 66528440295481) (lf 7969939270536971042824) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 13221666949) (lf 139104127525053) (lf 101166210285606) (lf 13221666949)) (node (lf 6510092321) (lf 16913031292) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177349128326) (lf 14630469684) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876165) (lf 1004413778987139114) (lf 1876165) (lf 1876165))) (node (node (lf 10537279629) (lf 3178761) (lf 114362363281476) (lf 10537279629)) (node (lf 90068884532267569981440010) (lf 9150593946049359642640) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092566125265038) (lf 136352327729216) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314408036) (lf 1062972119954849848) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10182981059645553156114) (lf 3473729) (lf 7969876248729490063420) (lf 10182981059645553156114)) (node (lf 101717107859607) (lf 11274649640) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 1117010363385823316) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662515) (lf 1062968266563772504) (lf 16443662515) (lf 16443662515))) (node (node (lf 18143888187405) (lf 3342691) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311917) (lf 688172) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980386013) (lf 14966423564) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456473) (lf 111060070252556) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 11208417415) (lf 115457138689183988937637950) (lf 9002956955159259398182) (lf 11208417415)) (node (lf 1867944) (lf 981863889644126224) (lf 1867944) (lf 1867944)) (node (lf 8634058124478159274122) (lf 1135026961187029044) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9076870068535266164902) (lf 13154115652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745222795) (lf 3277077) (lf 134153975529546) (lf 11745222795)) (node (lf 11142328850567594819598) (lf 783712102706954268) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16174948497) (lf 13825114190) (lf 16174948497) (lf 16174948497)) (node (lf 7584211023) (lf 936856487451033668) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429642899) (lf 3162443) (lf 8560235113882099269700) (lf 14429642899)) (node (lf 35737953542185) (lf 9297978760649094119464) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526963769429) (lf 8855446081551400173658) (lf 66526963769429) (lf 66526963769429)) (node (lf 112434676557187077582258228) (lf 81372987424776) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 121506572230805) (lf 3539313) (lf 121506572230805) (lf 121506572230805)) (node (lf 532543) (lf 1008926169741606956) (lf 532543) (lf 532543)) (node (lf 106389051217826615441096736) (lf 12819005460) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 9187586568371679461560) (lf 9002902897670079692812) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 155659) (lf 2072701) (lf 118757188632596) (lf 155659)) (node (lf 270351) (lf 3383707) (lf 270351) (lf 270351)) (node (lf 1153027620231119008) (lf 131953073193006) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942187) (lf 1044916484390510612) (lf 942187) (lf 942187))) (node (node (lf 1006739467) (lf 8658067521) (lf 115460666966066) (lf 1006739467)) (node (lf 819750800968704134) (lf 9150404794865009737744) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15906611341) (lf 9150666024534118629430) (lf 15906611341) (lf 15906611341)) (node (lf 9150666052579048063144) (lf 14967079004) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114908697043081) (lf 3326251) (lf 134155988795496) (lf 114908697043081)) (node (lf 133603213631667) (lf 113260167282716) (lf 133603213631667) (lf 133603213631667)) (node (lf 48933972369477) (lf 136354072559706) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488510992464) (lf 1062958370959122502) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 828750302433935496) (lf 3359063) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 94905178124558541550665754) (lf 1116985074618368040) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139083) (lf 9127583752) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130791) (lf 129751499767816) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630585349) (lf 139105067180253) (lf 8560181044298291658772) (lf 4630585349)) (node (lf 1237135) (lf 688163) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 1080966172666970164) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 1004423674323501094) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 17248821441) (lf 134152767569976) (lf 1155085)) (node (lf 128104447402121) (lf 927820693713305616) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967755) (lf 1008908577555513402) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906726059) (lf 1044932977064927282) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 3522871) (lf 7969876246530466807864) (lf 12013723795)) (node (lf 64325255864341) (lf 1116978477548601372) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995510293) (lf 9150548944137946316878) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153054011597586640) (lf 990906273606893648) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12550627475) (lf 3375457) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 1116992771199516716) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 990866691188293640) (lf 68725987057693) (lf 68725987057693)) (node (lf 66528305946681) (lf 81373255860236) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1543577607) (lf 9445872513899808129212) (lf 114360350015526) (lf 1543577607)) (node (lf 15100813469) (lf 1117024657037197347) (lf 15100813469) (lf 15100813469)) (node (lf 58829979639883) (lf 16912449588) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274535) (lf 990885382885965866) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140973579) (lf 3326217) (lf 127556503011396) (lf 1140973579)) (node (lf 128655344124075) (lf 756690502795198492) (lf 128655344124075) (lf 128655344124075)) (node (lf 53331750412305) (lf 1008911876090396736) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429788193594314358828) (lf 909830485197799484) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10537312403) (lf 3178821) (lf 8560262131081817030716) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 1134999473395957800) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 1135026961187029076) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315699) (lf 1062970465587028060) (lf 16846315699) (lf 16846315699))) (node (node (lf 33537050976269) (lf 3309929) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 16107044908) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266232520860) (lf 1004410478438940684) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141303956283609) (lf 120955675049996) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 1122313) (lf 2105567) (lf 107763548586026) (lf 1122313)) (node (lf 1368103) (lf 783705503489703952) (lf 1368103) (lf 1368103)) (node (lf 14027415693) (lf 864791189650931766) (lf 14027415693) (lf 14027415693)) (node (lf 66528037642341) (lf 14966898758) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13892968591) (lf 3391773) (lf 127557308317776) (lf 13892968591)) (node (lf 131403384971407) (lf 10469408796) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026216531) (lf 131955220676686) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194347) (lf 1004418178778546244) (lf 16175194347) (lf 16175194347))) (node (node (lf 10134659209) (lf 3293515) (lf 9003002007648207601732) (lf 10134659209)) (node (lf 11511056563710617616424) (lf 864783493069537320) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1549304248956297300) (lf 9150666047623862812768) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 139104933028083) (lf 6272640657369000624136) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88521223348365) (lf 3252619) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581247) (lf 1135030259721961516) (lf 1581247) (lf 1581247)) (node (lf 123709890961617) (lf 846758100181942292) (lf 123709890961617) (lf 123709890961617)) (node (lf 8389615731) (lf 9003056020057410568204) (lf 8389615731) (lf 8389615731))))) (node (node (node (node (lf 1138821) (lf 68727329366077) (lf 134150351650836) (lf 1138821)) (node (lf 778267) (lf 3506559) (lf 778267) (lf 778267)) (node (lf 680003) (lf 8265105211006091182126) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 1004396186532397094) (lf 1990885) (lf 1990885))) (node (node (lf 5033385995) (lf 8657969249) (lf 129754318340146) (lf 5033385995)) (node (lf 1035927981531652230) (lf 7600923328666862616592) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062970472298791052) (lf 8043645209526441345082) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1117024664621449384) (lf 15571083368) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 936836693155233932) (lf 3408175) (lf 7748515314347014651954) (lf 936836693155233932)) (node (lf 133053390700723) (lf 123155772080156) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327672045651) (lf 138553498501216) (lf 64327672045651) (lf 64327672045651)) (node (lf 132507192107241) (lf 1004417079669555274) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972878685320429704) (lf 3211609) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 103916399583387) (lf 95661001654316) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675162) (lf 860290892048072712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577880247) (lf 7969795155348894924808) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9463472261) (lf 141304224719069) (lf 8117513229723985657876) (lf 9463472261)) (node (lf 1826959) (lf 14631329882) (lf 1826959) (lf 1826959)) (node (lf 12027736546106338197510) (lf 963875879145439284) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443580645) (lf 1099000915765919782) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887580933094851559428) (lf 3195139) (lf 115461338054716) (lf 9887580933094851559428)) (node (lf 128105521160329) (lf 963849490866536464) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405666967695) (lf 9298167921729048674362) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250155) (lf 1004410481391730744) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161436819) (lf 3359035) (lf 7969939296925250109496) (lf 14161436819)) (node (lf 11363716799950966136852) (lf 9298140883638609985564) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 102762974726246480931749908) (lf 9150593980134220103758) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852679219) (lf 990907373118521426) (lf 7852679219) (lf 7852679219))) (node (node (lf 14698373275) (lf 3490145) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860085) (lf 981886979388424236) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492372788973043740) (lf 1099000913752653832) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 113643749955258445950943288) (lf 8560036924712169029644) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 4764917767) (lf 1056887) (lf 127554489745446) (lf 4764917767)) (node (lf 12953329809) (lf 756683905188560912) (lf 12953329809) (lf 12953329809)) (node (lf 12175328513094792527882) (lf 1080977167783411764) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577798375) (lf 1099000916034355242) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301723147) (lf 3326221) (lf 114362497499206) (lf 5301723147)) (node (lf 33538124898317) (lf 92369446043676) (lf 33538124898317) (lf 33538124898317)) (node (lf 1513262256791076880) (lf 8265105220901695832128) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 139104396091621) (lf 972880879981101116) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3691175943) (lf 3293509) (lf 9003002003250161090620) (lf 3691175943)) (node (lf 9076653868811560468630) (lf 11274715176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 1135039055815114836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727597867123) (lf 1099005865245966440) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 85835946946058649289785356) (lf 3260781) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100906021021) (lf 117653516222508) (lf 139100906021021) (lf 139100906021021)) (node (lf 778327) (lf 945832893937762316) (lf 778327) (lf 778327)) (node (lf 136905641107641) (lf 6936804511016068513804) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1188959098322862084) (lf 2056415) (lf 120957688315946) (lf 1188959098322862084)) (node (lf 88859811120685952419553314) (lf 819734300642934800) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15906611403) (lf 113261912113206) (lf 15906611403) (lf 15906611403)) (node (lf 13282160193960349040680) (lf 13959299135) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 44531361898509) (lf 3522845) (lf 120960372670546) (lf 44531361898509)) (node (lf 1071961176664260750) (lf 100066027552796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438002440724053245970) (lf 14630469716) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943823) (lf 1004423676336767044) (lf 16040943823) (lf 16040943823))) (node (node (lf 14563860617) (lf 3490127) (lf 8117540285406610391122) (lf 14563860617)) (node (lf 12953526455) (lf 11274977320) (lf 12953526455) (lf 12953526455)) (node (lf 16711950553) (lf 122605479125012) (lf 16711950553) (lf 16711950553)) (node (lf 138555110105330) (lf 8560054936911655288840) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 121508719763613) (lf 3449251) (lf 121508719763613) (lf 121508719763613)) (node (lf 1581121) (lf 864786790262145070) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 891794096455729172) (lf 123709622460577) (lf 123709622460577)) (node (lf 8255332443) (lf 7748380189865518874644) (lf 8255332443) (lf 8255332443))))) (node (node (node (node (lf 1204359) (lf 114852675792889672658419772) (lf 8117396136133673811988) (lf 1204359)) (node (lf 1319063) (lf 1597484) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 100061195714612) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1004403883113906214) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 17249050865) (lf 108863999754296) (lf 11476770955)) (node (lf 57727112241161) (lf 113259361976336) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139655) (lf 113262180548666) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742795) (lf 16375513151) (lf 7315742795) (lf 7315742795))) (node (node (lf 1543675923) (lf 3162419) (lf 7305757431078695960632) (lf 1543675923)) (node (lf 33538930286643) (lf 927827290783072284) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135158293) (lf 963883575726997582) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507057856721) (lf 1004421477716131914) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3959660571) (lf 3391835) (lf 3959660571) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 5637570604) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555817045) (lf 1004410478170505224) (lf 53332555817045) (lf 53332555817045)) (node (lf 9150697582724241866934) (lf 8560136001704948105224) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 10000375941) (lf 141304224522429) (lf 9003056024455457079316) (lf 10000375941)) (node (lf 4362346525) (lf 16107044931) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151111) (lf 1135012667535654964) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906676933) (lf 1004406082405629994) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887652997286160605188) (lf 3293443) (lf 129754989428796) (lf 9887652997286160605188)) (node (lf 58827026571307) (lf 1134986279256752144) (lf 58827026571307) (lf 58827026571307)) (node (lf 131405532684431) (lf 117660629778496) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930667) (lf 972882535221231672) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 46732801122323) (lf 3350935) (lf 8560280143281303289912) (lf 46732801122323)) (node (lf 93696104730989123407855638) (lf 92362466754600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003847) (lf 9298276019115222040654) (lf 65426781003847) (lf 65426781003847)) (node (lf 7718199347) (lf 1099000918718709842) (lf 7718199347) (lf 7718199347))) (node (node (lf 33537051025429) (lf 3195235) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738221977645) (lf 981890277923356716) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890977949) (lf 765688908842614796) (lf 123709890977949) (lf 123709890977949)) (node (lf 113643749955257345633878072) (lf 101164465455116) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 11208302727) (lf 1007727) (lf 7748515307749944885286) (lf 11208302727)) (node (lf 352291) (lf 837748699420786704) (lf 352291) (lf 352291)) (node (lf 15772278987) (lf 131948912214068) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 14966784056) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956875) (lf 3490065) (lf 134153707094086) (lf 9731956875)) (node (lf 11068532865973856059404) (lf 85767544471580) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027448465) (lf 9150593972437638709312) (lf 14027448465) (lf 14027448465)) (node (lf 1135039063399416036) (lf 1099000917242314812) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1237127) (lf 3227975) (lf 8560226106682844512324) (lf 1237127)) (node (lf 66524279136309) (lf 6863008542915004121128) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 9298140915524447191126) (lf 1777753) (lf 1777753)) (node (lf 66528305913909) (lf 6789032397843495747592) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85837127663780156267462668) (lf 3375473) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1135012671898730652) (lf 136347495596076) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1827031) (lf 1044912086343999500) (lf 1827031) (lf 1827031)) (node (lf 136904835801273) (lf 9002857861673805905932) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1188972292932182020) (lf 2023615) (lf 7453367404769078444074) (lf 1188972292932182020)) (node (lf 100617059377319) (lf 927820693310439440) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906513093) (lf 136351656640566) (lf 15906513093) (lf 15906513093)) (node (lf 136905372803303) (lf 14094426194) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 44532435656717) (lf 3162407) (lf 120960775323736) (lf 44532435656717)) (node (lf 32439284441139) (lf 837755298235498524) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953375891) (lf 16912449620) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040714415) (lf 1062972120760156228) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563942549) (lf 3244369) (lf 9003002018643323879512) (lf 14563942549)) (node (lf 16711622839) (lf 131952670539816) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978131) (lf 630578720997998600) (lf 67626206978131) (lf 67626206978131)) (node (lf 2023543) (lf 107761266884616) (lf 2023543) (lf 2023543))) (node (node (lf 121508719730829) (lf 3219847) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806492703664705601568) (lf 9297996778346138517550) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9445746397716005191840) (lf 936830092729516052) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 16980599019) (lf 97866467393556) (lf 16980599019) (lf 16980599019)))))))
set_option maxRecDepth 524288 in
private def p38965 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x200c1d152b58d42097c16c91faa427227c90952b39146102a958c41f0a0d4abe32680530cf24ab603d92ab939e23364d688cca55309440cb52a782c20d524adc41b0cb2111a48ac65b05211cee389895b1229194606982e6867b194439d833d0c2209ec46289c6874b0fc41d252a587e2200c1d252a38356081a950c6b901560b4a94fc8890eba208217cc3f505f14a76322826ca5134a24948529b9f723f0416c8fd2a53318b433c529785ea4a5637e86f90c494a4e29e856c884b1044212529184be0244162490985b62422207c8af081d4a3e3168428a51b0a941a98296a517119c257849aa513474446852879ef603f47df528590e621a43f4528391162082940d04b053e433a93fc1630ab149f61f887430e8e0e9a93dc033085549e610e8227032149de1f887430e8e0e8293ac25f01320b12215c6310855242631886a10822097c0488033058a24242154957935a255a939c21d044e065a932c64724c949c6322877491d326b4474526f80820992936c04104d949ae4228776a4d310440e891e9241a499e4ac88eb927e23aa932c04904d1498e127887710d2136c2e48600a34719948d152618282076a92fc5670bd149761f788af04b6102a92dc6e907da034c172525987b2495e451840ca4ab223c1fe52538ba6225c26985eaa4a310443188426918318bc460524fa456227444247db883617842ef844a8c0722bc30147c98f921f6c442491f8a56052208dc9fd123d045608d822102294936022826a8c07176c12d8602833309440728112832b065410f8198a49704dc285433f87d60cfa924c02f084e01dc923c8c912a13f86017802b1fc1491631d8268a4370f9c90d5243805e109a920c343234548fe01391ab06220d4a91ec04104d148ee2ef91ad004e069c11c5239928248de5078914a46b174c2f581d9246726c4918ca0511dd48be129922d82c6065a915c7ff0ffa1892914c0e30231489e3588700a44b0fbc2075223842a0412910c6e90e2513162f080ef0989487e2e98247243617ac90ec949136f26e44db521b848e100290cc16104a60ddc0cb52178ff606941c7521587e2202c909c6ef110948462ee83f1101a2212907c751026e0c62105c7410c4a1e3c3bc42098412087410551fb8c2247ec366520d865214cc090814aa417194c02c8438919327fc46452098dea1caa903c05300f522e64a880531172232403d47eb900622123f3c7eb10d61f9a902c89f1091480e40a86cca40309e44a751ff8c32184c22351fd8c2247ee4e889fd137947e634f86c891cf09240c948bd92aa22f44738144a3ef032c0f181ef047147d61cb8238a3e7109c36691ed92a627564f789d4821b07cc08680ca921347b448451f1917a27ac3b551ef8f3a05b41a9496792ce47b64fe894ea3d705ec0b78238a3d318cc01a85330855479e3ce816d0ab147964ee88e6a3c71f043e68884a3bf13748e7c6f30e554726110821f05f221ec1aa51c78dea0be28dfc8010b2d46e631d826692c7027c065495d8bb6180a480c7c70fb22212367c3470d97019c14a46078d9e181c365472f82e208e2394c72910da1cba093c69f0d9903e60948127047101ce1528264800f03e40038073120212348df4901805e431c24390d091ff247c4fe89e890a719e48ef88fe80e7471c015807308fe3f22039c02b1fa5001e06980f900e6035407980cd000e473a262c6ff09890bde1fa82f690a3178437f84c8804b21444348852800f46e48eb80068013002400191c8800f00bc0169005005209b401780290012000c3098619218e3994734846f218a1a7c22b8969117224044ae800723b6412c01290c303c607bc061806b089246b411c49058bc21312462c8c51209240e48189ad12c547068e0890892b7283c4ef48b593fa259a13cc8b512b5001e00380010c9e09e28f0c95b23bf27f44e451d193fa24224b7d1d112d1009601790c7004a412a460c8170d9900960178e691cca00a400480070006032c2378487003a009404e809f218a434483786a708ae25a44b788b91182257448691db058e0b0c861838b05b2199422490b107b6094c8eec163047141fe350869f20fd261e45e8986a3b7002400091d98c9a10da8ebc647005209b28eac679139722e44e551d38cf218343b24921917a24828e8c8b912b9473e017802b0052472c7e151cd8f563f528e5c64704d9472634f8456a38f00bc0158fc2a38b1b348e1c967238327f44e851bf890243c28dec9ff12010bce1fa82f2a37723044b751b9805e00a4136863b0c8e433a8dbc9fd11fd46d620c842c921727bc48551b38c9e19e28d8c109235f26d446ec9e311b946b60b3816b004d46ae0b48165004d46a60af815d004d10361f7840ca34f20040d68596a34b034c08351a380d60a5264bc937141e28021ffc3e707fd1df60958318820302d408047778efa185c3bb4bbf85d60b325dbcbbf077e0eac5db8bb90b3e2ed25dfd1a3192e0ecc5df859f1781325e64c859f192d468e5de83b319294686095919f8e8e0c628cec21f044e081a8cdc24902c2065a8ccc86f10da106c20e84c8a32f08841148206a32b14b428a913aa32718741878296a32342fc38490bca31f425c3849094a24f44943849126a31b21c4437918b80c6019c11c5189807e054a81bc50f0a4240da8c3c4110a5210928c2c2dd05b23ee28c1c24707f9) (ReplayFast.packedGroup 6 0xec132525f911a16bc2f452558a364012924cf5d1f1e0b6c7ba52439fa2443416d9078a47f27843885235826e1d4418d521f9f1e18c47bf5213802a007c0a9520d904218bc411520387ea4bd28fbc03f23ed243e12f890ea3e7107494551d9a51a0a4a8e9c3f3247d472620891f2a30f18ac8e9518387e64a9a19ec25d067928661fa9296942f090491a4a158822492248fc02d123d284e449925e942318bc9014a0f87ce487a080c23d020128162ea92e8940700bc94749ff8ffe484a328c3ed0ca127f61f392548857104421549f78822490a4f7c03524d1278e11191c89373104c8ec410d806e04324d6c03524190c16130830488030f9c20042e587da0b92162c25f05890b1e12f82c68587097c161445b882a116a2f5c5d30bd510ce20984328873104c21c434187d60d0213dc25d04f509de12e827684fb097413e42e787da0b9a22bc41508ad0ba61f682e886170984185430984c20c224d1c3e723050ff61f383fc87f70f9c1fd43f987ce0fe2213c411084d253601a91868847104421144f7882e13da21ac413086910de20984368877104c21d44f3882e13ca27dc41709f513d620b84f48b0f17542c344a98bb212a24a5c94d129524f64a6893c925f2534497491d929a2472470c94d11c1086e4dc821a91eb26e447a4977937225da49fc9b91345237e4dc88de82b724fc0ad4013927e004a46bc93f11ad233e49f88ce924724fc49148bf935a22fa46ac9ad11a927864f189e092eb278c4ba491993c62462489c9e31225262e4fb898a925327dc494499193ee26424f5ca051405267e502899e931328144c44939940a24e2493ca05124d244650289109383283c4e048c3941e230a4ceca0f1339263e507898e92e7283c4b94937941e24da495ca0f125527764ee89ea935727744d5499b93ba266a499c9dd126526a64f789a892ff27bc4bf496b93de25aa469c9ef11a5265e4ff899692fb27fc4be48fd93fa23f2459c9fd116526064fe898090cf28544334a0d9432219a4e3ca1110cd271650b88669387284c43349c1941a219a308c9c30c2126fe4e08610937b26fc30848fd937a184247dc9c70c2123e64e28610843723f410d48ed91f6086a461c8f90435056e476815a8027230c00948bf917e004a45dc8bb002522de45b8012916722cc00948ef8482174c2f589b1140a23bc0cf81db14061fd441089af141e24dc194838ea643119c256849a871f0fa41c7439187d20e422c2c5d50b09150e2eb85428a8b175c2a244ab8bb212aa22ac41508a9116620a845888a7105422944f9882e13e22f4c5d30bd1179e2e985e6a06f14a481b5035848e40d21d0c3f1074110b620c842ca37f17748df52b387de4aca207c25b081d49fe2ef927ea56f0fc495b52c5883e4b12920c6652481494e1229252a437226c90d52758d4e49d2925c751249547a620891e8a3ff01848ff521787d2485a905c4132415471e1fa91c6a63f18e48da51a78b8a469a039c04500e50bd61fa82f485f70fd417d44c98bc213222c9c5dd0b25119e20e84668987178426144c18bc21302263c5e1098d0d461f9835086ab0fcc1aa435787e60d5a281c41f0a050e9e1f883a6873f0fc41cf4bbf81462efa285c41f0a15141620f85048893106c224455d8bbe15722adc5df0ab515662ef8558869f0fcc1a7435387e60d4a225c41b0895111e20d84468887106c221444588361112284c41f0a1115562ef85548aaf177c2ab440987de1022205c3ef0815101e1f784068bff176c2ff459b8bba166a2cbc5dd0b2d16562ee85948b3317742cc45fd8bb617f22fdc5db0bf518062ed8600a5e7106c979505f86fe417a98ec64124794afe20f92bea63719149265259849a49628f3c5df23cd47be1f991eea63318dc3ba53178dea1cb298ac23d016a040410a81d6a62716ac966531183ca08e2987c03508514c360a5930ba4ce10a2984c61d0ee9241e4fb8906a0c7058c8318190932726e44c9492d93ee24b2983c6f50e4d4c161478291002a184c13553038ed210a4980c95713d93fee09090669feb3fd47fd52ff84a6103297ec8e913d94bee03192f105254be6331865b0fc54bde36886d70c494bd644282f104714bce035866508954bc607580e7004d10a62088428a0bf0fcc3c9816106a540d62e9889b0bd140a680890bb039e3f3a7fbcff70a2214ac29390269fef3fdc28f851b20513fde81a853322c5141e20f85069feb3fd47fb853320bd3fd628f851b1fe94bbe1e285ad2599459e299851f22cd4bb644985670b5a4b5c975c2411376076c47bc94d11ed4b3612392cca5d306943fd84ed0b094b9e128818e8743200c1d052e5a44607622f6c5d30bd910b601e842ca5c7177c2ed8578a5c3196c34952df8de21bbc31252dd87e605841a752db834e009a96cc9b313eb27dc4fa52d78ba609042d685e8a5ab196c34752d390d621cc4245067882200d40a492670851141e3a88506a0c7177c8d192c10f32156a7fdcffb20ce147483152d19c2a3cfc28e8f00a59f434c80b851d21f9141e09b8506a59b174c44d85e9243a0ffa1d1c3f107454b2e10e8227031d243e35080910c220b0c4e3893f121d4b261128233031d4b1e95d8249044e0812962c12d0a114b0e95e92c180be0a5295fc5dd0bbe140a95ec6630cbe2212183c261060d4aee124818ea573107c0968506a56f)) (q (ReplayFast.packedGroup 6 0x17fa8c6c86d231a0be24e3c245099e50121c1c383294124e649c89c6a947278443354a191524892a4fc16d0ab952763f99386a9371e143dc5499826a04c411c549787e206ac11c549583560e9269dcaab1a3213446784acb9a4e133c55e434ba3260d2a563c27f05f52ace5598d6f1596133c69d4ab39566134c2688d3695672b1c2668ab2a9271bfc07784c6815b06a407480aca8af0564a2b5491875a0af49c7548f89a63452a46c1f101f1522e1ff94899272250aa43c09f290950dea1b8426a90b1abc16853f787ae4fda9b2c24726c94ed62e093b4a907345455584cf19e152060d592b6951f0d6c547547f8e8e1de2a3ec5cb049e4a8aa3dc1a10b4e498234bc7fb122d1a5634a86130d2d488e11e88df11ea488aa3cc467093151de06a823d099e51d69e99473a35e0412a01c897048a500a145c0eb05160be29fcd3f9020951c631e8774a8df014413d54598dfe5162a36c61724d951ae35b82d2a8d31fcc4115335a66a076aa2fc5ab28bd0d3e0b2834e92eb25d44da546785fe485aa32c2ff071d518e0958314a8c305b42ad545fa5064ccc929545d82c6156aa2dc5e9266620829c3c88d270d516607782f8922f0af492d89170721515e3c5833ea8ab1314950933e88c7118c0da8598a89b1174a265453911608f436280b5252d51460ac878b254d513e4578600a89b21a44368599289708a44824cb58fea1fcc65a544986ea4894a20c86b10da5102a23d39103b94cd647a893a922f24e448b523f8d8a134c4469253266a26d442f923ea5eb014432792f4a88b00fc06548ef8b5e23baa21c2290b3150fe13f82f505e621eca1f53dd895612a432693dd08b1510613f82f9287f08bc1aa543d8cca01ac224543b8276065299fc0ef267d50e605c88bf91ae25620cec2c500a222fc486413d827a0672a1bc679286b272c4a854338c6e46d2a18c24f279550be01c805d004d50b699985e8a85708a408c5429878a5022a13c6610891509631b8778a6e320049b8542382c2064aa10c1ad0b7e081a9aec24726b9507e30a861f0ef150763228266a72b0b4416686b92729506e1328267002e185416854198fda0e92a0bc63b24d9505601d94138c8209b2a08c2bb0749503e4cf89b0a81b244c90d540b86ee4972a04c3ff03ba501e47a8948a80b035408254038dce035494b54018c2a49b29bec8a126f94ffe32086dea5ff22b497f53fd8c760acc92653fb834e06a4013434b86960c629fcc8dd11d94fde0d592a4a7c71ba4069897912e6238448e89df27c54fd637480d3135e26d491b88dd13c24f8e92d93e30209276e46b89daa7e70aa498d53f18f2a22129f7c6ed09511d2e3a58884a7d709349f553eda36a12629f5c8ad08194fa637682e4a7cf00949f2c04525394f8e16d8710a7c3011413653df929226dc2f653dda37623e29edc03301794f6640583a4a7af034c3749296a7ab0f2444783fe8dd70ef437553d38b5e4f4644685eaa79f228c97f5221936a278446e89af246e034c37492210ca20a7c08353a787924e9a9e6c2bb24b54f2e4558600a7931abc16753c78c8646d28eec5df23b94f16455932aa787223c9df53c1915a1cb29dfc3ff10464ef64f58942a77705440a78026a77325dc4e253b78ae648b29dac801276706b49b85349a6921c429d8d2f105ed4cd644b933524a5274e4e589d2a69b22842e3934c8df30bcc17c86f905a54ebe8d785eca75b08bc0c753ab84aa17fa9c0c89f27014ea6366807b119e276a9d3c23f0b5e4e929c9c8ad241948ce406859aa41b094c9c9419d833a076a3c4c24109a602d49299233136a085446e81048dd71fd40cf83e90b5e223412085d3135e26c449b923113d60e441c781db03ba208c410920d01221a8439b81210d9227448e8811b11fa0b0c18387890dd627029d2c4d326b94e8e0b08352a6b71b9c9ad53a1915e096c9c9539f8c2e0c629cec0d327370ffc4898104a733201c0d78313074d4e5e9a88710a72b06dc2cc5393870248929c8c8f714154e3e0d287fb072123ce0ee88f302094e36110822f03214e2e02f8292a71311742ca5387a66a17aa911d22303b94e062719380a70b196c149538392260ffa9c0c5c726ff0954300537d849e172c300537b8b8e1802995c24f26554de63208266a6ef06b42cc5375834216a49b9c7f30b0d4dc622e8598a467090491940ad88c202b29b7c18d24494db622e8859836e20342cc471590f6156a387c71510b21c3a9b5c2410bd54da611f936791320ffa489c8df12910b861ff82e11226251a9b2c89b07fd4d8e01d826aa467494c91981dca6c326dc48d535d91364d741ff535f832a05841c4535da43a17aa9adc0d509514d6606a932ea6af18dc349535593c21c4a9a9d30108454d464a589e6a69f22cc4a7534d84b21394300534b807649129a4d3410bd94d1e02e808aa68b06843f984ed0b094d0e2f59341936e279299fc6ff05ed4cf637682e69fef3fdc96748f391ba23ca99dc98712a94ce63f98584a66f08bc0cb533590464cce4f589b0a663494c997d1af020d103e1f7840ea65b031c101532b8b921802994c95711f14c9e0229244a64b42b4835909d12123efa991c9c1135d017602d805d04714bd645f88f8a5d3094c91251b189a646c492952a78436271294bc1050e2223844f3528f8c664c0a946c6f30e494a2e06a8106a4d3) (q (ReplayFast.packedGroup 6 0x4b8aafec61d0631284616d8a10abf7187c285555faabe2562afcc5db0bba2cc46a785a31aa557de2ee85e12beb02ac35c8466a54f21142e745418e8e0c6a253c0310246105c28e88bd24f512962a0853f094e129495355f3803a032aaf8d1e501b725544a640d781ae036c45955ef844a08b4af6d5b52a16080aaf5c64524d957a61c983dcabcf177c2ee95baabcb177c2ee85e10886111430d801d08cd578e1c983daabc3005422255df82924bf697e876aa7d303749f455dd8db613a2aedd5d10bd5576636d8726abaf15ac4cbc99712a1285e0d08a16abab2264373824309a24d5420055d3912e134c92995d1a6821c4a49cc7fb1272519aae7c89907f54d569aa8946ab9b091c44d87f30b420f0ca6995cba77a2082ae4c05100f5571e096850aab8b190492655c38bbe1774ade55c18a6614746f18dd92b7f1d1495f55bd825a1412addc41f249556e63209362ab6f0c840a455b58c824f82ad9c0610889501644688268b9722842e59404ab63168459453bf911e1fcc9df55338c6254ca9e2c4e3278956be12995ad870a4892ad5c5d30b561d6c50992d90f7156a645287e88fd7227c3f555a786f60d52ad2d4350ced568e31695a18f660a7433c559fa9324ac2acec7df0d25566e32d9588ab33183c27c559790f61c92acad1fd2a59564e3d58568ab2320042c9558f831605e411c558b8126562aac6c64d00a610daac5c69f08ad25be326896ea5231a8416d9290ab130d0c14a55878c9e51baac2c64d0cf1560e8de88b6ab030d0c18c549f8f3a527a8e2c0930d3e471422b547d87ae51f2abfc58925890ade0c882b7032555f644a83fd2aca1ee2abdd3d511862502abcc7d724d555de31b87450fa61de2a04c23f281155d6092873f09f155ce42095718c7a1deaab7c121028555b60078308aad71a8436655698fae1de2ab3c7d70eed55964a589faaac7273c4ab842292470c2449188faaac32254200555f91d60522aaec12d2311556e1f883f307de306460d83af15d155661f98c1e918b23144ac55578cb254aaa97c60d060d2766a9789d90d9955561f883f3062e185c9368dc2aa9b193c994554383760512a99c42923da1b22a97c95723d154361f883f32a19476e02880749ea70fc41f994629dcf1eb43b44ec38a3a10a2508c6a1142139ae049857d08b125be029896e9ca7193438486769c334aac33b496f893e10da004ce192aaa394caa18e53001200bc7618e1880135534a9786bd1ea63864a998883046a21c4111896f001211e423a846f0c023b9c2638725023253224b7cf531d25002670c95331ce239aca978e53001239e42408e648013127c004896f23b55536aaa8e18aa5f394ca978e192aaa550e6c6802b1b8554be70c94e7005e3b0aa73ce65091a3a62729ce532a2e3992982c64d0ced24364b7845691ab243446a95089ca73864aaa8d8d1c320fcc1fa93051c3254cc7358e1908423d4c7299546a60b0a649824f578e8a4ac27a9c3f31c320fd415489149df31f4c3464edb854200bca9e4ec3aaaa3632756c3f107e60fd4167952f0599394eaab8ef90c623d4c7618ead2a26394a761c3f307ea0a949824eadaaae3be43188f530c663d5c1f883ef1d86550c756954d29ce3b6aaabc62d1cc9553618f954caaab0a9ca6b55538c7a21043b955518b12140a7fdc5331ff5553e3d68c4caa9b0fc41c68c28aa97187c3ba55498e8a4ae2aa3c0532a8b54f421354ef87e60fbca77554387e20fcc1fa8317062a187400f8296aa83024405c553f8d7202ac16a553d92b2233c03d553b8d4223f2a9cc6a708ad247e09083292a464bf448f55238c560ca4a91553789ee25864c38960aa6b176406e821aaa471cdca91553387e60fd4a98c66500d60a5aa97c61b003a0a5aa03d40703b510ce3268432aa5b1c24364552b8a8e54a60308448aa4f02643538458aa4b024c05e55238f5614ac3b455218e8a1dcaa8fc3f107e604dc3a8831caa3b011c98f551b923a2832a8cc72d090e1c9aa83c3f107ea541aa8bc0492395545602491b4aa270fc41fa93c8aa23052497e8768aa1f08c4111818eaa1b1d1c18b550b8c8249b2618c3af1861542604880bc95eb011c9e34aed8462088c0c84aeb95da2bac1d88af4aa0f027c16655058c9a540e0298438aa03193494c54ff8a8e4ae2a7ec54729f7196422454f98e7e049427b43df901e06ec1ef54f787e20fcca7ac317062a53ce30b94f1803209aaa77d4df071153b602391b4a9d7190c21654e98e6e1da2a73c84307b953965ac83611869538e31c842ca9c31d1496254df90e221fca6ec7e3030a1f82a6dc03b29b3191413554d787e60fd402f828ea9ab1ba438854d3878627f2a68c3e90fea2702a67d4cf18660ec461454cf876e0f0c64954cd91324e6e121939aa997252c50654c9a992532c67684d1154d532e26984cd153d53265548cef099e344aa63c61d088e5316280855c952f091c1228a96a987229434587268e971d3c3a548238fea208aa60c25502c617fc435855aa97f089c2cd54bd81ba4fbaa5dc163032152e6435887b0e4d52de052809b092952d6063824b040d52ce1298406a9630144017807b248e1092a57c1b7101a165aa2dc88d28b552b645387e4a957037c0708026a95309549bdc8a126f5244e4898400a94f067c3fa838ea89f096ca2754a5911a16842f55405849e) (ReplayFast.packedGroup 6 0x4474e957310221f6c32595f727ca390c72b4e458d7e19ca721c6290066109c4a889cb008a57dc3d5846b1c921c2433e8cb585320992325ce971d3a18a401980112ae620443ed842712a627544ac88d7129e47442088e3d0abe167443785d110fa177412f809105b61a849f29601252202e48e495090d9223f43f083e9071632d40cf83bd047a1c14383864b03b623dc5064e3dab8618a4afb860f0e6238f40198427129e474472187350e7e4f947598e5702564a441c5831a9c8718a4019842712a62754afb8e4b05b654b42358f2a8fb7570cafb87db1c7a390c7288e4a9c8757dc39a93e51ca2395a71ed5c310ee08b477787350e7e3c047548e09074a58923edd5c30c5257dc3ed8da99c8658e4777825f05b61a8420b959508d63baa3edc6292bee00cc7288e4d1b521e840c18185084e362471e89590f5a0a844678e57240e01ec32287791c8a012c3ed4e51806618a421386a105b602440198f4a9b5318a46d493e51cad38fea1a92989b53570c72584110bb6177428d927b12aa27743b2880f102e173c0fe8e3e902355cc74b86292bee20446d48e511c861044ae18e4b0a2a49ec4aa895113ba272c7a187351e713d0eafb8e971cae4c6c14c95012bca391279cc8150ec93c361c589089b5355cc7348e972ae6570c6d48f430c523c3479c873127ca3cfc28a873f12123acc1c596229e873a5c327864d27ca58d279cc03308221a8416d825f137e23f48fd88d3129e54242d8927a9e1b4f947a84da98d42097c3148da90822582c7868f390a361cd4994927a9b531a8416d825f0c523bbcb1c8f431ded2046ab98e970c5257dc6d495c327ca20447218eef2c723bdc780825f05b61a847a1c417102a1cd48fd4811abee11344088e570f5a061471e481180660b6c7a196090d420b6c04880330c52176c2e885dd0bc24724b008427102620443c0894f12b2254c8e888d713aa4a4416195092a8254b436483e90b5216bc06987051a664ee49f75609ac123d427a1c2db0066570cb058f390e6a58026d4d5f71d2e36a43d58e4d1de63d0cb05c4110a5a28448f6927aac131a843d0862923925804407873124e15806350825f0c521044213894f12a623f44ea866b0d9157fe4ac88d72a81475e5f785a317d1004600891d7006639a2008c0111d3a5376ada8deaa54f22fc05e40119bd600446d4c045253a3a92008c0111bd636a473a8e970c524a9ca6e9573808e472aa6ece970c52109c73452a78d3e024c7a5c5db0bba25644a988d71e9536a63aa8deb0022220411b82dd05b6398c71d804503fa054c13682650046185416882f900e60a9c6d451bbac4e25427a5c9d5017a1b340dd8e0d901e173a704c1fd0bb617749534da99bd608cc11295ff032d35de59780b515792cee35782d28f531d1cab94583848e226c200921d206910de3098442802302bc74b8225045a58c46d48e0d1bfa080c00884371c11113e028829f00f510de70a8e0d1bea02bc112822d0406157c21b8e151c1a37d429691ba886f37e4296862b006610a44aa89dd129e09e420a8d770bbe17442ee857d0b06381420f924b1bda098439b8b3b0f461ea447e86a3089e27144c98f4b0a86151402b84369e97176c2ef85e11a5a168c5904df98bbe1784327864d1bca37c69798df896771cdc2ed82250eca203c40a88190b4216a47098df116764de41c183e49c1338547068df50a5a3a5c43785db10fa177470487e10f563d267a48d4c802338540088e969e9335442d18b2e9e372c6c2d18d14802318ac75d8e050afa1cd428b8f1b1e9237e432680109e93177c2f084430c920046008847f0d3e384a78dc0af046e08942ee8e011e3637e4b008d8502263d2278dc5dd0bc2127c6754ebb8bbe1774b044da9ac623a3cb148ebb1b5257fcae1886f10fa17743f08f1b1e9615f42868d4c9e9721dc43785db0bba3cfc2918d4d1aa216842f28d591e5611fc4244f1b8bba3cd42be8d0e9b533a3cb1896291d76570c78d8da89e9303f45524da98bb6177c2ee8da91e963cfc28696369b5302bc74b887710de17743d58f350a2e15f46d4847f1092582c7a44f1f9e3e1eb43d58ec09e3f3d2c3d98ec89e371e849714ebb9d2e3ca4a6e8f1b0f5a1eac75d81851e3d5376437887d29b93c6e79495c31e36145c67e443189e210c445953af899e035412293af020d46ee2ee8cf6802315f420a8e6b12da46ec4c388f9002213e2b1cc5df0bc2193c3268e2325e63b82b1bc57d1a9215946a056358bbe178471b92f31e25571e2ef85dd2b8d57fe437887d2bfd58ce31f91b49e1b177c2f0864f0c9a38bc9798f0cac634f946f5562f8a2a39a2b16d5bf1d0558ae35786deac5302bcb06d5b509313cb62ed8cf89b5315f411b85db044a17742f08d211a9236a42f2849f099e3c24b068ab89b53176c2ee8d490bbe350474b886f10fa1784796853d0aca3c146a692f32c021fa47138da9070e0a7c5c456058c8610b4b025627939619cab12c7472c4704ac18d562185624d8ab0fc6452c3b00ec136561b85b6542445f842a938727d44e1561980b2194c21b56178a0a4afc00f87db8c3a1f6ab0ac8bb12d6562ab09d2d90f79584616d9508ac1f259c215560dac02044ab05c8151a9d582628292bf0032185c8da5607885a2bd4b02d2c92c071f5c97156018bbe1784ad951f1a3e22552affc1850fc6)))) (q (q (ReplayFast.packedGroup 6 0x419c04b84a51c6e19a477b842912a2272c06b8e2900ae38ac2ef85dd2a0213d46a384ef1a9913d6119887d0fae387c1aa835d18f1025e57984a31c4618b479e809720cd072ea728c1e812f2bcc2518e230cd23bdc31684291e7a256447585db0bba05140dd80970396173c71741cb901e2bcc2518e230cd23bdc3168429129e129471b895313aa025c71781cb108a21047128e211c6a0f2c0934097894a025c71b44a595e6386c2518e230cd23bdc316842912a627544aa89dd12b2233c4a7898101ae38a479e80571c561cd427c9067065e0cc427a8e1f1c42203c25287651c4a15f4717818d108e361c71a92070d3e19c436344f581ae38a42518e230c5a1cd457986691dee10a44a789811e7a13e44ac88eb0bb617742528e250afa38bcaa185ce894b2bcc70d84a31c4619a477b862d0852253c2098df10bba1784afb8e1704be204447e8e350d3219044e241cb9c36104c6f895f708ee385c4088e34812f2bcc70d84a31c4619a477b862d0852254c4ea895911ae23ac4a78981116a035c7148f3d1af6174439c86731c4a15f427a84f90c1e1cf422c8453012e127c71384871c6a05140e584a50e0e204c363467395e6035c71484a30cd2388c77b862d0852253c45a898112b2235c39c895313aa25444e58df108de11ec5248e271c6a1a6430a861f0e121b1c339880f0f421dd239cc59d1e7a17742f08dbd03a21ce431e87b11c4a1ab44e2c4670fef005c13647b18afa566473547399b7a38d424c95f72c22385a251c13b00ae38acb0280571c5621bc2ed85df10fa19a42bc8e6f0fc5035e57980571c5619a475d8e230c5a3bdc75d8e230bbe177420f924b1c3a176c2bc95bf257e1e8471b873106524c0a02bce1b04660894334855f00ae388c06b813b1b9e064206bc5df0bc200446f58dbd2b8611d47148e250a7a33a424f84811c4d015e33487db0cd23bdc3168e1b1af6104c6f885db0bbe17442f08af30852253c4ac895504f2260447589dd133637e479e8ef31c5214f427b84f5146a33a468184390e721fdc06b8057028a4a4c3d881a10482086c46189c5135e128c2f54ef38bbe177420f924b2b7e3bca79ec5df0bba048c0908e292b7638726fcc6691dee386c3168af308522564475894f04f237c42ed85df0bba37e46808d030872168c00681449bf319a477b8e1b0c5a2bcc214895513ba14f46fc8e289e4f07440a24ef7806a1f6a6fcc5df0bba107c92595c32b7e38746fc8dea9de738746fcd5231c6d373e01e8af30abe21bc43e8669278e1f8467e8e370f5638aa579d51715e6373c09d85df0bba37e477b853325a23bcc71b4ef78bbe17747118eef1de70a9428294f3257d37f630b826a9bf304ec11985df10fa17746fe8e231bf23bba6fec13b0466177c43e85dd0a664b4471b8df9883e492c95f92c906a618746fc4dcf95e656fc7148dcf1c9a37f26e7c645054a099a579d517027621bc112822d0cd2147428c851f0a26388c7808ef71de619147268dfd0fae0a9478f877724d609ac30e874710823b3400a804105263aa41928dcf04024c1c62681cf159e19c45794f1f8c8a55a2789c5250a323cd26d8cdb11e2300b49034f0981fa02da782c5df0bba585a737c38724c9386e2ef85e11cde4bcc70d4eff846608940c84ee587ae2132763c12b02a53946197954e8ed3147c3b44e4d854e536a725c01f063137c632686491be1384e0378dfc9c03254c4ea86c69bfb04ec9644df9854e4b026f8ce6f0bbe17842214ded813e0b424b2c8cf12c9379669085ab1a69293e1a18316949317742f080a108cd1f6e7258041253a285c70a8a17149e3a5c3158df91c961f6c440886f08f2122c24784851bfa37d470987251c02105434f8709149226f46f696269493177c2f0825d1492379424f8df09bdb26fc47c89d512ae1b1c3ad8422949f177c2ee87350e6e3814add8dec942f392c3ed848f1d2e1f6c7258f051ca2570c020886f10fa121452793e50fc6285c7268ec71e7a3d643d6851b084625444e58cb52531285e72587db090a3944440886f0e4a07ec43e87e325c621bc43e87e30fb616740088e971e3e176c2ee8d191636345468787070e12285a726c88110de1c9474b85df0bc2192432692e308863932527c88110de1214392848b08f23a5c78295c310fa3bfcb1c8eb71dde3b947758709082e1a7c9f287e31e021eb439a8a4f11fa27243394f058c5218b42458efe9ca31f6c72581fb0082054c24280230302511411b8225023139367828f111e263c2438487ab1a31392e0088dc69c9309e49054e43848a46c2408c25f0c5254ea3edc01110ee21bc3ed8811109219149368dc6902337ac3ed80111022371c721886f03f249bc90683e49c873a74731881b1d1d38f6095939f27c136a618c83a6902337ac3ed8011102135b6af38e82902321bc0228e970bb621f42ee929d10221f8c7478ea51cbe1eb46b98d6d0b3e3562408c045253a01cc9f082650c4e185430b86470532571c7478ea51b52204474e8e691c363a0c208852d084609743278735129e254447e89cb0d8219da6d4c23711020be46e38e9d1cd2386c74181f90186104432787351cc60b4495a8e3a95c73c9c2be8f3c9023176c2ee91d715c51f6e008950b1b8d0046a6e80111bd5192e2d485af1a91004674b8e9d0c520044afb95731022570c71e8da91d2e) (q (ReplayFast.packedGroup 6 0x27d44f5875d2d15268e1e189a2ad3b06b42e18598ad3717149bb49398baa24e2b4cc8930bd95a5e36c969589c61ca2b49c023003e03c2b48c16d06ad179e2d685e6a80b50b4a02568f82b21512b22d6450df124e61f58938a5d74bac2f5568d86f21f8aac1c0932b055a2e40f885d0f715a2644685ab0bd15a1e2dd85faad0b232445b5683802a111ab40c5990b2606c4958567f877e4f7ab3ec8970bd959eeb2482388e17225c38585ecacf30f044d1443b8ca610eab3bc1b7035e1422b3ac16d06a959ce2b887e8aac708fc1e489fc933f267c4a1420da932142208bc25909ca045a0f0c1a1288e51a20efc1df041a0782477c88d11dd4a6622380eb05e531a6ab1929898af315c54284cf18d12a26544835f14f559c60ff83e4acdf0b241ee5655813a5952b36c1ff092159ae5c383d312c559a691a8356accf06a40d983e2accb0ac493456638b822122b30c1b7074d597e0358292acbb014403c564581ce5912b2dc78724955926114964905e55966034854f089123c649488f0ac8321d44369640abe70054af95657918a4c3ab2ac1e90195594e1c083850d2959460c681750ab54f7e12393deac9f12cc0358446ac9b15cca2e564b929e09e421c5649872e029c37c5647872e0b4ab22c09f05e5590e1ea831aac83171c424563f845e04424d1d035243a268a9efc89b27be268ab1ec03b01120992b1dc257244958e63279436ac6f17bc2745635973e2f843ae8bdeac63008c0655613ac2617b205fc27f298902ee05f8003017501e60178078a48f01844ad407980f2491c4fb5629890a0442385c9b513c21c2ab13c75d06d244a2b0bc7630ebe2fc2b08c21d04520442b04c24b0401581e0178959119e01fab02c061088d580639b95e582420c22ae3d5a5084d56be2598e34ab57231421355a78d3e4722ad1c04504c9567e00a8264ab33092c088473982421ce21a1c3431c965622acac9f10f71561e17682ceaad3185c30983432b12007c18e54378c5a50daaa7c62d20cd47ceadf959e921f0b6c48746b18d6247ca8e9c62323a5472631891c89dcf18ac7734e29848638a24e1c59f13853ce63178f389d8700d476151db8536476aa6bc033084d492e444924aa93b1684a4e434b80ce0d2aa01c4d128054e76121939c91df0edc47752c3a9ae4b0aaa1c527281d54ee31884229cd719547354e25826638926c3c2451b0d4c3e316930e8fd70fc43f555358c9e568aa96c0330851049e3188126a9eb0fb4a9a518d81d646329d2c24527494d162d393449427174c50942c385b60b0aa79c8ad244938ae0b48e2aa9cb0f149b454dd853e561aa62c1612b4d53063ca94c4a94f15cca605421877a529a9eac23f27a94f4e1279420a76f09049e953718b824dc29d9c255276d49ee2e193b2a34f104493d4a038822280a4d1c89b1345373e26d8dce942f04ec50b4e318bba469a02bc0571c61531e1ee83e503560e9aa30c62d13ed0b0e04886a1058550a62948428a81f18cc21453ef8df20b329e3c04503fa054a9dcc0f902a54d2e23080e909854c0e3ce9460a56b195432b8884a497159cad551d78f0e0cfa8d8c63b05713d4604f809b05ed12ae2f5897509553d2e6858aa5099e33aa7a1c1ad0b2d3bde4028ef69e7b01a42224f27844e087c1014ef7835a13f42e185969de7007c0b394c69cdf1ac42334e6b8d5218d43124e538b86142271ac65d088d05ae441887b0bbe05ac2ad8e2f80ca08e2715c28506a938a61fc92390ca1389e15a934a9c4b08b41158e238e960c6a710c5e101ca08e270ec41b0cca48aa70bc9a91309358e2e985d71ac50cd617f83349c27542c3944df98dee18926e7c5bb08ba36f6a268601043a08842cc8db190ea24126c3c0d309a651cc9294d7b8482226ca144a0f9136283a6bac6c511161c426a6c0d509a21b9c2554d4784b622bc2ff4b87813e0b4a51ac86d10ea212250ec89d0fc1281645495ae938b093420549c38ac22814a0785e691730f54a7a48139376252c90d47f9854a4de239cc737060d043e33487db00ae393409d810f1dfd19ce3a38774821f043c73484f58c86581a251d4ed1bd5043e087962d09ea128c33982a10c5a015c33487db15e600d409187388ce7128c27a962d021e18b402b86690fb62bcc01a81230ce61ce6214895911d639346cd8d8106561ce2339c02f1c3618b457986728947128cb16810f1c3618b402b8df10cd21f6c7268af3006a048c214895912a223ac46789cb240e19e46c087a124d63c9c6d844a389ea128c02b44f589ea1cf614c941c89eb043c70d862d00ae19a427a87db1c9a2bcc01a8d810ce722e421444f580ae13d43398e4d1b291ce60e7814a8ce719a4709801089eb386c6f8862d0cd200440188af3085225444e586790cee2564467894f2c5a048c2af875500ae104c72682a5240e35d427a88910bbe17442f08b85170e1b9c29f89c3293513d64c0873d09f21fe450e88fc821f043c70d862d00ae19a43ed8af3006a10a44ac88cf00821914726826b2a160a649038db4894b1914252410f80ae043c3228041094b0a94135410f80ae043c72f84a3854239346c8410f9c3618b402b86690fb601045798035085225644a888cf1396394c73e92071b22017c0878097854e022a02bc6690fb6129471b80970e62015c3d080d78c8a1de202bcf3d0946388c3168af31c36) (ReplayFast.packedGroup 6 0x5e7e32e8624af3b1b1c8f68422abff00ccaff8426af375d643d787b3221d5dc6bcc85672ee1195632a86390d215e6667c8cfd0aca33d2bcbd77f2ef7149c2949016920f241c4a252cf80c238d2667cccf160e168c666517d80be3e824d4c9a912a53926724894ea07f45f428e903ea4ab5dec92a92ceaf2b19041345793af26405c2969004af2714c429790d2af23038c08842918cbe0a429a1c89726861c42bc7cb6d17020d8c5b056b79ef642ac14f90469eef5adc5e74f6f9776283c5e64f639eee0a747b74f5b9ec60a747ad4b45968a2d341b18b40a5530b0c83e4c99ac7e4aa2570cae119315d6eb1f819097272db45a383c515ad2dc6bad936696cb2dc45b2836317255e369a48cc2aeb74d44bad5539813254e2bc5c121269d5e268d492e6a03b406c810851b20395e1e1b6836517515e16091851d20cd3e8e24588489f43197c1494f6da22214cc80a4f6b9ed614cc28e913a9ed744cc28f912c9ed33e847b48f6b0a363db27d0cfa10a6614747d44fa19f46147c7d057838e123e3abc0d1050a66403abbfd0d3219614ac802577d929e22d422c577ba59e147c29990c8aef31cd43b5577799f6339c2668cf8aeeb19c43dd51019f12440414f9052aee7195431a8690aee3158c681576f8af2058c2ae5763875e5d8aaedc8972bb55db65c08b770ace2df2bb5c2ed2ca15da68d48196ac0f581c4fb506580a601448325767806a14cc947573f80a6014482651858ea25cfa0ccc4df0331326664c8b0a99275d945828bbb0772324a836d06d05b642fa83dc2d7230a41ea9aac89926aa4da24bac9752979326664c83b917815d96bb283c5075e2ecabb2cadd075a2bf2bb1c19f28115b5eb6b818e8f7722543dd8400aec35264282420d91062204106575f91321002baecfd10f5a3f52badc8990e21495692a900caeb3429c88087ad22094d2644b9348ae47091c44d85ed243a4d92570d72316020eb4570575788ba130abaac8990e1a5d4e9a89366ae470f141d78bb8adbf0e84b6f92b68a871e142a145858fe606842d48584941b132c394492f8fea24ba49ec2b103250b5644188810d660b54b9180a3047124be1f4878706be0bfc506892f127a475e8eb975184260e3aa2dc75b0ace16aca2d574f899e32eaab2c5c709c6126a3ddd5650f755d3602c827aae970ed41db8b0c8b7f16fc9bb4c9b87860edc64d572d912a5cb2ba4c3cf196d5c46b7297110ef1534e3ae888904860da4a69949baaca526aba3c573032531d661f835f18e95d1612385ecae8727ac40e5741890a213ab09c8930f0a1594b09573f826e1422b9ec5bd10915ceea54877695132a3c5448a9c951f2a3c1b4836314ed2a3e5478c4cae735c242ae572782c25c9a21dc05908755cde4488cd0ae6b5aa468d573384aa2572b89c7172e255cc6912821f06a95cbe06e82e8ae5b2224670542d8b5e50b2b95c2b1054e0d52155c35305560d5ab91c0a72e455ca63bc884899bb224c44a8cdc80db0384036572780ce5c12b92cc4f1892168462356d58bae5b52b91c6b305a95c862d185ad19ed33662d38cd8ae3f18dcb63571d80460c6ab8dc65d088558fe10f963eae23184cb88571987560f041e18b02adbb087cb6e571786d231fab8accbf198e158c65e46238256188ab89c6352d8d5c4630a87008c47188ca5556278786589a311c62306315c164418875110221b4b82570f8d621262938c74724e15c3644188812cf7027404d8238a3eb220c44082ed05de59ea478c883110223c4b5391f4ae17005400b80f0ae13019422356518d660b42a2bc2ff28ad5816b029650ae0f029c11c5705a57a0a5ab81c4cb29515c0600a826ca8570874a1556ff8db65902b7ec1a104354c8e99185ecadf7489410f835291e31acc1674335833e1d7c0a0833511e2075ab7cc04112c55bde43a886d1096123c42656f5878251eab79c9771291593e32e964eade3195434856efa7c2063ab41c08902c20dec954416b84aa1bc4379886d10f615ccb2685ff2d0605aab76c23f07820ff2b6bd6d703295bae12284cf0bd9268e2d589a2acf30da4b3c56e9891e1ca2b73d61d05715b9630e861f0e015b862e696e0adc748f4134803b02295b8636d8a3482d30d4c1a8816905255b7e0d982d0adbb08bc08c54cb8f0a532ab6dc3c117755b6636d8848a72316c49c856a991125aa2b6bc1630af15b563c294d0ad530904b5456d3ac22080ab68c19f076a4982b67c6a90dbd5b363598decad974b643dd56a9879e16bc3ae96a90bd15b265008820a66b50841de819f26695b1e32a868c9bf31bec6fc56c591121d6c3dc56c38b8e2132b60c76f10915afeb26960527655af6140806cad77107c20d8554ad73107c3a88624a8930dd4a2489e384fe278ab5bcbcd099a2f1242bc86d10f6058c2ba87e10e8a15623dfc7450ef11eee3df88570f7505aeb028443088e52ec00f816b03ce054ab5ac1ad04055ace3ad8820ad6304ac9e356a58db25a92b56c0f1047129461208a5093e717042cc492785fe1e1c1998927124a084cb56492786662494493893713e60e3c42a87b6ad5f1d8c0a08534ad5b24ac8eb56ab8ebe1d745c856a9936626c44fa89eb0f72217494f56a781460b42b52c4e70e515a8e68e8cff0ebe313a9c8c8212722076ab50c76318995a7e3ae875b16b12fee3ae875b17f550b6a168822ad17))) (q (ReplayFast.packedGroup 6 0x6a40d68e6f034e3c9c0c782292f8a0bcc15287f924ca1262be2ca1b049e17242df8f2723ea082250dc24f0b9216fc10181a9035608a417b8a1b2e534a8416986150d5e4fb250dc5c90b7e3c9c12781a7031e080c0d581a904520be417b80152e5249e42bb8b8f14355ca6457920d06ee0b4c30d8294adab136ca494b8f8b92228416986150c3e1b545c6c7ff2e51286e12785c90b7e279e10181ab07ba08220d3c3f5049e176c0d3816f13ce06a4073823893cf093c2e481a7030617fc43685cb02a2053c2df93c50c42009c978805f05f1069e2df85c9278a093c1018229022e5f1499585ff09b615dc2b9818d244a069a20ccc4d171e1d8c5ca41a7835a069c28281a9035608a410496492daa017c17b8e6f13ce106424c803d004d279e370805f0996082423f80970d7a0ea404383dd108649545c697c913ce33441b68d5493cf286c38889e7129632f41b68c9b15792e365b78a5b2c822e32be2c5bf049e17241018229035206ac43682f72dab4a8416986af0c2a10b424c56bd989629f42688c40ac83090c5b854cba5a62124b208667245551e604196bc8833107420c849899471854a3c4a1f9a3233ec6828563143d3026b8a836907f62504a658ce91546328c60485d90dda53443d295d51a09532e2eb87850ac6339c6508c070dda5342523c24f0b9217f427284db0bfe21c4434886b23ba593493f970900ca18740788463258928de1bd919a94670edc1e18c94944b1ddc52394cf144a28dca658a329937090c1ff4c0ba99e2fe46058c29188a1ba4b6a894097f715cc2bb855f049e4f4c1038209034e0614282877717f634746278c9b2eff33241d58ca89937332467f83690ebe44a25fdc77717f6313464d8d0f19fa532e3b1977e97f722243bb8bfb143e533c1f686e92f8a311c6228c0b0baa1fcca6557c5ac4e1d7465e8cc12eff16948ab4c0b986629f4121936697f730446038bfb1812302c2d284ed22f5546e2ec83ed0dda546c1734621883a106431086190dbe1262b9bc913020959160b0818e951f136c2624a1f998a34145548c4b29a6346a3ddc2430f7516fe2df8a1f03f22a3c2bb85c92e6e5914bbf87632f2f1d7467e577fa216430440d95b522215916b9b8a8f143e07e4b2297c5274216fc2bb8bd3199233fc68e83bf0ebe4302b9bca8f143e07e4b2285bf0aee313c2e497372216430440d950b22215cde626875b188559162e4824f26f6121c0124a1f81922a3c8e58a1eaa9718743bc503f8c6e1a3430e9424951f4f945478481207d2a3e2df8577151d528e31e954b0dbd4e0e3a28502a5b7431c876852f201540feaf58a1e9a8b18743464a8fa6fa1dda50fc0c7143e2a842df97c527424f1450f903f09964df42b985770abe32f45478d551a8a355ca698c5e951f16fcbe293a1197a090c1f385c9049e132c300888726fa15cc2bb80c3019213446738cfd178e33d45198cff1b9e46a42eb8785078e33dc54783ff0fe6301c4a086e9138140febe293a10b7e15dc06380c3019202bc2e493c5049e176cbc98c43154232f45e38a33143646a41df939b273a033481f8c069437286c44c88951aa9286eb9b8a1aa07f0fd4a4b82392c8a0a0496d4a8f849e176c26d80ef292e515250fc5c92f25286ebc98cd2927b40fc8b945bfaf8a030c06485c9278a093c2ed8d470bfe17f42e5886910e2229c26584db08de16fc50d841b2352287c03093bb127928aebcb97812efd287e20d80c3019246a4be68a8f00ca4eea50dc86b28ba21c444380c7018603240578a1f143628ac8fbd1f7173a2eec1e18bd2a3ef2a7c61983c7189d2a7e1df83cd199128ae515976906b20dec54f94a29437031c06180c9019a2a3c50d91a8951f030c8fb8190943f21aca2e8871110e031c06180c9143d28b69c181089437286c06a8a2c943f020c05797d1019a08a407880bf29462a3c1d48205029e4eec50f83c7148d2a3e9cd8a8f153d528e6638cbb177632fc6628cc9198231b42ec86e70f0a1fcc1f594a31ae92a7e9cd8aa9153e2ab453186c514831b9c9cb4a2b943628aca668a40afa302bcbe883a903d208e48d48a1b145a28ac52080d529995f46be8822703c624f2be8d1eb0409287e50f8026af9f1874b8457cda9763cf40c85793af264334885853320215f2e29790c8af93339c67e8aa119f632f45bb86712ba95f1e309861b0dbd5f160648264af87022c02d8061098d5f0626894ccaf7f110cbdec44900ca2412bddc06101155dd61b69774af73433487b851d2021078611e83d1016a0782bdbc6ab0dbd5d464a28941125a24dcba8833eaf6b21d44348726acd305b498191e7298259a28c8d19121695ece342867f24555ec60b08356af5f043c74b57ad84aa15dc453895ca72f22649cb83faaf571a2c0a6c8a50e59051e0a68005028d5ea61c28778af4f196434851f7818e47da88bc1230242445abd2c1d103aa400abcfc41b2f3d5e8e56a8b73077a2da2584c5ad0b3e2c22bd0cd1719860f2458b5429805a50a2bccc62d29ad476e01691daae5b18c4a6b434b825e0d2ab4dc8932e5933764488cdcab0f1accac34ef38f2a3bcaaa1c02f2a8559d6400969aacbf1e74b3a54c18cca597a0b3c167298152061eb94808863104c218492384c2248abb8d7992ee234542b08d06af1f5e3cbd0836506da31b2bd0cc7f06c2331abb9c7172ee5) (q (ReplayFast.packedGroup 6 0x601e6eb8db91ba253fc6ed5805affa3a32c01c63b1d2955fe293852d1e823cccabf8f1caffb17542e997fca677146c214933b09e560067a78de108f23c92279c5d50bae1cd4279560d8bb2174c26b960d08455ffe0c18df29c2f17542eb87350a2e5ffc70b84f2afff17542e988150a2e16cabfcc5d50bae146c39a97f908555ff640a85b2aff714cc0c18df6aff34cec27957f793022652bfac09b01422412bf9c5d90baa1a7c22944338bb2175c21957f181261152bf7c1d10b695fb622a97eb916a269a0d1c12d004d02568e88095058a068c45957e98f6619f2bf3c8a308115f9600f828506295f8e34f84589db7014476d57e1a372389c31d93e105660652befc57500fd5f7644b85eaa6c74d8c309938aafb7134c2688c54812f00ec02f8096afb31dbc3b88df8afaf0fcc3c98884afa301acbe857d58d0a19fc31257d391561bcc3008221098d462e8c58296afa3199422357978eba2f42bbfc7990ab551ae1cc946aae531d2c18b56a3ad465a84bcb8c42ad431d6cb5056ab8e9a1d24442566f8f2a22143a6855cacd30acc8dc56338cb60a5226cc4d92c1b25fc4a954cb89c61cb2a56c7430e822212a4dc7d524d551f61218895293610029f6c23d07a202d40ee53d38c8a1dea9d8c803074d20763f985a510394cf61219209878e0ffa89ec8a5241144de1d18139101a201c2814ec181ba4cf275fcec11d7e08e2897c6350d19291e3c7878d0c491c4637384d10e21244e1218912948344dc89e851b225d287e0b082550f26417c1bf81932c4a52b2497c37f2305244e48981068b971e4c05f430186020cfa2dfc4e10de622ac396424f912e093a220c89d1091093e12284d30bd9069e423820280ff1e442ad407d80fe000403e41178c6626b439b92fc8043172412785db0b7e5f340d380210882058c2b994a7148e525c6a385ff0bfa172c20d822b035a06a4443886b09b6156408b8a1f06f629048cc815129c24b1430b91b5125e2e3491d8c4d0ec6347291dc75f0eb6313a5c6d10522161484869492f988633fc6738c0719fa328463c94cf0bb21bb44974a4188360184043923a943f4ecc04394ca822f093c2e484410ae617fc4358d470bb600840b19497294e16fc08b81a72f9a59a41c493b303260544bdd46218d5a119a220c4410b7e008412785c9278a176c310937b0b96228492c84cb143e082479383a9171a1af423f86dd108609b401d818f06b25e4c67d8ce7148232f28e5c4432e36328e330888498134ad43464b8d8b9216fc2ed824f2f9a008422086210b96228450f8203035206b45c6846717f52e3630a861f17192fee9d880490931287e0b98a1f047221e49f295b51091287e0f293e52b6a0092310c441004216fc2e4824f0bb6328c5fd862127da17d41ee93d3040e08240d4815128f918862e485bf00424f143108c09049e46640a88265146e053c9f086170632110430a95b517f621a46518117034e5f348e584992562287c7a181ab08ce02ac1d34c098076302413294cb81064feaa3ed34d08ce185435691b509352fee65193c50b9216fc0108117034e093c2ed85ff27da0f745fd53ed8356525c0b98202994711042df824f0b9222bc906919d040606b40d4826726f249946514419ad5610629bec0fd1fa9302e15892649813093c2ed820323d6060c43885fe943f17fc4438a1f1812302c931d4cf2efd466693c8202888316fc010824f0b925f342ed8dcf24c6136ca27860126fa17f4435886d2332131c482943d08be4fb400a801f02be01842208505292e1ddc1ee8209030a0d54a3187530c4a46c413253ed89b600842e4824f0c0221b44828461233216fc9dd8203035608249be944f07b9008612785c90b7e08a410181510042136c07480ed269a10749dd4a478b7e17241278203034e15cc52340218b9216fc114824f04060084052960d049e17242df8229040605448e5534d892e58cc2494c09943e3024605934d1a3a1d8c67e534d8ebe1d7467f4c0b989a302c6274c098eee441488590d30a4233fc67e8c091885465e8548a1ba15a205485740219436172412785bf0452080c8ce9197034e0f749a680f100ca00828cecd47030a103a010c063045200842e48a1b049e16fc101919707ba4674ada824f0b9216fc10181512763126432393eca33b2284127937b0b92529c2df82032f9a4f14236919d08ce186c30a861f0d1a1de4a65519d9c622004aa488489437286c12785c90b7e08a410193c528fa18845c7919d08ce52bc40683a72776141c03294a6a33b17242df824f0452080c0a891cb0b92093c2df82292c1a080a5c7c61527c1286e12785c90b7e08a41018151034e5a9ca4286150d724fb20d3c24f0b925f342df93c51436053c0a893b1034e039cbe8947d171d069e50d81a702e6093c2e493b102a20fd42df85db292e08e40d49728944b50f417c828b8dfe5c6a0d3c24f0b925f349d88a1b02a2053c0d385bf278a176c6a385ff0b9621b4be8828b032e4674310966f2ed10a2e17c83f502e2525c11c81ad03ca2894be2828b05020e22be8c62125e15f3645385770bfd5f160a8814f07ea4bc4be253b1943605440a781a707ea093c2ed93b102e606149f082650c3218ec15c92f105025f1611c81a927754ec650d8151029e16fc2e493c5049e17fc2e5886d0c424ec250dca1b0dfe093c2e485bf0406) (ReplayFast.packedGroup 6 0x36b62ea85d31a9136964c28d838ba633e26afc4fd1bf135066e78d30930b36942b98ea3130a16ec2ea85d71aba171c6a0875b1abd26162b9981708b6132c6de84cb0ae6107499d8ea30bb2175c68f85d90bae34bc2e889850eb6360c6984d3f900a202431249998de6241222dc45b083a4cec75185d90bae266422e8d3f1b5a261468f4dad8bb2175c69f899908ba116c6d68d2f0996174c696933b1d4617446c18d310eb6347a6d6c5d70ba617646968da589965eb269fc99908ba116c99d8ea30bb217442658da51b5a36e42b88d831a4e5a8469f4db98bb2174c4cc845d19d936b66d2899908ba116c20e933b1d4636b42ec8571130a349a6d6c5d90ba626146914da59332174c2ec845d0ae63a8c6918c558ebe31526d0c89f2db1360e9bd88a11002088cb6c8c08933325a4c0b49859e9a14b42988efb29da383a4bec8ab26fd116e2ea85d708b634042ec85d70ba616ec22e8d2c92f717542e98d0a88b7116c4b4c5d50ba615cc68544d799ee34443ad8d0e89ab15cc6a4445b9d4617642e985bb0b8211746918d390ec6315220ec45b1d46135420e8e6688b74ceca8a441d8e1218acc0c981b302225ec4be827912a210cc8f4842324a227dc28d80290066607422d841d0142135c7838e071b5a25a479944d78846146c29689f709ae261423c8f36930b028420e84230a5a27dc8f484791c1636bc4b4c12d00c2009a26bd7fb1b411356751862b09ae135477e98111e8e25a429685330a363d3c7088f3b130a151c787843304f226644a78f25084e00ccc004985825a175c2e985050b76340a4b4c62b1dfa60447a385d70ba6132c211894f04f2260421984f31e1e3cec2a398173026605226ac4d7130a25a426a8e66932b010406544d588f6123c73985d90ba63a8c3158d83084625444be84d50e0625544d5894f116a4cec2ea84cb08a6026434c89950dbe393c40785b29b0718ac265852d0a66146c7908e0b1e6e26642198f0b29fe187430f952b132a36bc72789f712ce02624ccc5d90baa603a4c2c96909ae3a8c31585d90baa132c4c284931332399c6d28d830866257c13c896b129e109c001803308aa374a6d2cea30c56146c6d285330abe17642e9842f0a8e36e438184d512fa254421389f7006660726dccea30c56146c6d28533267639ccc118db9300e04b430f85050b821b7a6d2cdd730463c624ccc4d71cce26144b48ea30c56108c4a78279130210cc2798d831b8a175cc1189991e31360e6e898231e0526164b484d71d4618ac4c28da50846253c13c84331cda3a8c6e2862b2c1a03f46c7862b0846253c4c084f31b063a026d2c4d71ccd360e2ea85d70a8e56cc22e8d40930b11dc733862b0a5a14cc6ee8e0b0066109c4a8897d030626124c1c52d1e8125a674384d71d4618acc088e6689af4cec26b8e9b091a122423989831bb63c74bf8896912fa60942168dac93074cec75189831b0625ec45a98292fe237742988da4b0533c8429894ed1bf5360e99d8983085a3a8c4c285311b4a60946c14da5a9da36e24c2cddd304a36ba4c1d33b1d4610b4c1484f3130626144be896b1b8a6094bf88da4b053371421685d730525fc478c8da5304a25ec13c950513323c0ac14c42d12da25a44d5897d304a36bc21685d50ba616d40e88d83a9da360ac12c5d90ba66092c13c1d112da564e4d585b49333151c67a49958bb217545c38ded10b21314675497f808646d226bce9b091a1224239933b1d4617642e9897f0a46377479097f112d225f426b80fd085a36ba4bfd33b1d4617642e99593132a266445a897f09ae3714bf880fd085a3692c12c0fd09ad60062269800b04700ccbf8981f92ce109ac0ecdd7300e37446bf861d3039116e6d2981f1e3902662ec85d501321a9c22d58218bae174c6598be307763592773c32f1dcd607e0c18dfab03b54ac6ed57ebafe65facbfe581b8bb2174cbf984d512fa25a2c05c5d90bae174c6968d630de6600e4528724ab27175c2e99592aaff17542e985c30b92342a99dc6471cce3a8c31398032afe190499d8035301614b4c088423129e606c4c084f2b017185c3138f4f1c166064c08897b12fa3d0413c89510866108c785851b29fe3cda99dc6410c4e4cecc0584273037132c4a7895104f225f421998191e763c3c7a38547302e6056248845d302960662ec85d30e121352c05c5d70ba6149c3d5980b0851605e2ea85d71a0160562ec85d719d155fec018ea30c2e189c2ec85d32afe00ccc08933b084e253c4a88279116a25f421997f109aa1c243208f3b1e1e3c947a385890a8e140aabfcea30c4e55fc28d84f3130e60364aa8422aaff3a8cc01980d091e55fac07c95f04f225ac4a784550006109aabfcea3300660342ce86170c4e17642eb85d3301e10ccc08957f0a6647a44a8897d09aa1c2479d8f471e1e151c28198138b76350ac08c5d70ba6149c3d584233017265c2b4557f8c2e189c2ec85d32afe108c4a8897d3015603e31385d90baa174c4af827912fe25ac4a784d5084e1c240018455300155fe30b85d90ba655fcc05c4d50e123cec7088f4729fe3c3aabfc6170c4e17642ea897b12fa22d44a8842700061154c05957f08f23c64a7f8f02b01b185c31385d90ba619046f0870909aa25ec4be827912a210cc8f484230a4e146cc0357f18bb21754bf8580b88f237eac04c75911f9))))) (q (q (q (ReplayFast.packedGroup 6 0x3f450a48b384be02444594d438bbe178435d4d41891a1caa697d43913ed335e29e95049917146ca9693012ef12cce440886f0e4e11fc39649fd911e0da44fe89452d16250a526c88d28092616091851f12571cd427c492586be0bfc3fa875d125624941994969915a1c9a495c92b126e475a4adc24f243a5d7a37ec3f50dfa22120dbd2df0e59011e26581b7008e5eb4b9d46bb8cb2110a2fec5bd237d17ee2e08d32836b170423141b1836a06c22e8c249032112fe76c8ecb0a5e37ba25dd447104106de0db845b8bb2106e2e98cec836f116c26581b70976106c023944d106e1dea25dc1b712f6228425d87a1097d12ee2ea84cb12f65eb4687425984b217f220dc1b70836228445384be8837174c20d85d51a15106e0238745036e21b443484cb08ba106a232d3bd07fd106e26084bb120906de20d81b71b05107669f862508ca166220dc1b70baa082e6e78cf6836f132c105937f036e171c10541b7808e06dc3d08776841706dc3d080470eee17542e985d70836356c02384cb0b8217542e985d71ab6200422e96810e8a36e20dbc41b008e1d5443085d50ba2085c108885b0bae174c20e8d5b149a358c2fd8b3318c605040db83a92722359440097d90ede1dc442286bb2d0255242328d7904151aee40097d90ede1dc442291bf2d0208ac232820b841622120dbc41d0bae106c2e985fb1666318c0a08d630baa356c02385d10d7635f46f79549036e417c4ad812b04a205ec8c48ac11b3203f46e541b78baa174c2eb8d5b1916468475382ff196606dc40683a292b71e4c82f81610e8e588c0db8d37242212f411c4809870a102235dc3cf0782359466b876f0ee25ea420445fb883a106c2eb85d3008e17546ad8d630492256c6b281ad18c617ec40489690ef61aec1e18cd7070a27124b4c5d70ba61d1c3a1905f0746322c65983b705fe3a9a404c41b083a174c2eb80470baa356c6b1824912b617ec1d486bb0ef61d0c2e985d7083a106c2ea927b1ab51aee02385d70ba6132c321863d0c6e2024c058d610d763cec28e8efc8bf709242ea85d30bae356c0d68d63008e174426587450a0e4ac43bd905f0262185431e8637301635842fd880d074e525c07796a692b706b43b88e310b8a552493682029013011c2eb85d30996190c31e86373016358435d8efd1c223b74aa481fd1e7614547a746bb8e123a522fdc5d70ba632cc6318c8b062e0bfc75787091d61125e248897f092d10766e7841c883f1964a94441d883617542eb84cb1309106e20d85d50ba6342c20e8221099615cc4ae441b883a08d42e88047083e52b41178229099611749b884c1083610f425f85750f2222142ac88090b161aec248863d0c4912fe3bb8046883f1074117887b097e156c2ba887b083a08bc25f855d09fe011c3a2841f099612f46de855b0de621d407680e9044208a42e995531b9e49ec9b88773004e190c24a803f006e344c68b8b17179a5b5c36283d12af23b7220ec5fb0996357c20e85fb12b6151c02384cb12d212e46dc85c10eed25a62ba841c92b7132cbab46bb8c8618922fdc9690839135e3a2927e883b10742ea85d309965ccc685441d8996357c22d8047099610743a2887b2d7637e222dc645008d107643d8d5d0ab212e46d240478996116c26b86bb2d0e135c35d85bb008e132c22d84d70d76376c4348ea30bb217f410e85991a86339a023c4cb08b6135c35d85fb10d6376c20e933b1d4617648da85bb002a011c2fe821f0ab6256c6b48ce68bf71aec26b85d90bae17ec6a088a71b9e34ba6a0c4cb08b61aecb4384d68bf71aec26b845b1d4617642eb84cb1b62393c3ad8d410bf625742de82211abe34c26a0cea31c9e1d6c35d84d70bb2175c4508d409c9f17642eb8d1f1bb71aec6e784d69b631aec26b845b099621b4b434d699e8a14ac70741b18362009a6a1cd430a4e148c2888ef50b123bb26a1cef10a3614b479985891e811aee2ec85d319da135c22d841d26763a8c43285d10422216c2e984cb1a86107c6b484fd19f237e46d88551087a34fc3128465098a24146068229046a03942cc8885154e376c689957f26e2345c3ad8d151152330cbd0975519361af44a086bb246e4f326edc5d10ba627fc4528d170eb634526d8cdf90982131c232822f2efe18926b4c5d70ba6340a6a1c4d708ba175c2e98d6909ae3a8c7278d430ec6318a6d2c227045e36c42cd4d6989ae116c2658d5d1ad221ec43a84b9297e15626b4c4cb09ae35a41178d5e9ad3132c22d8d5d09ae156443984bb1abf117448244bb845212ec2cd4d5d8aae1554117887b098d2616bd68d5c89af25ec22d8ea30baa132c26b85fb114e261226bc97b08b6132cb99897b0b8e3a8c2ea88a709ad261645084d688b717542e9898508b6175c6ad8da51d4631943af85751ad1315626084c310f608bc2ae445b98aa261422d933b0bae174c6ed8e6d083e3a047438d5f1ac93a1e62a845b09963a1c2e08dbc9d0f261473685d70ba6151c6814e818bae174c2658905098208a42a393711ac939b662a845b130a376c2658db90ba6170468b4e4f899636e42eb85d30b8235926edcda5130a3a8c2eb85d30ec6318c7518da50eb626142e985751a29375e2eb85d318c536f626084c310ea510a6dcc5930b2a21d4a254d37836e48ca62ac9851b4a3a8c2e985d90bae34b42ba8c551a6d) (q (ReplayFast.packedGroup 6 0x904975542d911a50b2493c35f124d5e6e1ac979a91e31acc47851f38e8a47ca8e9c79723a5559636d9564adeb08fcb7a46c78936170c23346978c621b1a0d2c1a50d2d629e85b851521614f5e0728904a473225c9eb48bba6ca48e4173439193aa22ea1c7c94b27a90b061c782c107210cf64b5953885830b0419e57df82c65f7ac52c5672d11628e9d883daa67b223c99e58a181aa244ac4fc5af26b9475e12191d6b13b0ec464d4f458b52619a19fcf45067d209e1c28776904b209c42a8824b1370c341d355ab8c6600bc19d95ab2e9962662a3943cb12f0e8c1cf86b71bd962563e187cf110938063058e008e431c6439094acb127480421358919a2e2c5c2d48d0ab11f14bc28e91389bdf1bd46f74e4584ba193c72288fc917b00d445e588d98ba134c540588b90f621b43f058898f1e199a45ec8bd0851572e44795cb07f53fd614f8ff4a2d3006c403880b2fa94596293851122c9143629185210a1a45a2814c5a70b6216b46b546798cf240a2c43c6f302992a6e120823f047a2a6ac42c01b045e03a407681970212064a036c28100d94f5e12284d327ad620e45293069027226c40958738f1661cac40c485040161fe26484e8af9b09542e397ccada316b4b68587d8a3a083ac3dc8a50d161f8ac3cc875109955ee1f381a12af561de3c98354b0eb22342f449c587a62712a3ec75f06d251f2205c25306ee228c1ea840aad8b00bcaa249bd8fe21fbc4de53338f0e0d7cb6250358f0e0d8c3dc482390464ccc81a58378fea091cc1b5685ad0a01eac39c4ed2d1d47868f09584b0e30924100481390265d12994c62d261e1934994563b914658ea743c2451d0d4cbe122932ea43b223499e921d2dd55d0eba189b0ae77144c8b251d78dce475a813c50d204d44eeb9d85270a1e44eabfbc227032513de949853d024a1cfcbfb84f6b0df08fc9df586d91321c4aa03d407193561ae918894307f161a611f81a103b5619e3f9888f1041619611e9334a81302d4a0458638f260d42c30c7e71899617e4b3958a986306ac1cf4aeb95d630c2c2ec8a90811616e1548294b0b30dec18c58578c6227dac2ac63105b61b248f689f6b0a721cc43487e4ae9b194cba658518fc621cc4255473848a51cc2f5584f848a134c9a1584d89c65eb2c25c3490529612618d9812b08f09341c1581384a60ddc0b0981306a5186645192e88037006c30c826ca5670f549e748ef849a0f6495946eba76e23bc375584582c6155a8bfc1410ec64e428bbc2552f9945ae8bb916b0a3645fac21c6f3098121460778850b08318cc6455489a912485ac1fc6130c3a19fc6c156c98fe64d14444875b133a5b22c1ec74d0a05508e1bf9422ae330924a4b4aeb87922baa618caeb2e3230c2c1dc253115a0ddc91256b584925ad2c1cc4dd2fa160de1d8945a9ca7394c101583590021422c19d553246a417ac18c83b105e2212c17d6ab0a1160b6330879d2a5160ae2b98602b05309042d192ea90470ec441158258cc21e44a94581b8aea54a2c0cc6f3259d605e35486ab11095ab6b3d96acb02b18f43a2877ab02721ac9125811a52a189435782f6b01f21a43a9580b913a1fa2c03c5890b9d6006a35840511095fee09b91e6af8317048df57a98e8a1422bd2c87b10da1fa2babc76f0ee21892ba5c3f501ce02a411c573ba25a14448995707908a4f4ab7ec2d1059a1adc1d156d98846193cad256bb8562536ab4fd3e50fcd574635795d0ad3300d42134269854e09a2b48c0332d1718b432795c6ad0f227c39655f1806a048429495f102915836435887b0e5955b61c6956d0589574659d82cf01460be2ad9c0350a5e4c32ad0d0f321d6149c863555382c61e442ba8558aa571b6c39555158482168c2f55511848a5a62a7fc89f260d0c1e39b8323060d4c2e9858146a0f70ea483d929aa97f1e74b484e3f9c7e518246ac8d52521512e88894479faa0b6c83e544384a65912a1cc64f2b415016028829b00f54fd63e18578a7e312b4be851c3852a245403182f6925f09e4ac644a981aa08fc1f385d92ebe57544a496fd09511c463c9892e8953251c4f0894912ee237c44c82430e221b9c06a86290952041434f80b501621b348e197e2a79b16b45074a2d84860f1405a8a2ca77b0e04a59473b8e76496a9b7c3cf0eba209a8e0c2d90d9a470493a4809915220229abc6150c3e1dea575caeb2e325d2c57d41a787e2088c11583ef07b6069c1ee533b8a5a54b2988c0352abd4c06129936ea48f177c9f852338c3a185c34951d789a22dc2107c735024654420d1c0f902a605cc98841098072068a081c103041e04228c0c5250a46405a4c4c5e90a7226244d8517d911e06842d49408a03b0354be04f6b8de613743964f4590ba0e3a79dc8ad08113c1ebe893029e070a4448a872c9df7184c30e877a924b0edc4924edd859a028cb834eb18f261fa2757c6e91d4f225c12784d32ba13a1e44b824f09a64fd2740c58b0a0539b67b5901c96bb5a7c5ae4e4fa30a527a6f7c87b22fa0d526edc6830d1218926dcc8730ab922fe45f80b68c43124c310849a9b6318c43168633230136961fa88ab0dea22126ccd3fb0401360e96f87269afb0c7c60c4d79895a491a6b4c031039e02f26b1c64f0ced35763e993568cf35e947d781d31f810c1e327833b053a19e44e491b7023609ec00683069ab7) (ReplayFast.packedGroup 6 0x317462d85a315e100460088e750b3a08b411298dd040603245248ac58c2a09b2008c59d045a0894c6e82032bd61674116822531ba080c06485df0bba004428182078c2e09b2008cae317ae1674116822531ba080c06380af0022081c1d4888110ee21bc2ee85e12bde49b4424863b158a3a0c2be8d211572353c06a8245111a319c9cd8d4b12d23332571cbd7089a1674116822531ba080c43b886f0bb617746a4857d19b6359479f95ef15c6212440a8d529acb177c2ee946d0a052f5e2ce822d044a637410195eb17ad336e2ce822d044a6374af5820298cf035437386c5252d31962ed85e10d1613a25f4c5df0bba047409185051e7d2f5ec6e8bab0a6214642978f3f1d763c025d5ce150a2e14b47028ebb1be91fee2ed85df2ee11e2e39887350e6e4afc75543fd8fa64b8a1ecd5c325c61f4ca8e8f3f0a5a3bba008c7fb00221e2c2d283fd040e0ea42ce888110ee21bc2ed8225045a178410180af0192031c5348bd517de35941ec8bc1203a2fac36d88492b7e38142978eef090250ccb4347fb87fa570c6b28e828f170ff42ed85dd17cd0ff6008859f0bba2f2a008c5dd19ee1e2c5f0820707520f645de85df17ae2e7c2ed8bdb11360f5c5da87fb048e0ff45d5859d046621f4008835305fa522c90b40118bbe2f5c5cf889b0ff6091c1fe8bab06f600423c5c5a11e5910369fe8a16840f17743c58c65040e10345f085a117b110362d5859f17d1081e116859d044a081c102878b1bca31947668ed10b56167c43782250bba319c1df840d19b53b46116859d044a081c102878b1bca3194766886f1da2168463083bf081a3352768c5dd1a9e0f3462d4ecdab86177476a8ed3090211bc7668ed10a2a15f467b4c659bca08b42ce8225040e176c2ee8eeb1aca3194769848108de3b34ba88ed09acb176c2ef85dd17c62f9c2768bda98cb1e2c7758d650bb60f3463285a518b931962ed85dd18c93bae6f2878b0b3a089411682052b86081c2ed8ed51e56500c240846f090e3bbc571881b1aa614b49f28f3e9bcb1e2c2ce8225045a0814ae194b50bb62b146f28ed528063c5c5ed8eeb1aa5500e2ed85dd17ce35ac1e68c649e2f176c2d28d169bcb1e2c116859d296a2b142ed8de519f13bae1e68c5c9bcb2b146b285db0bba17842d28f4a9acb176c2ef85dd1aca35ac2768d52958b1784562859f0b4234a42678abe958b17742f08ac5099e3792562cab90b562b123c5c59d044a08b410295c3040e02bca5a887710de176c2f0884f0d7a121c23d86db091a1e2ca6485dd0bc23c5c7758f2b0afa14546908d4b28062ae23c5c22d0b3a0894103887710de213c246847b090e0814ae185db0bba1e2c78b8eeb1e565d462be85151a911e2e116859d296a21dc437884f0db6176c2f094c887fb1e2c1ad82ff2ea20ff2c6ed3e10c76285a008c225045a46e493782031b8e04ec00858db803a022ac6cc24716e1386e02880531c353aa677795e71d514b5e2b392d6b1af1d8c2d88820ad1f1e2cb4758d58da61b6431256638daa1b74523556da9824c0a212c035084927a639b862f102e1a843b589e923a2046cab651e1aa0a0a848f0420f865e083aab1c7ab084654ae4aa895113ba272c8c35475816a51d2a6ac89f2a554f8e4009662a07708f405a88f2a05740ec81b902aa753091408249df81a64cc24bcc5a92ac524763ea942491c3091406988970dd225e44b993e3123a23844ef925b05ce041c08294d50e26014401586a10c520a7c9d458d3a4624fb2c68d1a903214cb62e181ad2659633e31b877ab19b311462485611885632e31a86de9c5f01a471741e18b5207829b5c89726d5632605a939ab18f4fec10158c581561ae4168532d84964cb219fc21504320cfac61c24925960802c60c0ed004d62fe1e2935cb17b17742e091e325a62212a2dc24528b5558e0d09339133e558ac5dd4c1098a5f42998c4d3048a4cc2c5cc001001a0522c5bc80110955cbe376972eb16b62c439358b3a95e11e469b58b190f621b43f158af854a55a4135467d8ac25c8a33dc67d0c0a19eac08c02d00f5328e32e8ca28037006cc08575780365d5ac1fc01b307d042600d81089bb7006c6ed441d8036107269fc01b1a7d360e00d8d828363006c0d84d99803636620dbc01b036d4fee00d93faaf67006cbd94a478036291abe2c01b2f895f6600d97d8afab006cbea576980365da2bc4c01b2f1137e600d8df89cd7006c73554ab803652aa9ddc01b27754a5600d9294a85f006ca1752fb80364bea97bc01b25ed4b7e00d92de9433006c50c524f8036493a915c01b245546ae00d91aaa353006c8d451ad803646b2013c01b004d189600d8624867f25144a0892d126e0cfac56c7630b562082c55c86b12b9248e090873712451b1e3638494b13b21d43964823911e208aa16c24128595b46447989c9e8b0f247a2516584825b42040c52322c901b6040806cb0db1ba4c364aeb87ee2baa0d3d50b034d51e60198424a2fb0f248be495b848e256a180c155060147d6075947891e347d4478589b835e626aba2c89b2e893a063a68e8093e720044f9533b8c664ceaa21c377288562a6121975ea6c70a9c9b14da58bb63692be9c4e12fa5287e2bb8a1e9bff011c6ff4e7b808e39ea774c0471dd13cbe0238f2e9bab011c6ea4f15808e3c52978c01b25e10cd61af8334a5d7))) (q (ReplayFast.packedGroup 6 0x15cb348e97021e1034a8b966519b64de414c88b71c3654f4501410faa2e39a202bc5df0bc2015c08795e104d9043e02b85df0bc210da02bcd43031a015c31d887700223a3c32581ff110221bc39384a280af350c4b08e9d1d2e18a46f88d431102545c70a88b7081a37ac11b85dd0bc25994133826d05320a9400b805705f2097448e810f1c12204447e86990d3e0b444c9410f9be2043c39a87591d5238fc6c94e1f8c5237c447e8e089c2b10442098ee09c13253c9878e68916f545c6a1840d116e043c2ef85dd1c123accadd92d09c13350c2068deb021e147c2998ea88c97350c32589611d2d192e43b8d4300223a3c325884726f20e041f2464b9102382443786690e4a350c11b82252cca192a704ce090cd2350c440886f0e4e06346f14e098022120c7474de380223a3c11b85db044a1784b1484e89b27177c2ee8d932b7636aa6cac3932ad2099a527d6572e9925862ed85df0fbe15e248ecea5116f21dc0088e8f1c12350cabc8960855b0ab4acd4877821e365443b95bf2bce3aca43bc10f1cb6350cb348877045a22dc1d28d95149e545c3ed80311bc63a5c6a1840d123a3cfc72b8db71e024b4420b812304be024470d934f1405378eb328d42949f36546a18ed110ee08b445b83a51b2a545c74b8df11a86103448e8f3f1bc6395c6db8f0125a2105c020950b140662bc7ac894f1c6e46dc408829f28de1cc419c8316923b350c43e87470c8a293a45bcd951a86103470a891d1d4a1d1cb5d86452f5e387c6e38d432d760a6445b8d909ceb18b476148b7af5e3a5c6f887db2bee386c73a8093082a00c412e87471d06048c45b91bd28de0ce4731c3191cbf006494e4e1f84ba1f6c74b95f724ca09ac66d801906320ce46c88e831b8e39d470d94dd082e048cac1491d9b2a3a946a187471239293e2a08a4f062e0064a62826a9c2b01046a18881046e09b49378615054a0be46f64d959d760cc47314d439cfa397a087ce7d046608940878327064a36546a187db1c4e065c08783251cfa0c9c6ca83fd0fb5365670a8eab142d350e3ed87d525c61f6c119822527fa5aec0c8410f9cfa08cc1128ebb02760ca40878eb51dbe5aecb01819092c35aec77f410f9d760ca417e8e7d046e08cc112822d10fa3b341a98ec92b7e191475e810f1d2e0ff475f851312c2387c1548ad9002a09aa4b0ce7d2b7e3af46a189611d71043e73e83291d92043c0088e8f0c8a49ac3d0961d04de37c43348e7d1b2a0a7c71f8eb705724992766cebb06523b34768d6bb1d493b3675d813b00223a3c11982251d9a0ca47524ecdaaf2064275dcdeb1cfa103472f4eaba7fa3b2273ec359046639f431d8e27044a5bba744c015052539f63ed832f1cfa5ebc7524e7d8fb60cbc75287db064209bc1ac8e5b0c8a21f411983550e8e391e18c801904d938163d994369beb00e40a94de5865e31326cfc3291ff5361609095b69acb22d44c087b09a9f00bcaa34d4b8c760aa49264d41aabe109266dccdb006a00bc6c24cdb9bea00b46cf4c679c4e063a56cc65b30b5258629e8ad912c253e2632c4811a812f5e32d86909713183c8e44b3383a256ca595d5fb08cd2c9e78d8d0e95cf00d49854ae3ac4a080a56cc53d2415292607e8d2e92575f8c007892a93f31594684499388ce391a3b5c76b0c1e230208bc329022d1fee112864b8232176c2f08bd68b032ccc11b85db044a1784251848102322f5a251c2370bb608942f0811109d22f5a1ecd31123d10046571864504ce2b8c56c97af04de21f411984a30ff61f5c322947f06ae31941ec8a4917120d642af87550022220411b85db0bbe17742f08381199e0be444a903513f227ec4c9894b2dda2cac5938b1f16522b9c12381592d1e1604a7a44a395b2285c5718ad92f5e3a5c72f829d09461fec32585db0bbe4b2404385790ee209b2632c3d90022176c2ee8bab95f2320c2d18c84967308cc11281968ff72ce43fd8e8896732b8c56c886f10fa1fa4b5d8ad915c65ebc74b8b39053e364259ccad910de21f43f4838709452b6657183fd0bba176c1ec801110de089459c9225199e2eac59c8ad909461a2c11282330bb617840cb808918ca2f5ea648e7c97572eaca128ae297572ce41ec8ae30c9608dc1198225045a1dbc5248b8906d21fec75f4b8987b200442ed85dd1e912ce656c82b309452b6614c8ae30c6e2b641ec801110de176c11285dd1492489466783671cbd2b663ea877915c61f5491944f580a26042251c3d90022176c2ee8ad91716168c5c443d995c613d432183d90a32128a27ad62f07b32b8cadf84f51dde14bc2908e051e6a061475e81831b560f6474b97af166f3b6ca3044f595c656fc32184f529da381227acae32b7e13d47894ae390de21dc2ce864b15c62122325c011166e192cafc4b378bb617748148b370b3e169459e4b378bba176c8148b370b562cd2571c0110bb617745718bab16722f5c81485ad0db6359a5ebc5dd16292ce62cf85a50b4e2cf436d8b3897572b8c2ed85dd1756169c2d68d0a97572b8c5d580110bb62f5c2668b1697af176c2ee85e1164a167c5914bab99b62f5cae18c670a622eaa633ce151e6214bc6334cdb8a2e14547988c6788fe3c025ebcf3f1e5614b423f8eee8c9700442ed85dd0c9656c4595464b8bb617743254ae39e5a1774b9080111621292600885db0bba) (q (ReplayFast.packedGroup 6 0x454e1fa91a9120d154e0348552a29b088c11a8118a247028c07847afa24645348ac87af229d45363d687b322a5409681b914d0a5e40920a5d2fd02954b0e67c972116214afe52387e2a57b02d4582512582e605fc11c5123a25244943d59122860f1eb43158306a56b5844b0451c18c9e470294bc09d01954a26c5894c2a4cf1e4c3f1524f8c8258aa90ac6130529480e331984a8e9709bc004874b069a36dc31251ab84de002411c91ab191547f644e884aa3d721cc43487e2966347ac1e383c5166147ae66a83d1160d478e2949429117a256400688cf3021472ec468c5ea38300d481451bd849247728d9c64d20513aceaa187ab1d6625428d6ca470ff5462e41a8d40a2d31eac293952b2a8540d66a08624a05318b4ae34ffb8c5a5694a6b4f59adca39aa79fc87d052d3cd6ad487e70c7a291a798c18902ee08e2796d3fb04713cae09580269e53139cb71863b2d493c6e40a881b218112ee0d087f309753c5e94495409e2706ac10148e7a352239a638c35f18e13c161b18c4c9ddf3bbc5314f018362165a77fc86b10f61caa777cbc5099e2f32775d0a903a23efa27cc60f0d3213e42bd84669dc346b42ab4edf933615a250bc0a9014a285a76eccbb09a2331243bc6ef10ed19568e3865505f13b6e3a58318993f460c38886570d251ad635a846695232a4464f84cf19493b5635091c09da729642678b7498ef2a2c2678c7685470d8413882a29da35d3c54a4ecd955a33cc2678d169d9334fc2cc49bf8d3e1054317873523fa47e24b5c3f122d21d22495c62f0d3e10542be8735137e18444b5898712553b0e0d980269d7f312c62084cd18913af65e88bc90aca2f3275dc5af0b422c5275cc1b3035e009a75bc7e50f1a0c6275ac6f32de13ace4e5867a8aa7154ca13497592ea4eda755c22127593aa61f9816104713a964528e9d8d164c1a74bc0e901be13a2483c25101c608e2151c2a3120e486a747c393246917fe45085bd0bfd162e2a8858b0b1a1d2400895ae9d0722842e385fe9cfb09540b197469ceb4bc417d406780ce018c11c4e69826e1d44ac04a49805e292272dc62b2365395e96e965f0a0d1ce61948738935b14cc4d69267281d38ee0f18238881b0fd41f9840d001138de3c885750fc938be40183d51099388e37984dd120a1314b534e1f87de0d241a38da31c37029c11c4e158f265a32704c24d03560f4c1004df1870e06526f6c7731a8a1d043a1871b0e461d226a2cd450ee500460088e2e99470044651472180221c826f5c0113129378e00897289bb30044ba54dc780225ab26dbc011302d36d6008982e9b570044b8c4da7802260c26d1c0113001068e00881a2920300444804d9f8022563a6cdc0111db91bf600886fc9b270044bb04d91802259ba6c4c0111c4530260088c089b030044be24d6d802259ea6a1c0112d55350600894ac99b700448e54c8b8022462a5f4c011268d2ce600897d695e700449dc4a17802247aa4ffc01125691fae00887ea8e9700443a54993802252324b0c011292d2476008949891ff0044a17405d80220172442c0112405220600889fe90fb004495e486f80224b0a3e4c0110f911fee008924e8fb700448f1478b80224852397c0110e5d03e600880f88e9300444424239802208e2347c8892d65194e11f83c130d65bd2325c2491e4e064a2f0c38111dd177e52387e48bbb00447178446800b003c00280b88bb7004441488350daa4af431242ab8c3a1d241ab82ab2715043ec62885880af1ebc947401180ae00443ed405780ae043c01a85db024614746a045db8bb658b475245db8bb635b472d822d021d176e087863312c1004671380108b03017c1579384886f187430b8690881b31ec1388c0c87fb194c47e43098e7e0c2211bc1a1305108ce30b868e845b18cc6cf42258e6e0cec39c88ff1dcd00461168011046e08cc112887d07fa285c022863b04d6065c971987b1bc61fea1fec011259108b61168e9707fa004459c422d802219a450b92c88023004414c82b30fb608b474b862d006a364470d840d1d4a14cca9e940e881b015cadf97851d0508b6734801105661602089d4011bd9004600892651cd10046937842108224de421b864b0fb63a5c0898db51b0200446d395f7081a36246db825f0d4214cc11687351c3d0046316803500ae004474785db0bba1a7c11681230a3a39d44ac88eb029606ec0e785cf1b36203c4228c8b1b6d08b62088dab1b2656fcaf38f0504c236dc3c58da30a664ca2089c64b1d2e386c3ed803508224de421b85df0bba178411695f7081a044c437846700465184282894f1d0624746e3486f8c2a09aa089ce970c5a00d402b80111d1e220411b886f0bb6177c11285dd0bc20064282846b0e4a044c97194c90f423cacc3e8f30881b17742f094d91e3e005c30f8466845b10dc32587db1d2e103402b80111d1e0894116899315e656fcabc97af1bb2080476a829f039e2b3a579c64b1d2e386c3ed80350822336c57995c10a6609747948be928c2024c9a74cdb8c963a5c3ed89930bbe177466d811d0a0a3a0a66dc62d00ae419a4c9c62d12c3015cbc2491d824622cc71d48b78e6a204243bc6d30e55192e206864b25c63bfa325c2250466128e3ef819080af350c02b96651b21015e02b8d43081a08cc112806f032110de2068efe80af350cb328d911a86) (ReplayFast.packedGroup 6 0x5e6e30b86deaeb35e6cbac90ab0f5642bac5acdf9098d62be94a82f8b15b3f0c0189004b147431c84690f3135a402a9ebc4df27ad1dce1a887970ee546ee31691bb08510de61bc973092d722944b552898d164a222edc6dd0bb508961978224b13b0f14c64420f8a3e083ab57c5b12d5d27a619389e8a8fb158ca3e5895879e635ac42c88d315961561109884aaf708fcabd58358ffa60d26c0c2491b013ab61758eac9eb31c5c7ac49ad806a26b2155c7510555238626988e0884b14bc21241178a66045ab0dc0332c35497e120925e920f0fd44834e2f914638ba96bc89325ad4d6e268935a834f56d40d351f582be47d2b8ec3930c2e1854b8e82d290fb09bc43e4e458c523912a28c5d728a1501e11e9406895313442544d2f805e34baabdc5d52af545fe1e7917e9b470fbc6d151378d42615204ac25f012906be0d79136866b0ed419a5409878a5022b64c5a72d91235616d88d4a6df22249b757e985425fa28ccc24923315c5e4559732a2b3005cc6d4aeb95d64562a16d69b111a33928acd4cf19913ca64a784289b5345641ad971696d75d5c3f24b67826608e25b2cad717060f245b641b3804606cc6d44b5f914a1f8a225cf2916ce112c5b2942d16d22d7c1b18b6a9de70c547798316924b249468b440d881a2df2c1fccc70ace32f263fc89f307e1c9c3779757311509c6608827118fd62462f19770af472bbc61983c9189d3ca657597a28d0f2eec5e883691739139e2738f2901126244343926d02296246794808909ce1ca4a858114b11b1e44c05587da5be1d22c00d41505715ebe5dd98012f5d337e66f8748b0f75ecc3e4586b914a60fac2dc26f0012017ca158066ad570fcc44f96ab0e5527f61e189fcb097227c4275831979a204c5dd582f8dea0a42c14c2992371605e52395ef10521d22c03c0670525600656e83c117395b2e449875f2d964b5abfdcd41284941765e38bcd0ace2f421b6c36706da31327cfcbd307922b727b9cf731f3e0a6c82e4f7385420a747b943fb912a0feabf1c3192f0f628c1f24bc3af0e2f0c1b08baeafaf2eecb918bcc8cfb2eec5e68bc90cfa2f1abe2d4af0a0e203243ec00910f95ebe5dd93df179955b6392928d1cdd52feab694beaf3b229498b57899d7642eabc2d0bb0b323aeec488ebb163a168c688577f97062df42d78ad6aec706c42ca57619612333a45fc033117e51e2a8dc0dd2a355d462d78b10ae9f0c64a63574b912a5d8aba3d1ef0c4a0c3c1ee4d919b225dfc31246678f32199ab94c3f104712b6ebab884a95a300fc579444b95b62b441b18ad480d301a40b1844aa5cf568c973559790d6565a26cc4d929ad5c66a7587e29d13099c13286131d114c263099308841f00b410756f18c6214b440a979caddb25648f44c9da352009c07c8192961b1adc1674b03993a2c0c57d83bb16195b8e5b6972316f93c1e5b6881316f92e5662492cd18652de65bc8b770ac22df25b9cf07297d2d9e5b38b7306c62e5294dd0bd1efa0a7c824507b9f7e42b416e909aa0db41ec836929a96070eb41e38b02ad671a1c9364c9d878a0f441dc8c9cad5b3f4416e910cad571b4436b922b29e90c3618683dcad4b5dfc14b568fa0de3f0c16d90d0a09b18b431490d08c931924327864d088e4132b46d06b215a0b6c7df567ba2ee120cbd6566f8d5a2412b30c79b06a553ce12994f2acaf1e6c9d15647814e591ab17c53307b10ade110822f056d093612694f2ac5b029c16956298c6a57b2b04c63b24791ef644887bca73303140609788900f0e9c4039398ac0718ec9f055fda36249b2afdc635225e5f1c41e8831181157e622083e4abef21ec43687e49017201c4058ddaa48f5fec8f7478b87e21d243c59246a2c321fc118855aa25744ac3d69160abdf291c3f04795913e1e543a451ff89ba47fc13655ed9b6e1b7aaf3d2f90fc61e4c14b55c18d6e5702406c80d2cc1578644f87268e4318f4390877aab8f532c59c52f78dba1b543cd4795994611243ca92f6ab8747bca1e55c187320b3aadfc18b030a080aaddc461120956de6648c330eba331a492cca518f624946244345868a3b6aad8c8a5316956be111823502215696434989c958b0b3416780171589566e3098c8aab1f131ca645583a7ca065270ac8a91c2955a60088448aabf008c078552b9a821de4309879e9c97019c147434d869a09b400a80192bfa111a1a6c6130c2e392c223424b8496080a1a2c34d068a0ae2311c0450c453ab675682212a55551eb408502aa575a9c30d8c8aa9eb1e6c3a454cb90e60e541a94e1f8806387aa62cb6d27be2df2a5ac89d167148561328267002a4852a56c6030906351aa4cc16105d60d5aa4bc6f507ea22945238748a91b21f414a548b844208a4af6546d8d56491e403862499bf491c3cc862498e331c466f54338c3e0b4aa17c24528b621749254925924a3452a14c8ab2995500ebab98b0a3c31eb48f05399901618927f2d399074e203428145898b1257d27f1cfe50f5a3f8a48ec91d25614ee6c038494a75b4eb4297853122654eb6898853322814e16296901ea69f328c223479b8f361e5c31253479a7e06c42cc53119122224c68947d18f8a1f443a4530b8f3e1d2297ec6af0c493fee3268ffa92731b9c49c4397872e0f6a971c831107a1d22968c7cb0fba1d22964c54d0e914566636835f198d)))) (q (q (ReplayFast.packedGroup 6 0x1e2e3c58c4d18760d8c61056ab8af2429aa7dcaab14fa0da454a4eff989a30d41b18c1e9c93028c8924681ac061a04965950f1d5646f4ca381948d03580c0ca86813286597cb2282550af13236b5991b88e470954b2246818d02138c340863b27c23aac8e3826d00520054a8791b9053249b4bf094f30e3e1c6c39184cb0abe5ebc83d8e49215a42747bd94fb0c625cfcaa24c71a456212a3cdc1212c5d1e2e638835b06d23232340c63b27c2505c8dc8681053253ccc8c878b049259145d7478ba3720a643409417323218eca79878b07ca2ebc8c1879725be5aaa3c5d1b905321a04a0b99190c764f841368019259653cc5d792dd23061e5c435887b1dfe1e6c18d878b27b16466c93909d1ef6581c3188633323242b2ca3d3c50af165167e090b501fa3df2ca1d4f3175d650631d826cb27f1e6c8c1593d848627f2c9dd1a9257536a62d68582975f36a45d74e1b8146386a5d7cbaf189958c65cd9188975f30741b18c3297370064b184b3f967e2ebc6268365173564e606480c3235164de0b999239ada5112c40c12b1b1159ce3c89672b0eb1eb4315820eb0af305415e8cb096c314b440a8b60af474b7c3955743ad6e3c1aae8c78f324554ce9d687eaa7cf20b46f553ad8dde1bc4a015385b102081295ed2bd15294b26446974330e92ece56e83bd176547b686090bf102a42ea821d04905363df2814c24530e940867ba8f7f1f6a3d725b0cb610855406e7d780fd20151e2e357878b2ba13f6e80a8ffd05b63eba7adcfbf20d60b5c84d4b8bad6e1c0c7ad8b8a9fb3451cbd14f73a75a406c9c290209eb7427482396912155392629d968d2b824b2484e8f7b208e42b484f8e4930ad38067ad8f7305ae38025c5cb8b1fb53ed601986a12a653d8e7688cc29ebf47b42134e019ec60a8414d904297230a6498e4b8b9ebe3f640178fb50c9e3f6c8148fd8970b200c1ed4b6fa7ce082252dcb4917222dbc5c58a5b243a2e126d2c4271c0240a25b0d1ed0d2d1db6a79876d326e52e4ad4836d214d1db6c9b97b529721db4137800924e62d8445582551b4a3cf25b0d937297256a4394876d2ee260e4a2e476db26e52e4ad494f323065e3c99b91c7326e52e413ad1832d6e1c0c5a88b61213a3dec82390ab04ea1db401780510cef4ab433b513b96f62b5c5b6917d1705290689d8a409fbb03f47ee4d439a86140ac9bd32703290db61b68b6d16ae0da45c0591d954233e42678ce6af7b5ef435d4bc3803e64725a2cbc31689560eac19758b26b296405a8ad6b2671b1467f4f3d90fa601a769d7d11e792d8e097831889af058c66f871510f6135cbcf4b5996c62dbc1ad8b588aa7154c2644b939da62df25a6cb932dc52cfe5a68b4106be2cfa99bc221266d64c632c9568b25f568c0ca436d86da331c1b58c32b25b0a84b564baf86d60d745d7592b86463132c94c1b307c5649e94390a2b24b27fc3124f3dacbe110c79e866106a93ede37f8fb68f171e6c3c559238f2211227dbc0ef05f53d6e7ad82a105363eda8e1c65b23856486a768494b23f1d24651879eb23b00740dc8066b237434485882dd1f85450e31d8bd680ef00bc03b4edf8c8a48f23b6c62d0c62450a3b3c9550f563b7a304c76d0c121d9a0f0c6c511160782c8cc71731aa1c7472e8d41215d645e2d094a5266226bc10a899d267163fe3278e3ea2a31e3c8a847fb8f9a1f043fd8d41319d5e6e1df92cc8cc7198ca1e573b89ce29f2331d1e7234615542ab86630d954d263749348a2a31e34c6a514b825e0c6a6b7cdf909813376baf840119ba35ba8a3d15119920f3c5825037a29633e2815ccd50b5e2c1a598c7931661409e81b902b0a4a409a815d0372e7640aa812d025228d2cc694a8b308b1f126c24a858f0d69533e30f979aa4c7331c3388cc4a2a30f0c1e08b1ca29f332466185a11981452e2c18cbc97c3533c9318c4e92f313b44bc4acd8b3e16ac6884ab5a2a2453c384914a899b2b342668ac909a234e2266c4cd09a62ad2598d8ff0ff52b7e5988be1177a0f2456f5915906a20a4a7a556daada12520fbc1f703da08e2c84d9092155644e2458600b22306c42cd590f8e124052c86c87f10e21f820f4c1f303d208e26b8d759189934f618d96e51b112b365668d71099e34f2c85d00321820ca48434b67a0160cc4879412f825e2d9ac84c7092159641e43f88710fd13ac64538eb0b20b21fc43887e2b2072d1c5e88671179d640631e8db710521b7ac7fc28d311163f66248813186563ee802851520195ca6809910f06524252099d19f0e8e04cc0979729062d63e66268b570ce2312ac7bd001215e0ca4842585fb0be51e2c7ad61b20d563ce44e87e2b15b210cbf357dba14e427429490009e2f5b946a04c57b15a00d40198fae95071a8478b4a7f98ae5f6c53f84cd15051bf637e86cf110936463b887fa86f322a43c9837897bb2f7453247158e2a3642c78c89d257d3e7e7cf8bbaa9eb0fcca7a58efa5623fdac76cde7045a3962c75c61b0c2a1a42c74c5ad0b562c72c73c85907c16396805853121e5638e43988690fc12f765ed84d317b9638686090030a6642c2c6fd2012c31637685c82dd1f99162624a8589093508ce30e8232b1b708a417b51798a2a45e2c6bd0af200214cc84e58c9a13a400428e90a4971b2e34c6490cb0a5a43fac0bc89d302d632629385232199) (q (ReplayFast.packedGroup 6 0x15f487e59918a5a145487e4ff59efe03f47e14f699532204c55d493d9ed23fd449e5051853e4142cc7cf5d053e3ecacc6c5292015662e28c912c9a5b174c2eb85d91a59662637a8fa09afb0cec6be5973b2e630eacc3d75922be313287bd0f70a36442aa6bc2eb22452d7e5238b5ea54f4a9ca6b4d279a4e2af42688d54b3074fec09c59758b42660a14ec29d32e966163e994249fcb141c7f249e985b227a2056c0c3015959ce4539672a413223c9044ead84523ab2177c6b305dd0b0642e82c0868b21ac1a2552b90d654aac5ec89d317923ce11e88f2897716a425d492b8a2e24aa6f6c6371bd9660e1e392ccad9714a483349238652248aa28c3eb28a14ca62099328a7bf159cb654adb913a2b6a7f2c1351fc91b965788c35078a4f7a371c6e30dca23f2cc0c8591002118c59d5027a04e5b3abb2d7c7299e006a580d0051ffe3fcc7fe9009202610443198b0128c12bee1e5976507662beacbfc6ad319544ce8ca9132996342747df906b1ef642bc65890a2aac718ac2939562adbf1abcb6f93c887430e8435796de85df0bbcb53597d86f659122e2c5c50a1165ee13f965eb2eb1eb472d41698c3a1e5c0b4492f925e253a81cc86b20714a9e01992a6b2e7091453d55ab853656aa528c24514a1457ecba9972a25744ac8af5979808a2bcacbbd09b215e0c9c8425975b2ea405c19590c0b2eb0cb41979002b2e7426c85783312001656626084c310da6562cb8c90509861bec2245445a88a312acb7c29f1fe55ace8d188512d656396c7290ecb2db294c58c84d1161d65ae7ba8fb901fa41cacb4d0f72022147c88551cda39a3f42cb3c5ab1311659685e87ab21813b860968ee0ab130fccc868388ab030064ac0861d2b11658e3268c68956717d445842d585aa132253fcab314fd31a63168c68b2c35714263595f87e20c52addc0272b8a56eacaec6412c415c368679013221e08b484a542792a21eacb86515790d6455ca13595b99f619c467e465d8cba54a2202c40511614cae50c9530944b229c9954a19a67e2862075ca2501d603bc22252998502360250cca192fa2184c94c595984421802cabd5391ee9351631a8d44b2ab20a441a8c08b2a7159c67f59519556159c550594fad461ddc882594d8a66431aba4d04f21de0a7c7c243b7876e0ed4ba4594b848217b2ca4d67b0eed557e9098af32abe054aca3cf7d217a412414f98feb2874324869851721995f2ebdc85192f95471e8e38cfeb26b20d478bcf170ef1649e6148c33075e2bba569c3ab15a5646661a8c95076a2c1abe7c5470a0d4f7e61a93df18b94bce2a392f294334cfcbe88a192f9e0bca920c2a5248163fe85e8f7d216263fc8244b6796ce42d2462c8c529b963067b38f7f1ef226b47c8587fa7be32f29d3cb11154233fc67c8cfb274e32f2c3cc22d21815e5694d9794af635a8c860516fa4fe21fc8b75795a0923df4a5890b0ae9b0fbc1f88aeaae87331468d83c916315c364e58e5aad675304147829100c61322ae5ca5916fe134c5be4cb18c6632c2559c4cd0eba2acaae2c0e93181553603184c68ccf37e4333502790da61e2812d02720495516bd883888ccf10f4333550f9636158c58954758dd24e5aa22ca7d09a631229a8ca0f307d45e61d895caa2db48ac4264b2da8c61df43a79494873b08e41ce914a963f2cb45838a5523ae2c7a6f1c801307933565568d1b09a233ca658c091149128ce18a8de3062e04bc25b96e483eb33fc58885a919ed02060fa80808a1b28cc66a83ab196107d6286916d0a5a07d28b6c50d22f245b289dd13b2ebd471e2d08cf6a2f7554c8f38388a2df058c2ac916b90d6455a040d16b010245bc287917aa2cf06b42ca516388da61fa8abc87310f6337a89dd3510e1d2cf628196e51a85240e481974c96030984353954c876f2cf41db8b00a07321cc43d887f19bd3d7eb5187771fb23aec2e7915683eb145c8b141eb84de00240fa81eb00ce3d7a7cfd3bb25753d7e0fa81eb1b8d1b267af86c896a70ee41e88ca8959f2d4c56783af16a93bfe6248b5dae4630ca13acb5d1c022d7415c8274927b24f48b390390a3640b213acb5d04ea2294a5c941d0fc5380615c9378990f3e7c33e4b5d84ea1a0634591b8883310645ae8c4c84eb1a0413a82b92b452e2e5c58eff06d20d6c6434275832a09d4a87824925963aac8ee994699cb00bc028954498eb31d46724b8b9dfe31bc1af8cd2968b19dc6244877803a2cea13ad4f304ea1a0415c836c8cef34541b48cc28b332c5c2678b0e84eb1a0415c827488970144327867684eb112c340889f0db652e4983827488971a0415c94f30b32112c45584e32d2e21dc5c5993f2f1d112e34082b9325e157ca7984e7288a1b64369993f0896137489d444b8d7a1a0415c992f0abe53cc2cc8b8b168a5714bca92cb1d56005c8e3948507ca38042255445857264bc2af94f309ce1ca4a5c84dd230644ee5ba978f2d6d2e4612294748edb64d45a345998eda1b6c2cc444ba9e65694b0683a52306112a2ccc76d0d020ae4a798b912d6602bc243992f2b4a11eca2292cb0b3244eaa22c4e7288a05fc0b9970d324621c4396476d8d020ae4a7994b923065e3c340872905721db427184cb29e6157cba14b7596da2e0c5be8a59168e48745ba56e981364492b59c681090a5ba2610c31f065a426211bc89b046d) (ReplayFast.packedGroup 6 0xe04b41825109ce05c48c4803f1d8e35b4096812922a6625c61483352bd603940858381231204a401f8ec72dca0a6415295b531fe2ad21cbcad107022d6c1cb8aed02e2241c0894b5b87022bb48c4812b02525e1a576c10b01ca0944b6e819095a3042c08a4197adba065a19accfb1632331463e8ca71a3208fc19a410bac7a094408580e515da0fc411a83f507de03cca8b95b5158a2d6cad7411187de5aecac4410bac7a042c0728251032e5b7c088477b8fce602c3bd41118216039464c410b821649a40884623997a283c67c4199974a3c5c0a098f88223042c93780e504a2042cb1f95a30321042e044825101ca04440858ad12dbe0642088c4e509be132c0cc838707020d64072808904a204449c69791008a4f84ada94ab0c26185409697092d4e61148368ebd2f5d06661c080e52d0602241289611022258fc483938d0c464f840cc9786a61720fc20252d9a5b21ef2977d8ed1d414b9e09693c6a4c7498c81b41cb83960d9c1ae8c6ea4c731e41b08cbca453404ccb78f669e575a8c8874f1795ae2c6c3388b1893b31a844ec4e4fb0fe33e2614cc4d188630cc57799271852629cba540e5ac7a03925d2d95b16ed066630a96a68233393c8f740e584a206640728ba502324534914942b2dba037c0708ef31d5600fc795905f25ce580c936959b05712e96072819904a2042c78b92631dbe5824c828ba4a4c7066407292630d1249b2931cf170332042c12882b904de00245d24f1783320394779c38724dd0396072926f03310396072863b24da06625d2cad1273103960728251174a4e8478b81191d564f947794f1789ca2e9607282b904de00240cc804104a215e4b6b81631ada3c5c914942b30b63cac5d2926c9e2f09440cc80e500820ae413780092dae042c57940e5833257ac1c0825101ca1394779d37b0dcb3f641f297b081cb066493686152bd6545c1c0837b030a0d642af825109ce15e43728119245250ac07296a71de63ddcbd74ef3a5de3c1478b920f1de64954cdd98b325853c5ebc3990a8dcb0664af5951707020664265818506b2157c37297ae942b0f045cf46e5890a132c1ac855f2f261b9467c967f197906661288199142a15dc08880e3022a132cb1f96110abe4b9c502835906fe5ebc9bc941b04ca099c83680190c2e5f8a50ac251033258fc1c3818f2c060e1cb1f8251031e044407180e101be0ae49a780450c263cac82f8296833304542728a15033258fc9734a158332094408880e32836061427381990d2a094408880e30abe545c9bc826504ce3a24a0e80190c26189c30b835904a2044407284e72e123c5c1bb8319142a640c5ce8add178e05048094a1589ce03cc924924328963f6cb9f98f9065228548444f17822a132c27397af1e0e498c921419984a2044407195af022a0664b5382ef0c36185430f86b7269e0dec78b85730bea4c2a9a7c2512c7e5bba78bc2510222066407196a70d6e185430f80df290a631416696110abe0d640c2837b07021de4a8b826d00320c641d183e52c2212644f9859d0a1266ea0ccc11509ca094408880e301c2037cb1f96112b5e15e40cc818f2c0601149f082b91e562e9630991ef19150d36b50961717490666128811101ca038c070963f2c2256bc08a84e706b206141bd838105663c5c3208199090609b400c934f204e66f4907834d068a5dbacded5af04a2044407181992c22157c97796e532154d3e1f29787107a20c436a920f269d3c5e128811101ca038c08a84cb0abe3c5c83697ae9e2f545cb0895af0abe139c1f297871e2e483c1a6976f25a61674cddd255206d5d3618a8317223b00641034d97a24244a428d911c96b74f94020926f23123b1c579926d053204a4bc3887110f23994313884b2c0e5d346cb4b5596aa4b345ad552baa561d22977caef173a30cc62492ef1885407e898988f203d3c5e3228f16b3733314b918d129d87345cb918cc881f305cc07c91251d86366acdbc26f001259149658c8a970b21245c28024b36b1f4c34a59b3acbe1c442bc554b8c26552ab40c8012d01667e5ed9723177964d658b972316090e6e961903683331ddc273863d033264d2053c0a7073650cc8a54cd999b22c2a9a7c579269e40e42ae4f1790723c5a5b1c12f16c56406bc78e5ca2eb667c7c751739b6245d48b9862f22e145d6314862b22e9276631789d8adb73c14b6d8adcadcb324c95b8fd8adbf030406291a89e0b0efc1e58b04991f0d6c1b48c8e9db73c146114bb382c6064a5a9c5a31af52bf6b6f962a87772ecc5a98b1d07762bf25d9cbb317a52d8e5b196e51db55cd6cd98b7cae37640cb8642fba87a0bec7db971aa3e318cc8f845919a322c64b9a8d12826b04d42c84b2b90e621a4c804afb95f6649a2c8c0a90b222caa5bdcb7b16f966be31599aea4c766cc4099262b36734543388d12b363283c66459af8f561d92cd6d9ad164d2dee5bd85a315ad66b62b28b130b4634024d6d0d12222425c4d69014b357434c837908913d2434209cc22f02725712cd4d04520b2416c4f49040b1ff6594c7f59a7853e443acd2cf791ece668e1168f90b34322342f6599f9eea3df47c889e91ef16676a679570b31b431ccc690eab33709fca2c59998c5a108acc1c6d519bd657e013998301953b6ecaf8edab32f416c7f983292089665680890930652442acc9d0e72216))) (q (ReplayFast.packedGroup 6 0x22947798eab070e1f7c983970b04c93bce2bb804309d206347798ab522b21a2ca61961f31613bce37a98831d3b1f1c4b544698aee010c27488a503560fc41248203040a030cc9c84871b5611a46388e9d156911a67798eaa81e306ac1f88249008611a4237846b2b7e080c0c1814f02a2449497895c5014a03c4274806304e94cf6452896b0e4e120c0a6523f829e05449964d578b3a355a4e2c3851389355e2bb855f00862a8467c90291376252c99e8a051979354e17e905e982b16741e6c57700860f34550923f19f10f361d483c7079a202461a4abf982a354c6ab8e87157d5bbe3d69186adcb4f9c77d4ff79fee33f2b6fd2650c76389cb0b47698e6a1da2b69c221045e475a5add43d29262d6ab41c97f237145ae00b934c8aab45ac2aa567f844208bc0c951c395562a8c2b28aa6857b32845e38aa1180e0af4cb54877ac6621dc8e1497faa2e37b2321c64312fd5946aa58446ac7f0aa45eb4ef98c6e3be2af8c3212be158f63d08778ac2f1a549708274ac230cbcb1756099086528ab00c63d2f6e5b3c3e894a286a360b41a855f980865eeaad7c04315555676157805f2b3700dc045554d82fe5532accc79331e55626021814f173555360219936aa571204394551385664912485c63b05661964ace46c98c621b22216c42d0c26606a469c0911216234c4ea9291017a0ef4ab554f781523cc2840c6a10d3e4202638c0372caa45640868be8987707e40be8171324530debcb8bd296b318dc3e994f72631276e049812713b64f6a344c89d0d061a2463841cb83962d624e1cc3b184e65cc61c89c3186d53de41b882b1a826492a77d661052a09d2a6fd3271bdb0acc6f654d98ede360aa55d7b32f6940d6aa5864520690bee17d8850a8ff0094427954b0c8a48aa5c3cb8728fd5286424930b0ffe1ff46ed547fac8e080aa19c25104714e6626d95f4935326a421450f7b286664487b534fa15a3efcc7a909ca65b5714892530ba3d621225e2cbc51776298c80e8bcea5df51ac1778748a56b1f5ca3f41ddaa12276cab540f7842a03dc0ee4553845e154a8ebc0390325020695880808c47188c8e38cf8a31709148d2518981064eea1a1c6170c260d0a8a9c89f0c6e20a436887172316649245bc417116d453612994a09b2309bc0048d9093df42a48008fbf213a42144f790ae9dbb3b7454a503f84de51620a5c7370242052a270c4e125193e8e3bb882d2a553dde26d97ac9edf1594a884f6d9a26160c6624f5f8b1e125491387489e370c5418b802328653b26ba9986c96d72274b3186d516d53a164f9885907c539262738a588117010c0454ded85520ad413a4c99a35232626cdc151029e009c9fd8e4881f305cc0a8814f0492326400e80a31b0203e264cc2d305a24bc46d547f7955602d458d4397872e1bfc3fb9650872f544c64c839725c6336435794852d4e00748ab84c899b303ac4284c998d5e388cb154c298fa637b25bac3292c0124f681b893d16e92e962e6820896b754c4aa6829696132f3c53184d317992bb667384d115412b4600c801f01152ad602d80f0946710f42ad45498a9208a409c495d99f632f467391d71541241e45085c70dba45b2425c0672405037667680dd181920367b690d08f6f1734012472f90d6603a1d0cfd90742324a35ac6b705a119f62468fa28a97330c1e28b16881b32f41e28b10872f20f44189982866b2c2466c42a3ab8223c43a4427b840657e2087c10f101909c64f997c71d91096651585ef2f2509462a5891c8497206478d911083db442440b910a821718bc314910e8113193c13d4085a7c61ad4424404383da022498d8089008607b40a89245011207b404283f307de53bca6f99008113010c0638089021508ce3e9903e83db07b404494db010a07b4044951729ee4bbc73241ed8086031c085d5af010b010c063808481bf4eec0c94085810a389c021810b01be5662070c1e50e5d037e02180df01c24eec9c6410b89ce021408586950fbe010cacc963f01be03847cf419784665092085c0890086566406f80e12776010c0449599010a0acc75540c19eee19f2042d63d0086031c08a80c101090396152926e810b010c042814f02a252acacc408584a25d6c02192b50086039404285770aea010c1288359070a05e43ee87d72da6157c021825109ce16740f689071c424cb423e8b3d33750216128975b0086094404292cb2dae17bc12540858086021495a40e390da21d44254085832e05e42af804304a2139cacc9611010a038c125859d0bde4c2c24185cd08fa042c1bb8e091466366c27396a328965c6a085c3a906b2132c085419780864ad41d4838106b2157c265804309ce5844042824b0b3a17bc24185cd02173b0c7b796a333721b1488840e59d565662060c0c700850216b0892b52af2092a021c0431c4e065a021c19701120214072804301825364c8640c1832e0224037810b04a20394021887112ba3a14273976d00120fcc1fa83ef081a09c42b380c0832f042c8a680438086389c08580e504a2065c02193fd15d904a642e87b6808758f402140c196ee32f46038ba519f20a8c63c40438086042c12880e5032d010e021810b24de0452021c10b01ca09441c0838715a20e5c0948043091a25fc23a848b0182190c12c802531a24624909812d2ec63d7a094caed01ca0e5c56880af070e) (q (ReplayFast.packedGroup 6 0x4e341c283870492508c0d582f286972aec9ae8a9885e74854133926f283a185cc3898e331160f5cba782f928350b2eae78b6c84f709ec1c395a284f703040f5d7e12d3d04e647f976881f306ac596839e81e3468475b40c989820bbc26140c187e203240608901101646e2060c57501e20304124896102be06ac07c993930e20fc479385c31b26032409c81eb1c120f5c3e98ea910ea531c13d997108e249545e38d5719fd09ee3ec868116c507ae3e387d90fa60fc4c628399072665c448089ff0ea61accbea8700827315d407880f907e206ac060824912c264e4c3880c932621f1c3e98f270b86364c0af8ea9292604e416582c907320e4c480875305da39ac6ed86550d8d04e656c82f2819306ac02180c107e2367c79880f10aea15dc06487a101d6524c09c979d299104e687790d721463e1432682a11c7e04cea8b90c6819306ac07c8043049203044b0993930e20f5c7938e0902ba057c1f88d9f1d523cc407885750aee06ec064943d1c9666dc1a59727098e5b94bd594c92a2e628a064c0c904ea122439440c985720ea42af8133318a65c4a6480c882670ae41d4855f07e204cc09c95690c3a5b948f5974e8273563c064413390ea62c409983a681935d24b7140c181f203c42ba81ab07e2092406080ef03d609ec75583870fba1f5c1e684bd08ba63149688d4327ee1624101820501920e5409c43cda4de49949bc849484f709ec0f580c101d203bc07c80f10aea06ac1f88249031a0f3425b846710d211a42609569085a186c24a849105a207fca4a446981f2010c0f580c101de09242ba80f101d209ec0c683cd096e119c454886924f61f3c44e85770abe06acc629495074e141c2c4820308ea2afc92a8b0908d233fa2c4c47124aa33fc5e38c1519f512de0d583f1290a4fdcbe39569098211ec23b820288cf03e402181eb018203bc4e280f104f606341e685750aee157c23387e323d61e34c12927b0a06130422f98c5257e4fdc323925519fe2f1c234caa119f232f467d92fb12b5119e0f580c101e209ec0c683cd07e237ac6a0880327a50f3643d886d10ea1bdc37d84bd05de62c4b8c9757292a6674b36849484f703e43ef8e271d5507ae06080f10de63a74c4340c187e203e40d582490182080c10281eb04f603c4a45872884f7010c34587df18e23aaa0f5c24901f206ac060820507ae0f4c1d480f10aee157c02194c904f663940d580f904920304101864303d509eea64999f299266e4c99895c83d715dc02194c9049203e40d580c1040a0f5c1e983a9040602bc078855f178a66e476186c525b625720d7c7d90f8e58a2060d51701e206bc0ff85cd0b8615d4060983d0a0614147f2861f0c2e535c2c494972c5503060d781ff07a60ea42e685c30b3a03e407885770abe0fc402180c103d61b4c36c9151267a21d437a82ef25be3d64a638747061e2d7c92a838724c6296a0f5c8a5296e12542c7956d1cde2402060c5750aee157c02194c9018266e476183cd0d8a43c4cce9254835f17342ce80f9045e03c42ba81ab04920804057848b091e03240f592f1035e141c89e857700865324404855f23ee408c5e29145229266e4761851d079907ae12480f903560804061848b101217342ce822f0aea15dc2af804303d6625c55a85071d560d641c387df0fae24f207cc0f103560fc40a78151224a4bc4ae284670b8607ec07c846703f617342ba80f102a206ac1f89125029e4bc4ae2827b030a0924a4a8c3110d22cb438880672e364eecc0380a5101647ac57a87a9092903e60b982492bea03e470d94850c2a6482233c57501e205440d583f1224a053c97880432b8a09ec0b982492546371cc4b80630e222cb43be861f01f109ee0fc81fd269a0294c6297c508ce188430a94ec81e306ac1f88469247e1f2c1c381ab04923bcc755938507a603c4a7594e3090211f423f91eb04f503c623484dd049206ac9c283d319b20f5c1d48ef30f960e1c75580872b8a12dc265857507e203c410185c329ae04e41ca8deb24aa4842078c24903564e1402184691de61f2c1c38eab010e571425b80ed01d208bc66c84dd0aee03c4265857503fe121c42c8abf32be535e2818fe50c3e5a9a55fc04307a60f5c1d485750aee157c1f88507072a37ac92a999f157e33ec36290ad25f715dc1e686c52e4a444419790149de733643e5838708d21374265857503560fc412489611e6264e40ae8e0930e23c9c1d483d70b8611f4908850524aa1f4c77d99b705713366234857701e215d466c47cb88d23bcca2c846909ba132c2ba81ab07e209243e5912512c264e40ae8e0930e23c9c1d483d70b8611f42829211283a4952908c5770abe010cccf8d57157d1f2e23484cb0aea15dc0d583f101d203b425b93bb25f63aac1ac83850f961f743eb92d12422200cc1e94d7090211f4adf54d7a4aa188a97dc04303560fc4124803b17d13bce234857701e206ac1f8824900ce5acc1bf8ea902c203a49348f9e88d315dc0d583f10492010c27488a508d2060c0c2814f02a244949788ef32bce09d403392fb29ae4fdcb8d55e788fe2bd4a8e95b09de713a434582b909d21a2c45281ab07e2019ca6b95e727ee49f49e944698aee010c27488a503560fc41248469090611f42e68ef312c23cc47548d9f02be09d4b8d82951d4a66dab8dcefb25f13bce2bb804309d2) (ReplayFast.packedGroup 6 0xb745c487648587191c8028641202a403c2938faf234e256446b8c5703ee0bf4b8e8c651ffa3f6c40a89092c366194aa041f78c8e401480785270c4e190480a87ab0eaa10443098fff0e6e53a4cd78f39064e0c8cc7b880f2022400c5808faf234e253c4a891d1139639147f982a50d9e0a946f3921504ca3a241a4801705c60b0c7fe82eb05da07dc6d183e496033ffc39b866903fe599407280432df211e45808f6698cb5c747fe8647200a403c29386270c8240543d587650e6a403491a838b12123ebc93782992ac529260218096911718949158db7109d06f600f8019011503d604886311492104435081c7037a00ac8e486c913ee34bc445894f01ea474416186e90e26279410d811f009e22ca61dc11d2b89308609087372bbd08d6b418f34814708d40514c15858a553243fc2c5187521e6017940485f703bc17d484b90fe212a1cec879073928ce35a93948c932284324455390f6154a3ccc799146507be1378009113e61f201fc03f019607bc1628e3a94a3091c0218a5097ff0aa48dc4bc58c5236925b5d21b19b92d8e269991696630fcc598434590f60d1238ad1610e292d7e40098bc8e9f1704cc0439d8e9e0e7255fc6592f791fee31b87fa952718f4c8a4a578086295a1ecc32f07b1240e481961887670ecc9c74441aeae1102378ced326051926400973c8bbb5a0c39643a786b62a2a106cc4918823afc267973a8373386c168416b870e1f9a034c069272649a2034ca93157e1ca42718a0502d615e49c9926515262afc4b486f104a60834379819100d205740af816b30764e4cc1788ad260e1c0c1d381b90bba506c4b486f30e0649bc62b924924865cfc03d904d0c9238622eed26f28364924921829f331e144e16d904083731c0c5a39229220249bca0d81b90a2614a45158f57219106e681081b9053e663c8208fb520950e9e8868f8f20ca416480a904d053e358c9559810841b4e4cad141b99fa241e489b90ce82d72a4c55f896902d64e4c0dc416b915a2afc549816b12d2058c9c986f329724c1ca79825309ce51742ae818524de099413380192e16185c72981ad041905ae5498abf02c660ec9c994b92f6a22b498392ff04a60fbc0b582a30bba157490783a72cee185c13345dda7262a4c55f896903731bccacf8e3482d72a4c55f8969115a094c0b593930de61bc4a5c94f3140a58145af81b92ede17741328267283a006430b93e30a1117761f192fe83732a4c55f89690de638d400e801f07de094c37885dd03724bfc1f18a93272622b4a0e93e296bf5174a5d92131c692cb6919931895b3356c0058a48957f59a4a794a93a7264de252dc819173927a6448888b1a392716357948705a263148b5490584aa241249ec6dd181227fc5b547af8f5e1fdc7eb49059d06493a2acc54d01d5155e8c98625050e0c62223c5590aae198422348cd8492631a449c3a904122b7a441c8831126225466148839a2a226c66348719986134c662485399ee33fc65e957b1621206653e80b515dd202e0188d69039e003c0a247d9853e5b123e5c63b2c7d1ea612499b68f1b1234a95474b80be0a9c04546c78a7a33d2359c0fd2cb91a2e6f3851d1cfd19f61148221040516268f7874b2cbd092e34587d90d0645b40d741fb8f5a2c9a0f6d5312d4903e68f6824b03d9027e04f91332281027e04f91390a3644c204fd1950a2e44b2033d3e10c2a019cb7c809f007e562464c406781f2061403341e3ad4647dc894406783f603e4b1881ef03c64f8493782c52362019cb7493ba83f7060c07cd63124de03e4061918881f358c40f7803f01865da4b1893e52a1607ec0fc80250b1249bc51b838101f22f8485c4589807e16245cd81528b13030c0f781f903c607ec2af93e10c2e580c937950b2a2e4f94162803f2b124eec09c918900ce0dec3be8b8d0b11195684390c10646426a321d0491efa01447be90bf2162180631896c48b1f07ec0124589a2ea5e54cd499ab29620a7c84a910d20f227a4887448b984265da23ac8a50fc90b160578475058a11e424595072aaa39949f2848f1cc23a8472c8e391d3239c4319838d102e3b52162c871015e11d424593e504460b1430095072aaa39942438e611d4239647458e391d3214b44f444cd9d42146c73f42c589160b1423a8e6527ca1334750851b1cfe07ecaae44cd858a02bcaaa9507099a39647308e3913d2123c74c44cda7ca3a82162c0af08ea555473282c527ca541c245804310e221e442683f107ea3a8472c8e8b1c7239842968819071a27a465b8a93197248e45ff448b815e55542c444758086163c16293e508ea3a842108879110608d4438867d0902122ca738e79120a3a2c40a84cc8b1f21c4111848132250b1644188712a320b1401f9244858b220c4388c651bd9000e4e489cf23a22334162800300f51626a83822b07de07e4bc344c3853e214ca6e44c1989a30941b18c3e897b0fc410e8229035665e225bc625050e64fa238c8172ac511a601a930c88cf18f48a99954835f18d4be381af0d1910b6b8f86370e8a4b7a1e6c88310da21ec38b9628873f22ac98b4399a0b241047d9961b20950e561ca852f0a5243fa1cad00f0a42404213dd089200a0ca486940c184f60304bf042f3b19a3bfa13dc0c104f60bcc3f3961f03290bce1c3926905e5028e05192ee85e7030413d85d102ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195483c92430a25195614c8265002e099c30a95a32452507403b971d05a619545c4972907165792289c0f52c3501de14c80772b4648a203bc72505320a7c03b926f1f6501de39e868b0e4a0a649329281131a280c4ac88cf129e18b414f89bf25364de482c807700e208b482285130246214c74792351e1a4102289c02f08220a6445989db04cd01de14c937920b2099c1168077208a002cb8e85131a5d276eb8e9040937f18b419881cf15cd2636392898d2d6e26fc91485330a52147434591010f82214a4dfc725131a5adc14c931b0d16149c0c29100931b0a8414d905690a7414487c47c18e8a3c7a392c2990e4a1e0ea0e8f908e4b0a647c692651efe1c949148533196a0064020998f0f823e3c8d3878312a6183c39887370e6a27547bc8f8706360e2c4848f751d1e4a6c3ecc2dd11811f0614c93788f073e343929229196a0104cc782991ee249947bf85330c5a1044327825d234e253c4aa89530236204447e89dd13aa3dd434f8f832542099c1c58b751ef25c7494d83310ed51c9614c95a28d173e44cd3905a8cab41147bc829f21290d0e152834304d5133600486350f9a1f043418db72eae57b2064d493318a0322253c2a925a91286b6d8b9d18660f14577448b9bda420c16b8ff0837300240dc43ed8106063a105c4d119f5047e26594a919fe132c08f848b04aa132c08f93cb0b7633dc1fa820b04aa132c08f93cb0b3a5c5c2b988ab2f5a52a4010804315be0fb4253888f0941129e1058cbc89430684a048bc687db1fcc1f6804709962af453a8ab714ca2a644448785047e4f548be93c31292250416d86bd127e48dc4e0937527d21b842268aaf0e4a2afcc2143f580422c42105c069023f010c265820b3056047c67d83f515d9082e0108b11099652a467f820b27aa32f2105c4a3023e128467d820b094d12864a189eb129224fc47a894109965eb4021804703421fcc2d493730b0a4fb422684c51a4e22242538a4b19a234941f383c91e8a1284a3489c10f0626fa253c04315d9047e08f84a287db0f9c1f68c02823f132cbd694a90042010c67f8c07162233f45178cfb07da034c374823d11122bb42688dcf03ea33dc0d087f3094e32f44298adf26d245f49df940712922504059811f127e48dc9b9865100aa069a253c4cb2f5a33f44448047305633d43c29451138231e4500940b07524a7c62144a380862a82245c8ab0dea1772234c8ab0bb90fd607596d487e7640c78b80b50eda2c043fb43f1801258021f7c04329910f7e73598b0863b020c0438eb8859f23dc4c642cd89161952162d0ef214643cc728900a853b43bc32690d684573e3c886911121f661d480a42238f5a405a100c0930d3e4bd20d3c41501265852088c53d1d6d0026a8b80091cca069c0888e5d040255546e18e59058a379c60d95eb1d4108060d38009022239747328201166e3632100c1111cba069c33483f307de08045d78183320d080600481111cba0a74750950d1cb20cec05781a71cca18b4111822b1bce0c840908b331d160b3434587452e0e0804aad8e60859b0a74750950d1cb2044472e832100120cecaac429d9cca00cc0888e5d034e18b40048307053a39644e7951f1ea6255c34584288223069c33481110012069c732862d1b1a01443ec4111856206340884231808613a20d3c231034e399400483f1044608ac1f983f51d26398471c953f1ce24f24a8382cf059a3a646e1861f00460b7418e8e5908d20cec72e93fd07bd11a616e83f107e60fbc5d38ba9075e0ec44ed42318462069c7a9800907e20fcc7498e611cb2128c1c68d7d1cb90f7e1008add196e379a118c23109463a4a118c2310446319c74941c78106021c01341a79846379c74983a9001209bc1f98ebf0086069c0e38e590946397471383210676363413a8bf301fa29da0e3ce6507e20fbca8f950d1cfe133475081230c6647a44aa89dd038e11a41ef9778838f0cbc2518e5c834f3afc6f38e65034e3a640e38ed52a3e129c73f4ed59cb2379c75f81c7001208c41f984a31cba0c8419d8ae91c4e4aea251c2b309453afea0b8dc29847580c7494c1b8a660892251c23104460fcc1f793fd1c4e128c1c44bf387e60fd41f78bf318363b246114eb7aa6e540a41bc82b106e21f274ed2df0dea05a4c174e798a8e3d5a737d5410172023c1724e4b864653a2704c05130221eac7044e3b8086019a70cc04314b138269558da49bdb0b6416e8fba9b4b0a7c72d4cb9806a14cc65c414b805a052a6d1d37d21e5367e14f968a9ad319c45c1476b85ba1daa6abc0311aad356e24d849909ba57d26abc02d006a3d8266ec23f2ac11dae40b862f0ed533663d59056997347c4a074cb7839e3982638d04918cb18b4b6c4b89a21e1cdc84a4b018ce22aa21fec41307f91b3e80182d91ff9130e042849885cf1ba4173412990aa04a223ccf7b213a427c855946100a61934b2542c38996010c62697ad288907de8078647200a189c29393530c82405480787ab0c8e401429381f70586130cb8e8c6524de3ff44078815053240440ff83e308f20e2c804953b129e25448e889cb24ea1b1433d44c3858607dc3239005201e149c3138641202a1eac3aa9003102e18243b2915f0c1a1cd4806920f1cd20ce47f984c31ece0ac493742c38c82405480787ab0c8e401429386271f5e315c1619003102e) (ReplayFast.packedGroup 6 0xee6004889d0f262ce443e88851092110437b8dc715c50e76004889d22960e74b6043b382c21c4482f8393177e561c1d995e307ba09241ce94b48767417c45482531c4a3aa21d6c37f2b323854193c3e501820f7216ac0092b8e620215dc009049235b4047427d97ba667a12bd05f06fe1e4c4538577143e1f94758830f319d086e1928327202d079e004814f02a2079c996420b915a17720fac0091c36327208ac00904923cb2076c42f0a85031e09083212b6502f65cf8ba30b5a167c56e8e31174101b60368f8f017a095a036c0c709ce2a840368f850da62f1c076848f091211dc7ae8f7f1f0602d4a3c8b11129e172445a8cf9323a133c711995681db031c5e386db19fe139c550806d1f1603b458881f5016a16bc1e88f5d19f23df423d944f31cd03b67c584e700da3e14a188cf9323a17942d086f31f1233dc6af845d26ee459c6de80ed29fa5692063c06d1f0a33ec0638f5d022a2a842698cf9004203ce58880b5178d031e2468f7f091e3e2c06388b5129e10942118f670c4e4f82063c04300da11ec7c1848f19f63e145508aed04161314a9c89c51ee902f603680c719fe3e3c10d806d09ce031c7c280f3114a477c05e991c84af01b408a8aa10d7a3e1405e8cf904fa64742698cfb239e2294079c7772d463e4205ec06d023e3e12036c06d19fe02f407981bb1f1e095c67c85af1f1611f4242846b0b9e3dfc7ae8f830af651e4049869f2ef9095e0798f8f00da33fc271821b99f603163628bc680db0024265880f017a03cc0dd8f8f00da178c27284e309b622842e38aa119f6339c7c5823d2516086c46c8f5d12e612049ad8f7f2a7625544d585b30af615f47c38b9b2f5228d46da406d81e63e3c05e81bb101e33e410d8f5d090211bc2428f7f243e3e0c7c584230d3e4b0c2d1894f12a620044f9846310b222d44ea822704523284a938453024e1a5c1dc8f75093a1c0c7be8a332c8e4fbc274861b0c2a5f44062934700da48f2063cf8504ae2c4401080c704f9095e7c294a9001206ec0578cf904fa139ca1596dd2eee2f1c9b88e2119ee4b0c12b81a11af632f213eccf9154264742698cfb0db6227c8e7421b817a2f1c05a84a281e702f40dd86bd08fe120c243846d1efe3e2c7ae8f8328f207440ea894f1ece22d40798cf9258616bc2d18cff2a4e1d3c7ba40f389ca138c26d919d12b902f6079847f017a3dfa079cb1100423e3c58884cb19f203cc7c5847d090a11ac2e185cd1efe487c7ae8f8319ee33fc2118093129e22fc45a82452b164d64a5240f3843633e458884cb01e6168467f8bc71f1e0aec1d4827d0f6d0aee92c8cbd1efa4d94b9183d71282157c6508c43126e5244a3383b3180e31e415d8a19260509f616e95eb1eb903ce5888cf701e616dca8b89ab1efe487cc0640f384363bdc7c7880f102a4f4c7c840bd9622132c6c78d8b0906121c2368f8b1eba3e0c01994790126253c4ac8955117e22d446b89ab01e602f41fa8cf9048a09f42db845908aa223430586a30d4a127494593af09d22364381871f13823e343d291ba84fb33e42438f5d08da3e0c04984831f161af4265857b0b4215f467f8f872bba496436d9185093a32f467d948108ae328435183ad31b1086e13e8cff04362c442e68f8b2a2e3dfc16a846d1f0659d467b857d1f0e4e0c28395bd33490b56004827d19fe086c58895171efe33e492c8cbd113617347c5824900862a8412284cb243e108c4aa89ab0b6e15ec16a8f5d020611bc46e8f83136a15f42f68f870abe364cade938c85ab002413e8cff04362c442e68f8b2a2e3dfc90f842312aa26ac2db857b129e3e3c67c9259197a226c1248043154209142658a31145e33d46c78d8b015e586c24c8f750d7202acafa8d5b264212c467d8f811b263e1c277857f0d8e14fc37193228437086ca8b8f7e843709f467f8cf900862a8416a8f8b2e4220042d184f108de11b422e8f5d09d20744a3c92051ece253caa48981043513c667f8f8310b25a044f995910c3e1d147c886330846253c45a95272c5a3dd216ac47d090a11ac2418f7f1eba3e0c7c78033016a569a13eccf900862a8412284cb04fa16bc9db8f8b136a11f4242846b090623747bf8f5d1f063e3c945985e84fb33e40218aa1048a28bc67a8b1104fa13a467d849d05aa33dc2d08b631f16390c99884f108fa11ac24180d11efe3e0c7c78033034d0b560218b1104fa13a42e182d524f61174240880522ce4ae4b5a42d580122c444078043049209f4274927b08ba20148b3891d0a0e4ae4755938d2ace630213eccf900862a84122888d099613740348ce7197a4ebc945977111ba03044a396d11941086e7c3857b295e55d4b128f7883ef507c16840bb8176404a0e6c005053249a20e1cabd1aaa134c6a8415baa7e0b5205dc1f7202d02e608e9610811f09246cc407780d20e22002c29900ee00149378fd0800b01dc14c800526f24432002c51325361c9403b905700a23a4474a829924ca4a044c6802f0c620b748d3894f12b225544a991b711d6235c4ee89d511a6202c914924d2636185c34588170ed6230430383270c16183c34d869d212a1d943be8891067209f400280fd0e75001646b80bb000a39bc05c81c3039a246c48c808f0436219c3c2815a8a2702bc03b8e911d2a1c9414c9265250226349bc910d234e253c08d95a32452)) (q (ReplayFast.packedGroup 6 0x234455f8ae308a616cc3158af315da2cc42d9862b08a62bb45868af288ab17542e997ee88a72bcc2ec85d50ba637346e98533090647a46ee894f12aa046c45a89ab0132115422985b51b7e023434c81d305a6372c1c5839316ea37222d9caf316662cac6e68dd31bbe18d438f848323d237744a78955116a26ac04c85b31b7e203cb154b2b966617542e98b2b1dc62c0624191e91e422c044aa4b338a662cc629884831de92cae586863312cd2c362ea85d309065fc4c138ef496030744ac94af39baa3c54774863315db14cc4b34ae3957e2344751847f0c7e375478a8ae309123cba571c5d50ba65fc44b689ab29da37fc29897ee957f11b473d4967afe2259ca964ab78c66503c94789510c1a4752549c1831b5d29d6a078433a40210ca3b3c767281d16ce2ea85d30b65247629685331c1523462438e7a8d87269c2da44358bb2175c02984348b17029448e42c18ae649fca2e8255114e45dc2c597ac812b1ba406986bf0d86174c6c3933124a600ac4d79237126e496c17388d52a120144a6888d1012a0b020cbc1970eed14362868c3518560ec46304a4ba6be1742519d8a92de63532518c2432e6d28be4558726943f05440b7811481bf0924117805b01d2037a50ec0870106045250cc0110889285e4a58c9a93ff1674a27476584aa3a0a36bc163049204548eb922c8da31b5c368876493e7173451a4993877e2bc2405d4030d49065e0cb889f1015145ecb48993201a145c80b49db89c65bfcb4349c5903229f46198c4b203a31024dfcadd047e08f45304939988631e467e8cbd19ce33dc67d8ca10f0e225449c4993b2d2146429890fc927b405c3d690128013002449e4139801204e20d7c009035d119e004846684970024125498d8012285a48ec00929ed24060048e1a91ff002481a48d980123e8a469c00916b1230600491528aab00242aa42a380120a8a45fc009185122b60048d9a81c3002407040a78012029a128c00904a1222e0049978910b002459e48818012455a433c0092abd214e0049880906f00246a1480b80125fea402c0091e79135e00484d68ff70024c8f47db80122f0a3e8c0090ff504be004812e8f930024af647a580122caa0f4c00903d11e56004987a8efb0024971472180121c823b5c00919bd1d9600498168e93002464e473d801255a21a2c00906891cee00491248e4b002479846f7801257ea371c0090f291b1e004948c8d7300243e846a9801246f22c5c0090b151a9600491ac8d4700245af40118012004234dc00919451a5e0048dea8d1700246db465f8012369a0d1c0090345195600489008c1f00246c9460b80123622303c009181117960048d6c8bb700246a045b78012336a2c0c009191515fe0048be88a87002457945418012477229fc00913fd144e00491f289e300244c944ef801223fa02ec00900b913960048880898700248ec449780121f22240c0090fb5115e00487488473002411c442589a65c8a1fac1a116a50f7e45584e30b764dfa079c0f315410ee600494328767002444f880113fd0eb6030959a85ab0b54207428f851e2f3a16ac2d5073b0e049bc42d5aa2e0b5412d937b09b6171c4578381062349bc132801709850b561c0941c855f08bcb9c428f816a2c62144c20700860a24c798a1d06b20e1c1c2855f0aee0a3cae58f06851f48540e6428985120e1ca0e42898ee20a24b7382668513602c1578009040e22743b8876f041e602c6c8874927ce20dc40182890506099a144cb0d05120a3c136808727ca57ac963867920da2b72144c015051209aa157c0090ede083c2bb8771113a081c02188750cbe5f6494a839d111613a479f85cd002a0074af991b51ebd083e00485da840f00243c9837f20be1c4410383ad31e61d1c2ed820f00861c44103837f0f260eb4c058575287a15dcc79877120be1d1c3d082af050e12dc6c886f709d2532487890d721de18a472690ef05323e14a8b95eb1fc24aba157c711040e0dfc3c983ad31e61dc482f8747301615d4a1e8b311d11083e004820706fe1e4c1d698f3113a22049d68a930e4d081e103905f05aa397c2a04207855e202416a8be120be48d4c19871106fe1e841d68311213642f486090b71efa50f431582a1041e42cc80192af2c4600a410342d585aa0c46524871085ab0c4416a82af101203047ec871120be0dfc3d083ad0fce15d485f909b217a43047be8507287a042c15090b72166083c957900300523b1a1d6cbff0e210c4682f830f27a50b5682f830f0e220dfc16a865f07be1aa431e862485ab0dfc82f830f05aa0eb41888b39114a4ffa1d6d57123d50c4682f830f055e1c441bf861b0c2a1aac35783a50452006c18893e125950c4618e938a85ab002482f830f055e1c441bf865b0c6a0f3431292fd28da24049ec92730452006c2c042af940a0c9c0048a0505aa0ecc0b0871120be0dfc3c9889d10864b8c1d6871707be5dcc188830f0b9638ac15783db1a7a02b47cf42d58e22417c16a830f17fe0ee470a840b27a50ee63888bff05aa03041bf879307ca602c16a80c10f260f941bf871117fe56640b094cb296a010c82f830f0aee0e7216aca0505a90e7632f88450ee25f640f79295244e13a424b42d580120584388905f06fe010c1ee83db113a1734124839d0452018c1dc88750ffa20b48f587ff05aa36246ed8ad12c89) (q (ReplayFast.packedGroup 6 0x5043bb955318c509c61db841e83ab011c01b87450b824f4c01b4047808e176473d84dd0835011e1db8e7b1306108401b804703aa4db422e84df093218f43d2827108c6164c1148b3b0e8a37e4264843b05f61544a5187c911522c0c1f083bc85f7218410b85d70ba632ccc108ac11ac20bec48b8c16887718f441a86d50d3618920eac047076e37142ec85d3164a02d40218ab0808f010c1db8e7b1306108401b85d70ba6011c274845d093218f456e8be30f4a07542c983bd0e8a210ca3886df0f2222a434543bd83b6260c2108dc51d9e400c25f88d11db107560ed8dc5039e07547054047876e260c210804710ca17642e98bd517d62f04534936d08ba2b8424c86bd2c810ede73d8037076e13741de863d08da120c21d81ad04e110ee01b83bd03b639ec241820910860ea435e83b709ba1d54023886510c2175442d85d31ace35ac40f8a0713c235d45f343bdaafe0edc4c184210baa174c24c845d1a150ede1db85d50ba6176469981db1cf611acb5a43b78baa174c2ec8d33035a260c21080372cea170c1db8594858314a478e41db806e076c3a282c127a50edec0a8498858300dc0ed8745257210ec1608453130610842ec85d31002170424c863d106a1b543b58df919d9076e229843b1306108401b81db2b22164c24c87432ae1076e21d84531a6e170c20f843b0b821674160813b1cf6371401b875510c2176410b821110b6174c1db81db11ea28244108d3909be2b2405a8bee876f10ec2e185c10582174c1db8c2d058210ec2e185d30b820edc1de8c6a887725ec160c0370bb217542eb825508b60b04a708d2b2aa615cc7418776858300dc12a843b0e8a4ae42b982c10bfe1dda21dc45308b604ec2dd8d37004256442c9843b10e615cc93f445b89b639ea160c7910581114e73d845b09b6114a21dc0370eaa21842ec82170422216c2eb8d1f164234c421d8caa88a7116c22980370bb2175c27984ad294e33a2279c021242512b68bb965088b712b422d44d5afa2527a256c45d12f5114e2358e7a88770ef49c844359c223d3c4688f24883f17642ea85d3161e2c5c6e78b14817318b421440998d56120201bd5170a223a8c2b58043006e02646e68ef50a62019c6f94099806e010c2b585111d4614b448e80671bb900de2b580b9006e00bc4e8804300ce15ac05c8037005e27440218e7b08a63a8c2ea85d3083e10ec3b38435116a2604279846f13ae47a47928f4f12aa02644d58e550b6a06ecb7c443b817200dc0178ea30c663ca220fc4531d46382c4d48e10817315ac73d851108a63a8c6e68efd083e3bd201bc56b1cf614442298ea3006e373477e8ef50172107ebf5846f1dc502e601b8d9d0ad63bd475185230a625ffc77840378ad63a8c01b852d123a2a4c2d940378ad2010c2b580370172019c70540b988a615ac7a78e7b006a17ec55f40378ad2114c75189a7006a26a46d98037095a3d1a01bc4531d4600d44d480b91eaa56747198037083e3c3c508843a883f39ec2b585d50ba635e4aab8061083e5d8c26a40b9806e3a8c01a89a908a61a6453a8f471e1e01840bb818d0312179476280b9004d269e2b4804308a6269c0338e10934f3a8c31997fd135660322b4cea3008615ac73d851108a637846ee8d7f0a5a385cbfe89d1134e00d413c88b52fe6374c04b8dbb087660746e885691af2377a55fc46f1e4126a631989a8886b10d4508d20123d1275e7518633085225544d58e7b0bf65ff479b8f211e1600447a049d19d4618cc28884531bc237744d4c9a92ff91d9e29985d70ba6575caa145fbac1e5fca2b5ce7b0a2212146e245119cf63a8c3b3862f0a2217ec01997f90852259c4aa89ab2ffa15ac78c846b1e6d1f662ec85d319f2136c673456b9d461d9c28885fb006618bc214895513565ff44cd894f04f21f644e8846b0bae174c2b58f4093a300442358f0b086a10ec6d78a491c591f6631789671ce517eea8b85fb1dc614443b384531d4617643ec8ef5102a5ff44d589d7142239044e893990c92117469449d19b5a11742ec85d31a451f664e885fb8a223a8c3b38e6708fa1764ac5896d13566012288cea3157e17ec28885b32a2e3bd2288c5fb0ece3a8c2888ac315c611f409687d913a311ac77147d98bb21a7cac588b513a24f1c3ec8eca95c72b0c571852b08fa37ca571c47d1de12b0e31785d90a66149c703812d15c611ac78e91c5102e2b0a571c2dd15874f1c76b451188fa144401985272ff23cca288cef10a223bb22fdd5171cce2b8c5768ea30ece18bc01997f90a6617ec5798de88bf717bc2fd8b010b9a17642ea85d308d6137c2e08f1915862cd405a91c4960317bc2e98d16887717642eb843a95e72b8c57685ef0bf604b40f3804502a517ee2ec85d50ba617ec69c4aed957e3a32571d517157e3a8c3b3862f015e114c5718ef5123a00ccbfc8f371dea12640088f0b030636bcc49843495c73a8c57185752d412b8e2f787631bad2afe751852d1307545c73348d1812617642ea97ed08a91d9e2298e9a895b3a8c29385d70ba6575ca0740118a8e12b42228d2d026a17dc00846998a4e1a62229cae31cce114c7518633304623446e245698bae174c3d58569132e66622d9c5271305114e2298abf2b6a37ea229cae3157e234475185d50ba62bcc22985b31dc614cc58046998bae174c3b345b39d46) (ReplayFast.packedGroup 6 0x111650a8bbc886b035c10387471cc5035e3a380d687af15343fd42f588be35ba164c1d120150af62cc8a52852721f4149416581a628c207ad9390325028e07a941d014503d605181651082210c9f2950b0411004600880f4852300449fc4263802223b2102c0111185080e00889c083e320e44168456817b43fc85c8bb7017906a6805829d1f0a435ca8189651e21059605195eb0b9a092405193e52a2e2dbc1cc82032d6a20e41c381a9283e5c3c47f40e78492240464c40e1931a1262051c5cd014502b684e90af19724002051c0ad01c2028c92c880f0376039c0b280250322545c1eb974d2f262e2c84e90af2002045c8424165815a10d2073c0ad086a02b407080a3004a4b4c1eb839924da185c9d1831b02ca5cac95d40ad81ce03840218021040a56d401292d307ae02b49f086172c464e8c9f086130c7607c40f2858109d2532487790a321e64234183904e815b56d401281f103ca0f5c14880e701c2028ca8b93e104c62b1424d84990c2602b425884f1235613bc8d84205913e5a0cb7095d881cf173407080a3088a28d410282f505ee0a0411780e7054e3e7a102c0a301c217341028445004a4a8415e8399049250045c342bd83f22fea102c2490b9a06ac9fb83d705920af4102918d27751116ada85cd086b0384051950b073309241018f270452287496542bd90063b920c8c89d2941006e320801a82973c9c1248191040608a450e40e1aa2e028c070880f03760af42e687b707ae0e64bc982b3056245cc14c837b2e9a628c4d698c12e1a052c384802f17890e6615e87b707ae1734a8b80a3054a0ac407083590532496401081bb099610d4bc984450abe0decba68398888b173405180e10562466221ac2bd0f6e173405195170562038492c8021327207a49c6979307520d642af84cb1c9d0c56028953c857b010ca8b9413002e542c05182a5056203842e68ba529160f5c37c93ef2f260af42e692592a2e038405182a52a162e941eb9793282600641588359053200840dd84cb06f6466418a855f073363f4c609997296209ea0a5d00521a6422413d814a8623141488e850281c355ccada87b703e2053c0a880e1008657142e682910042126424d80a5010a227c27442d382a20452051d5a3014509f60f880e0814746e413e843507ae4964051886b10da227441e883f24de099413380170032185430b82d30636490c7ed944b1ca25a34aa282491d12636c10140a38b9a099400c843507ae099c30b831b002e18541698613002a4de4a8b926f01463c9c969835709864cfc18840a3a6f227cc13e843524b200849bc844510664854051926f039a0ea40dd92431fb6512c934951724925e4c1cc849b09963824b7140a390e6570405182f8888b4de42e6884887f352ac59c427d886a0f5c5ce827d07f21e842228b43040e46e4b94951724d248545a0999705fe193c8448e3f1ef11116133861304ca00548dc81cd040e0a521fcc43507ae48d42239259177a008492c8043086a0ea41eb82fd246a38c42298b9d04860fe44a0893708890fe61fc936506ce2d2a229ca6114d2297c533948926c909f613e84472a2e099413397930032185c2e244478b9a145a13ed259086a0ea40218021169249a49bc91b9039a292c744855f29fe09f2222c3d7176a0ea417e9235242e38c45ec4435a6f21eda219c6db2991107e0b0811488375f2cc7d97b8852307e42c741698dea05a4148827487c3010c53443bdb13a0854a0443b785f6345c58b85b119f10beec74975119fd0b06223844484e3542c452877129b1085e28790b684230f1c7b141db97c230c47ec41d5b23a188a008c0111305074e316832b0a5e074c5734037ab864caa008c0372a16004201bc0111cf63a6c01b846f1bd239cc01a85fb090a14bc74640db8abe065204ec4671052120204cce6b0c6e44bc04c8624808f026c04e8724806f38ec008c0471cf611ac00887d91cf500464c180db03aa14bc28e8f411e6e0044785803704223d3201bc98303aa14bc06d8f410a3a3cdcabb803683ab036c0ed89831c16381c28a8e03002237dc10881d51c1d004602380111cf508464c1862d1b8a00cc219842683ab00dc0ed89831c161454701874501b6661470340db83b608444c1404783b6260c02381d501b6084629485211c15036e6e280db2fe222d44a794791305036e0ea855f008e076c4c18dc50baa174c7908dfb042e07442da89ab01b5075602381db1cf637144c180370baa174c0ea8f211bf63c740e8852f0b6a26ac4aa930f234e3c8c1608f2483ab011c0ed8e7b1b8a260c01980372fe225b44d581d5042217ec21a827105831f4c38f84671a8909c64c18dc512ce18b40ed8f4d08aa383a108cdc52fe222d44a781db130608441388e0f0c5a608a138c0471cf6260c2108271006d08460238e7b1306108401b852f04223d34138c8bf0fa6119c24c4211930618b4b4c41d583b6260c6e28f411c0e14bc22a4047808e16ec0ea80471cf617642ea84db1a4107560ea8210842f076c4c182c11bf508460238e7b0bb2175426d85c9164507560238e7b006e21842ec85d5042e084442d81d5108a136c69a917f18a5075673d80470bde076c4c18dc503aa37ecbf888b50906253cb968e1083ab260c6e281cf0a523b5a023c5d50ba6342c2e98cf903b637a413881d5008e170401b85d70ba6)))) (q (q (ReplayFast.packedGroup 6 0x3f2401982ee8397428c3aa86690a66394406b87e7140a010c0bb809730ee072a02ac055209d0d464628a0284133f2401887d706a20824a8b836f8936431c9bc87f92c120a64159904f0e065a2c87742098f8243a41a890ed0a32191409d90b504124ad4578832521190d463e090e90c8a1f5c95a95790eee423485a80a3064a2bc4164c51d0265073e7e4813b0592073c876957921690c168799669218e43a428e812307b2428a13bc63b0cb21a32131d20721ad06fe14c8055209e0aa4a8b81be839314eca1e41bfa1de3e148468321024204ec86385fb0c5a553c116851d21d64b6c87990e90e8a036419c81bf1a9e435a0dfd2f30a8e54c4aa884c481b342341908121218e553c09d92db045a43cc28e90e90e8a5c1c85a852f005a39dc06c814323ca2554a3040d9805a0c8409081c9037e073c06c88c71196046c499830506e25d2c1b740d980f601f4026804f05210156846832102420a6419d80551f0a00b402886ab118e01ea02ac2b521de423402a90f3183604ca02ac66906b209bc15c8055211a0cec190829929d6431c52790d706a2307a02ac64507420a9c82782b121460ad414c94eb218e147487487452e0e58f485a90c7006a43bc316908d1cee0cec09083210c9e0dc44988935126646dc08d88e9139a022413b8305028619d402a80d90dd2067c1c681c904c6246417243a18562428c15a90ef054e413c846961f027643ccc72822481af0ad4158813b0742035c16243a1ac3e1e8415382b521de0ac485190f30c560cbc2b590e90246147c3b489ed11d2545c86380350291032640a941321e102f6bc992c521ed02762ef80c908da214426d88430146210436e86d50aa202743b787410e8a49dcbb795910aaa02f204ec6dd0daa37e4312820f013a62243bc40c99086028c41a88290dba1b5424e80c90bbe0e84312820f316a35bc29f822908e611ec9528c93216242cc7e090bd2092637cbcc43a1a926177c0648843014621043b787410e8a49dc1d099591b7a315405ed76f2ee202f457d90b887431d1c3a2884301462104239847b074242ec7e098a701e5177e42193ce8bab458c26345d38bb6083a2c1c8290ba90bbea1c9435017109a61db8aa119f232f49d28cfa815b18d434640098dba1b54417883b001253d424184770b8e170442080ad2ee663c41778579325e09a4c9f42ef823262ecb2f40ad8dba1b544178847107600242418489091e171c2e086db008602b4420880f05de04648f7869b2d72160ca2295b522bd0bbe4078841108e02b402186db0b82171c23b848f0912120c00486dd0daa20bc41d94f505de4bdc71585df0df665c411785d30b0651149f0915e8bbf5324442858285df666ccbd943f13c65324177860f0b0742d47e490f3218e43a419698408013211c2418489091e170436d86dd015a20ec4178841101e00242c186070aea177c2e388470db6010c42094452c06457a2efd0b51f9243cc863832d30820c448744583908e1b5436e884131e25f9c5d780ac8013211cbf384830912171c36d86dd0daa010c056883b105e210400485df0b065d6454485cda91e34622c1d5a11715152e44b85e926821c32056c043108220ec05686d5108e1b7495f85cd0906123c23b85c70db620bc2ce86bd2fce1c542af85791eda1dac370909b0b06152c5e645838b06613c54a4715a57e429c82e977102c61dac8b787152f3e1d443d7905d0742152c26294c926a1197e5288a9b161502b6241880f1082211c41d882f0a7e18d4244865f0daa1894398915f0159197e41d882f0a7e18d434688471082598c48386db0cbe20cc37f83ef214520ce41786db108e20ec004848f0daa1224420818302fe05cc0dc8f5b1961202e3bb96a1202d0cae196832b202d09a601d82688ff75eb4a6447818f021fbc3ab8889040656523f0c73310211f7680f988f3315065e32d87d1032d0b261648fc88fb3186c30a868c8f6f3c9c95d476792fe4992390c6550a7e1a32160c4b505811be632a868c8da30a4c0e644058fba1012270c8ab09c11a4e3d288350bb610ea346c69312fe1a32355d1b7023654bca37407180e222ca14ac7db05291716b4188a50dea4c1c36985c5029a229436c87212bdd1a662ba92b08bff0f24c4f45fb8c5a5b2a2ecc90d2b19175e32c849e8bab20d422b45d3ad72598224fcef912fe357219ec96f093e0cf44af45c9840e21da2e2c6d118fd16d639b83292ecd1626b2f82870b1116ce29990ce8b3344443d6910c8b2b25fc3944593af6619522c7c21d2fed15ae283965f241d15a636e86d51015157645093aa8aa3521400b9412822319340884531853e3822292d0ef05423e12291c04527a6028c0a945178b2e46fc77d8d3e8a2b5decbc04511a63218dc44f88c12f4513ce02195ca8213010c0b1922d24fe064c0309159021113c65ce8c4f0d8a312a002d5eb191a138c24284cb114a542c39395b1146a0e1c452950b29721f842af95b1260e02bc0c684f101ca0012278ce4916a22df45c180d3048a4ea48d799a089bf1d1c9e944c3872a401429290ca80b7016c2644165981a059455341f582f607d225fd6a318f2310c65082ff213112b69bf8578855f157425a82ae807f05cc0bf85e5182a00fc03193ba88cf4fc424c445b84aa3aa222acbaf214d114ea6f8232888f2b3c2238ad5076a2da2223c3c115a5) (q (ReplayFast.packedGroup 6 0x402c8638035003e663404490f321d643bc31686452c42428c1778e4d209d0326000801f331a098c000801f011243cc064908d0e8e06543ea82b30a221a52064c0d7218e007c000900b2be243aa044c7550002402c00f90eb0112012493280c91f0a0364a8982a521de14c482740d9803e00043aa8089032a0326000801f1c4e302c3f382c481130004805801f21d614ac8638035011200ec71390ef0f5602e42da8951211a272c0e58343209e073472d4089a18e0004805801f21d614ac7c280c92a8643bc4ac88cf0112413c43c80d7acd2428a044c01f0002402c116908d0552491400a82ad03290006ab9808921e600047c2801f21d6431cad095430192256487788cf27fa428c43c82c8811300047c295b521e24c6c14c808921de4fcc827805115ea180486340898112065a04bc02b0c520802044c001003e43ac21080c90a1e04c48744001803e43ac71390ef0302428c04b931b05320a9c82780d7218e54d44e491b701b2000404483390676468484640d9803e43ac0c090a3012e4c6c153904f1c4e43bc06b90c72a6a273c4ab95b524a243c206bcaf5012f06048518e2721de43cc06b8323211a55cc04b40d7803e43ac71390ef21e61eac1ac986080cb18dc3ea954b0d19015605186de803f035c09980d9030a04c4a8b801f00aa0c141b740558a8e56f42c694fd00ca1cea00fd517218e04cc06b813121e60614851801f00aa3e1486b81490552413cad5856b2119052609980d7026243cca8b90c700aa3e140c290a3003e0a64877829d0f5a38fa06bc1332016007c02a8149214606fc283854721ae14ec7c2802d0532035c46381a904f20aa4905904e8293402c00f813300aa0acc3e090ef21e6545c863853301910366a8b80d9003e0a6402a8f85218e4b6c06490ef05520e8206cd0ed01b20522098c12d02610526099812d2a2e431c1b7852d0291036600f897f2a3a43b43e5845301b243ca0a4d0f302631d1429140d9a7fa547486380550a5a0dc200fd5170266052406c801f026243cc86385332016011492280d882631f4c24f8b2d2f520ecc34a401f8266007c0a480d904120064096816720160e343ec931f218e4b6c29990f3085a234a00fc05502660364283832d0032007c098812d07b2140c1c6857907be1a521c6c0d90fa60e321ecc61d0c3e185c9198437236a1f7ca77432d8266141c06c805525621d3491984370caa1f7ca8b8168841319642a394fd0886007c95886170e9a48cc75a865481b304cc19685470a0e4234104900b21de01547c2838d2a2e1f0485198990a4a0362196c20921de04cc02a8f85071a1f0419682a121450e36805814921e6545cca6432d841201540998645035214eca788f568413061498d814921460824182d0f3008a43bc0999517218e14b419690ec84134c6c87990ef00aa18ac02281331f0a435c8f0853b1bfa4ae20a4c14904124c9c8054209826608243a2864524ca1de43e9836e841304cc02a9517019243bc31d820900aa3e1401690f32a2e0c144a78279019243bc31d90c70266435c116908d0a0e14ecbef920b25c2413a182d40f218d0826c4c890b04ea5e9a099c13321e643a402a8f850412402c0229517218e146c06490ef0c7609ac6a5829907410b266a5904e841304cc10495170609082609990f321d2147c0a44133a1d204cc9f282c92015073e3e9897f2a963be20cbcaf5218d04ce0998299032e06148058645247a073c1044197826601547c290a30a4a0a6c3e9904f032e1d1ca1241978532191496a8e9d032d04ce09993e520150dbe02a8263819243ba099c0551f0a00b409981490fa6545ca128747211a0c8419290a3216a57aca4d836e829301548779517019104ce874812300aa3e14016814911ca232413190ef2a9e04ca131c0550bae035e1318f8480ab0634a8b90a30306402c8638e2721de00ec06b908d00aa43cc60d874b209d015685181832016035c322803b04d6393402a40d78306402c1c690f301ae536a1c6d0c70306402c71381cb21dd0dc682790a3218e3e14017940f12b2233c43c40c99f0a431c334837120160f648468431214614941c68a0312a2272c4aa89dd005e0322218c045218e280c334802f0686413c0e6831487b30dc48058045218e3e14501802f07b2428c228843121e5114680590c7140625444e5818521d61eac6d28073209d10c698d84a505320c5482743d986e2402c6218323071b4f948794371a18e04ec1b8908d071a048485183212a9d0dc68638f85140625644678669005e0dc4851852500f600341ec843521e50dc68638a0312b2233c3348371098a43ac21890d72482413c0e684f48863280c4a782790a32335c87443718276280c4a7898104f219a401790f306e2435c14e80532a0626e428c90e9130a1cd4218825d04be288c827907316ce0a946ca4431824612744c084312652023422884f921c11466334920f1cd20ce482781cd149d131632292b4871b0e3487990c71f0a507414c82a5074352c4827438da016423411690c686e3280c4ac88cf005e19a4920904f039a5722196c547025a14142c697cf211a43cc8518307209e4bccae2873a81b3036419d904e8193011431687ad156e461c725832d0192423485a96b121d9025e3aa90c70396402c04b81832b41025e86381cb2016428c31680430306025c03390eb209e) (ReplayFast.packedGroup 6 0x84b4d855f04de053c0a8804306c6045411495c500c6448c052850d2d4216acc1b8a4d259229e41d49418814b0cf460380a518a10cf612396a10b5660dcb448a4d259226bc1d487ed10be48dca4a865117e904560b9855f02a20084124873b022a25840d6828518325c94411415b807e008405181db2d360b4c0ea817303e6157c22a826f029e05440218c6b067a57140ad8115050a130201fc0210146076c16981d502e607cc22a803f0abe000c13783a500861ddcb51848b0776107c2098cbc891733245568d1706d2204c7ee8f9c883f0eec2d58413152a30048148245135e4b2491b885f0ca1104e12389fc8777330cc9e8aa683b707542af80a30042313467e8cc71a2a34741e1931283ab0e94124922d0775000e05180030eee5a8c857415b85a6429c0b981f308aa028c0a78151049257140d1811512c25f940ad87772d46076c894400388aa09bc1d280a3029e05440108043175e466c13f82850abe107cae280030916075419e84131a39122e6358ce106d235ca209c36919910cf662c8a8717fa029676093612dd5000e0218455175e0a149dd8151083e02940a795c5011a0e948cd88ad007e157c13f826f05a6028c3bb9603027600840dd80030826075419e8c4d0916511c2c285b532ce334c1e185248b6b091c1228a9c8b0b1af42c2452595965c8a245d6a1102e20549668cd2867b053c0a88285083e57149dd808d115a09fc24585252d420cf2292c285115a00fc2af828527760234b01813b0376149465e80430b5626241228a948a4b1af46d8944b254d122e01f855f0d7a580c09d81bb06d2091c2928c512d4216ac9668989091616166d892a68a4b091c1b4855f04de04ec02185850a1a29bcb5085ab306e5a244c489af006648dc292972e8b0b157c13796eb243a26bc91b8ec1172d104e0108c49004219da001c021168a157c3bb9603053204ec010804303aa000c28696a10b0a3f9c7f78f651f76091c54b84130c9a18a403e825f153a29c446487a7137a546a286ca81157a0da454c40038abe1ddc09d82450b0a301c0018817102a17a44dd894b1936334c19ec75d1869000e35e90811fce3fbc7b28fbb1fd218a4001881b067a4e7465e400380a63eec7f68d8703fa4c147ef848b0a1a0e2c0014585ad4216ac7f38fef1eca262402986292d8913062608c7506b60da464841dd80560772169c3a52c060b4a22ac3a52c060ae21ddc3a5004215e4bb88a3708a90b4e15c943d02c6053c0a8806b2fa2571416943a5830600840518083143e053c0a895c5074a3b4c9819771329d0e963bb96a3175e42ba0f9d1f51b0107a6090833b0d55075644d942c80bb323402084e700ba07cc0ea896301964a5c242848709c61614bda896908c60f941d28aeb2f1107561dd835909ce019caf581e903e61214bc98c8d2a165ed4237937709ba01744b48a2f014607521ddc1f3090a0174646950b12d252e402082652bd6139c237800503d2019c38183bb213a42848569001215242bc01a869f16c10eee061804109ce019cc9c993b2e562eba0f9cc8d1c2507a6646878c80bb32343c68c8d1c2657ac43a805d0dea5b340f4949501464fac646804109ce019c381800504ca2f8414c9003217a430485898e11ca2426c0728c7083d357ac02e96f710ea1bd4b66804109ce4a5c1d280cb01423234136950b2d2e1ca41dd84852f090176a8585b5191a1614bda80c303e61bd4b6686f30082139c0338069327207a455a805d24de09b4a63997d273d16d62c2806907c9161664687292bc257ac2428a34877f0f041df8adc8a5b0b545c243b5909614b20dfc3b5037d0fb641a85d2807f010c01f40df81be4cda0afc15f07d9156e0178d9e87fb09741fe44a78c76129a053c229014d087e117821e8aab545cab2405d89ce017229fc0b5047a4b920f1c77703c5092e31a824a80af149c02b41dd85b6077229ac5e3335914c61fb8b6a8a5b1bf440244b786f612da07bc23d01ed14ae44e930a8a4b0b6c54142518c26199a053c21d014d087e10f82508a4746bc8c5451f8dee5dcc0d787c70ef914162828e6c8a335d747df4511aa5250f413a450f986629f462493a5189513e6535835f14b913be5c893b7042a634c4d842cf859e14d2264c58530d2147c7a242df878a02d416f44c5a52a3e8224fcfc71fa20cf47e24465a39a3f32230c3c705c1117e1ee80a307b5114e243974088a3313466383c11635110e63c8cbd06b6310a1d3c3a7152910c62188c73187a0d7c6714431991e3b6a216cc4306d233f21ecc4e9299200021d9c8a724cd0d1e1a382eb04710e860349652871b21cca65885306a50dc611484ef2cfd0dbe6038a8118ba3abc62f434d88be1322196c89d2cc6115a182d853250a0bbe34187d085931d14aa342c5970a0f92156ccff197a2c448be8cf6853b090c0e540a9a96e02a411c410daf263a0492a405d8dea1bccb49401d803a005408680432caa0172131d0a12a7241aa104c78111f9080632087a52c12210cb678696812f105404b41cb911e1194c3341bf833e51920d4c34d2c6905260a490b8832f010c584416788fe00020a4d09b0f6642f207cc0f918c104ce1c38ad082135a0ccda40d98c6e1a3202dc06100b5035e01d8045032903262748461099102260b181090ab5007e98d94db03290006a8b80011c4e0322000c0c90002))) (q (ReplayFast.packedGroup 6 0x54a4939873c898737e48b198b4887301a4be3437d80860f6201fc043295a00fa119c7e700025d640a3c5cd1555050e0219444816f0e5426190cc801f23ac0a380352ade003c28e908f006a23acab784ef028e14a40a1811d001e14cc84c909321225ea43a286990c8a1704a90400f886a23ac0a3800f02761452007c8eb028e04ec210925506fa08cc01a88eb0286003c0a384ef11ae49bc09d842103ce14cc01a93db016e10e4888944b1d1e143221cd10b1f22120c6d1437d846623ac0a3813b084210e41be450da1823f5416e93da8873461401d80432f2606242c6857e86fb04ec2109254846700d447581470a6655bc09d8421046610e484c837d24a910e6b0f823286fb0ac4153856a846708cc14c803511d6050c08e800d028e147429485332ade233c21c837d00f63eaa1bec29900f63e5c7d3864509be1d1c7ab8779233e0df4c464439919e23ac0a380352ade050c00682990466143408e851d0a4614947ab8e790a7601ec7cc84391f25149603d8f948a47137c0518aee8a1b147429980352132143403d8fa88a1b00d4283853b0a8e01ec7d68fa5087318b4326843904f2253cb4c4233856a00d4475956f028e14cc4bf813b0842143415482b304664264290c56b24a91436159943a89df14bc0a3414b8006052a216c0031be910967b38f7906521e0a1e2c0030c950e3e2d784ee853b5e0c7c6421b885a32f20ebc4d31132090c05a94e5078a28b4c4e8949084a01bc10a88f50abe50ec0eb4213998e0f2458d41d9af5a084c4ff81d8842714341098d0919925eb468e8043155a51f462742138a1a5eb402185a504265c54a8783c904362a8c683875b0539086e9a2838f1349084e021821314a62c1458d8b1329a62bba109c213268a086c4ce8cc714025a847a2450d8ae65934435973284373f64b64421383421fcc65f888f047e086a0ecc0430c0660ac2af81d90fe6084c5518d07162608f444481a1043745fc622421389da143410981a116361e142a28aef131e086c4f8933315ed1436276933913422644c39850d04362bda286c4ed267226844d288f71316010cb578a7d27da2e720ecc55f00862ab46848b1d09da08f40d096a3189e05040ec84c1816a2f4a25fcd051a1a5b2468c448b8c2a187c3568d6e88c7000c2e8445ba962415a22ac04312c5048e091857d1aca1b0a10bd0b9042e42c2063ce27018e443c71396650fce103cbac9105008629241ec945920b6193c71381cd2cca42bc22a951721a511567028d191a2a31a45558c11006614846c340c7acca52ccb32840f1492157c713911100de010c0c1817703124c0480b886b2306042c1ec945903ea031ca258bcf1612298c5cc8bcd0a46093a063d665215e011c4ca81bb03fe0f4c88595172e9a434c063909883eb06e430a961c82df00e40b781f4883f1f9c5c04413ab6a06521ddc0d728250e9632c80ac8687195c056433d8dd22dc2179cabb14aa168c55c42e98256000c0a942d386860054ac042cf8fea45e2161c0b30d910a4e91a8b72851719043e4427d8fb60a4a11ac1412001086e1bb840e83fb49cc99b845a83f34f544cf9374833b19440ce82e483e702ccb4241e79f5e3f542998fc283cb443c2d9901283b30b3c0ec41db81461dda07ac003049203d20eac021198505ae40a90cc82b7008c770415184862a9a0a7d759170104e61988ffe822b086cc8540e1a64e0732001c0032b4500fe03483d88007000c1c380a3007e0e043bb91f72f61020682d910f1f22156c869403f8086053c0a8800304fa57140fc81fd030a0e1cb018299004256d415280a30eee545c24d84e92d462e34869870320b631948874003829e05441248003007e4bc49de922503fa07e41e9886d05ee4a84a8b9413093100fe01f80030bc204543bb814f02a20924a0993e12a2e185c0ad81fd03ca0f4c09c962301c228dc9168081097d0386021806701c1056ea598002807f000c9de803f029e000c1e993e10c2e612201fc24903ca060cb0193e10c2600fa08aca050005039ecb083d8812b010c6648aad1a2e109468d40639a2e34442cf8cfe807f160415c40038006028c01f80c1040e0f74a3193e5059900fe01f80a3189d00fe0a7815100c605cc0ad803f253239d45c780e6807f045400180630abe00fc44687a1053200840dd804302d60b0cb918c3514f665cc5108bf7187a16ac7438095269105ae0ad81150006018c2ba8183101e0304b01814f00422294305905f02d6184c30d8efb257d05ae17984cb041a2d6c15c415b822a000c031857502e6157c01f880f01821e84b01814f004262c49ab8efb1eae05ac0ad86f3041a2d720adc2c302b505ae14581f282b721d42af802100861c04b9181e7186a3d0c4e141158006203c052c0c117c1018e01f880f00060304b018021008605ac942875526ae018c5f097a5111a04543fa8c2714f202949d28825185e1af4a614115af4a22344108a09136e029461a8a7b32e6517c2f58c3d099608d4c0140a59416252c12383fe80c7053c0a8802104921674b9281ad08c604e201fc0211891000e01080a305a6115400181d502e607cc0ed803f02b631242af826f0042010c0318c3514f665cc5fb96a10b565a240698a4d259226bc1d487ed10be1fcc3fa92371872309c17481ad2821018e2af824700c6310cb5085ab249621749644063848e) (q (ReplayFast.packedGroup 6 0x12c02d837081570844777405b809602ac76981db09ba016a0edd43d0d35016e02580ab1da65a0cccd805b03b609448f391ef248e1d4432086250d5a266411493d9063502ae0ed869b0cca50f4be89531265603bc35784dd1332515405584dd2d065834ad2927f00961b64c6a96b90a020e8c0e39272861b0c341a745dd81be1b5a0edc6a5082660641058061009619049f085dd0dc659fc2c781db07c9104e02584128d4b1a94c1c869a8d4b1a94025992e8d4b012c06b95f88d37012cb4198008bbb21d443485dc8d33427c85591b321391a4e0e682b904ea572a293c5270add1a265298a95155a07e45524683808619cc000467786d2312a33ad7712d5519ce26587fa8ccf00bc214464ba20e39448854637aea61c3a311c00f2dd90c2609283088c3f34fc780461d826e071a307c04b3001182e887832f2025181ec7b8603865e0c8c7ff45fb8b9e11acc8845df8bbe512a2f0d7591fed177e3d69242844b404482a910b044a424a2ebd7db213a42accb1909e8733000c1cc41d78086345458d8aab198e34640eb8bd0886310c454493310f1505ee0bd80390302060c4c684b10e910b0644e82c08ba759a4a5945d1814658ec5cd96428b9b2bd4a6f41b5900206d22e2c0432f865b4c26345b58e860e8a2d9c41b1715028605089948b1b1f7480041cf998a134454a4109839e04222a9c49d07b1154633987728a8b1ba444887128a4b196c259c63b0d1910b6bd9848081b35d5c06c43f98e3e1c6c44f897f29560fe42c985c50f2a389c2408849122a11f413a44078c3a187c30b86a524650fc631493dc873b5f640f842e185fa417c642415fa426057a160d5f70fca614c19692d2857f351c42c8573318a5f120adc57302c6021c216815b025a0b04c55927e83db0e3c37540bd80064aea044c85510be1c4a040c0512d09012ecae804a80b71abcc6296a71331012e040804a80ab21649bb83da8097545c2a2804300aa012c1ec950b07e22104044849280ab012c9bc82992cd21904a8b82a5056256d4936800100aa3fcc7b390131f5e401431686b280ab010c02593790c8249b4a8b95b518ae59a415882a5053201542af8a2b154200047fa81ed129a3e347c894271ee101560218545073a012c9bc8001054a0f64a2c864104da005ca428b09288a016c93695172b6a315cb3482b107520a641ac80bd00aa3fd4cb581ed0822097c15f8f8d1f223dc431691e90a66193c4a7980918d1015635e8a95154e2aa444b82472f360b842ce81d10926294c356805483db00047fa8da301fa18cc21383151f6502f66008a73181e256c606405baa2e4de415893790566010c0258545073a0004a228b0926f20a6402d90b1217a3df4a30802f062a0a94824405b9e0a028c54f404ba6f20ac49bc82b3073a12cc2a2804309d2016c24e846d08fe121c241804b1f063d742d9894f116a54e49278f748097010c2a284b309d2012c07786412ec9012e2598545008613a424e846d090e154445a804b1f8e54e49278fb88097010c2a284b3299e5f1c274805b08da11fc24184cb26f20a641ac86bd005602f42c68959119e47dc292855f171a101c32088b10f92154c1bd8463296201ec3cf83e52092012c0f64525b37216d4a3a86e919862a5412285248b6b30044098c0c8aa3010c2a284e900b611fc2438483129e15442c680bd8a8a010c23f84e900b6120c25994cf08da132c1ac91f72162117c42c80bd0c451636a30910f2676441a2a8cfd128c23f0a259c545008613a402d849d08da11fc2438483096621442a885b51fa23f0c7ae858d129e51822dac5b520f2443c8728f8d219e54e40158633303d16d62c6894f0b665184862906f2186024c35385d88b673e447c5933b1efd163613c88b50b1a5634cab8f828b1b4354a9c90708aff42f47be90b1216624bca3044b38a8a010c36a84e900b60e7436e847f090e120c26584b30ff2028cb8088812b6a1df433c84a1326a6594ca3405b8086016c1f845458086163426d84870afe545c2e382d50042151431e85850b66101c3bc45b390861d1435e841b0cf22f1c5838993163d1636a54857f87e21516a8b9379070215fca54857f0b8e1614bc985448b0b06142ae454589b615fc45080210b8e151435e895c8a8b0ea42a2884c8aff4de41c380210dc9094630e828704a115f65dd8bd3277e2f2a2b5cb05163a4efc58a42ad81e60ab22a3cc7718f5151664988031fb114be407880a888f111c5aa4525b3724e5cbc645238ffe1ff46ed91ea8a2b000c124815f3186021c6cc450d913a1a24c2842ef913a0e1c2ba97df2aa6028c71b988d0e8a1dc41778df9259e38d490981948973096c912448d80064662244c2550ae652ea21cc3e5328908e67b18151a77e65d40a841db849215040ed8a18810302049bc41db933208e423b847b1e4d020603495b50872092436d848903b625fc1c38703054a5a8c0404489891a12244f341db88720e1c0ed44398db60e1c3bb838700d21b92160d2130a86054c09682c0880f0e1c9bc4371ab7264ba044c09d09721a4a02dc09d09661a4a01fc39d0c3200fc02d84dd0de6082a02dc253080e02242098439007e1904b6786df0d5a016c9eb94cf295a021c1b884c30e9254a4b33854086e34f84b3f4089887200fca56992f008601a41298ad122b24894435886d011213bc1b885d489df) (ReplayFast.packedGroup 6 0x48c4a3d8cc0814f2ebc1ac92dd0086021c19c95e3014e3aa406690492166240c1288a95039e331458292bd00021b9ca298fc108a63322128c369155634643fb901c849b03bc7db80a71d5105460108043010e5b544e2409d82a22ebc04385e30086027211cd45907b10276ccd83d8810f2ebc1ac802306da021c04e8151980230441b48bf8813b25fca209306810f08e40f78883175e058404e836d09ce0d64069868702a20934121989d04a201bc0418087234a23744da894707fe0ea413e8003057615e4473427d96362c4c58b85652e89094611c81ef11061a1c0a880d306b2139c04e8baf02c20934c4e80bd16360da4577424d9106331c65f8cc30aca09142f689b511ba041c082806f017a4af20a8c15106d908e627394fa83df0db40b6c97f0233008cb4a409d86da2ebc1ac965f050e1e74cbd897f09ce05b408c8cc71802330c04e8a952cbe09bc7688cbb0de23b042af891b136e54420b6c02309c25afa08cc36d12fe008c394816906b22ebc1b6813712fe008c0b6855f2f6a08e4af086f3113e1e74b2f91ef00463b4c26a81190ea207bc32293e2847305a47ec9723168905b65d7835909ba1bc209bd65f050e0a140b6879d32f647bc0018249017a064c0438a1d00024fec15782ab026e071c0238e528427008c394416982d20db20dbd43d089219848c14169808605a40a8814706d251120b4d703008600847ec81b706d22aac68e8b1b04864f544a488f500422c6c08f816928f6343a0dbc0432e06084c0db8aaa84270d645d7970300420db47ec81db189e047c01082550086132c109859d0b6216949e58b151b9e65b2109c11f0eb6225412183ff128627ac4a09237128a27d401084cb0d1e072c412885d10be1af4109886b0f3a4dfcb9985bb0abe1ed43348709162a565c25f421382c202fc1aa826f0ca22fe20edc04314f906de12180211a3a084c58d888f07fe25244a188f5127e27ac08f85b102d21324687416980860f7c6e78d3a82a3132c011859481ff008c4bf94fe81d7228426d937e813b008c26e859480c352a41ec405b80860272011c0610996008c02d984308f611dc02580eb2d060184265805b00461bcc26385bf01be610c396889f089a4f0427386bd08ba3aec34480ff1f9d016e075806109965c5c075804b2d060184265960d2b52139c36994830db25d6421a965702a20a64273806101d65a0c02584cb2c1a56a4a4197590eaa10cc01f805b1ec63b3444480230e061af42a3836307f6250c4f5881f104a1fcc3fa859d1e962a4442c847308f604020a8c0610db2139c07596830096132cb0695a929065d6421984350da664bc5c99657039a4c2496040eb80ba076ca8b855f01d656e40a8816900d2018426580230db63f644be81b7093a0f942bf41b780c2139c35e82bd1dde3b347b18a9b111e4f544a489b724be08e20b4c06900c2132c0118477308616740a8804b2a2e03acadc827503b61b6c36c855f2b4a094412688ab073e16eca1481b71e0609f41878168849b3f6403084e70d7a0af47778ecd1ec62a6c12642518db6054403084cb004601a47ec8477308616742af84e70d7a08ec2f982bd1dde3b347b1824d911e4b3411ccaa7016a11820a8c04b0abe08e412681508473012c07595b90423000c3db414d80065ad2075c55f029a03aa0a8d3c50db60184265802309ce1af42ce84770b86610c7a58eef1d9a3d8c02d8150829b012c12693c500c2132c01186db09ce1af41cc859d08ee170c28a98431e960ea477782391d9904067df909d00661a62075c1db0db20184265804b01d622ac08093cb043a0534ad28469036e165c3a284fd316212b20a6c0eb00c2132c08095170926113401197d30db6012c2078fd909ce1884344858b0871040636d8061009603ac2078fd909ce1af42ce85bb029a03fc080420b847a090c582414d94a62a54556986f154904062078fd907ca3f02075c1db00c2132c01186db0abe139c35e80eb0b3a11dcc2182bd1dde3b341e893931ec62a6c90492cd1292250c6768aa711be244406a80b50202127c16f40eba726139c030814d0de60af436d8ecd1dde0f44075414d80c2132c0ed820b029a545c03084cb09260a640ed86db0abe139c35e821108ba0af47668f6329062a6c4fe820c8423008c3818ebb042103fe7ec80ff0ad602d42be4211a19a3f3c8838ffb21b1078e265960c83b71b644bf87170e3a1c84adc926510e625fc38b86d9009609d4b0b896b0b91059e26e800081d70edc1f290ba80c3059c03040ab905221f2030c00126f2012c38f86410e32008c36d9429090609b402e82990e0600a41cc83b7220e43648d990cc80b702ac7664023a6f225fc011804b2fa26002011c6db00b6012c37980eb2b7225fc0ed866509ba0534ad298d5287a1534c4c8061010e56ec3bb80230ea6474c18994552a61076e075869b2b7103ae02580eb12fe0ae432093e109ba03ac02581db1e76017402d86652cb250f44bf86f30db6139c0a681e323de49c410892bb1fb10846ca2915f14f9078e37980eb12fe053402581db1e761b6c5d781e283b703ac320805b287a1534c4c866512fe1bcc36d804b0da61374c6a95a527825d1c99595e9029a1ddc3a940eb809603aca6082750c7e53b423984dd1d562662075c05b0096156407594590a9e10f48d1835309ba515418798d480b7))))) (q (q (q (ReplayFast.packedGroup 6 0x74062926f06ea185ca8580672bd6023488790cf2026044c11681ff212a2e6c18c409b8bca032a046c01d24de03141ba809b101e0394b32829924da185ca8594172bd6545c8b9804300ce010406181bb01962e6c05083e3011a0c641c58117026e4344802904b218a41fc844864f082a248a09bc4110846253c8e8811b116a04dc0b5873716ea3fcc7fe864f102105ae7bc908b20d24114b2e855b24ea0784a934137a02a2dd484b4117a02e434c7c8907d20b6426401a930f0822014412f978a8187007493780c506ea0394b328359053249b430b950b282e57aca8b91730086019c02e816b022e04dc12e864f202e434c7c88e3f261e3194061894e82d707fc5cd8add063226b43628b18826f0394937829924da185ca8b950b00ce045c12e864f026e10442118c6518d2255c3ae875711f21afc80a9109135a56cc08e8318826f05ac86840c5901e0074072966524de0a64a8594172bd6545c8b9804300ce0f94b3881bb2f26044c08b80c521a205ac8694117a0b2416c40a9054822744348878815220d031612e842312ae253c20883590c9e319463480c30eae23e435f90151f1e00d418a40c38822405c8888f911d3e478c382820881370074072804300ba044c11c804300425be200ec04300ce0074800926f24da185c30a95172a16017402095eb215a635c84e80350136103cb3580c3014210ac4a788b50aa6098a061d06b213a635c85790ad200206ec05181ff07a6465c08b908513b20c5ca1f985681370074a8b909d0822010c03395eb31ae42bca8590ad282e42ac800926f053245cc020845f0716026c7bd8667045a253c4aa8951210a27744d589cb04fe41ac35080c30376028c0ff91e3232e42a48c396f10b7219ac384881310221d6461f40c3aa16007485680410086019caf5951731ae505c22f838b0136427480090af1ef608b4842827f20d61a848b9866712a2272c4aa89dd129e22d48e8926f2bfa09bc01a841121560a641f280cb0142203c0468263178a461c16387070f4619ac3f0951a8137010c033801d2002545c84e8035082257ac857950b215a505c855926f053245cc153904704ba193c1858001090a11bc8cb90a92142558c495869f214e42944919085008e187200ed26d0c2e49bca8b941700860104b2a80672bd60644153801d0146032c5cd96f9013606d4061978706325664b2f850b0e4a1782061c6190039009e7f99013060e3ffa00ec19124de0a9c93686170c2a505c02180412bd600748f58327308e0de4b359929019500760c8926d282e542c021806700ba0104af5801d07ca032c06380472eb2379405d401dabd6010c03395170322007400084852f26542c020926f054e505c02e80c311ce33ec2af80210af208e409b834f045603141b7401d8322007493782a72a2e010c02080672bd606cc0ff97930386030c013830d1715070ea8b950b032206cc0ff95eb0086019cbc9941700ba070a0d9c4cb24de0a9c93686172a16017402095eb00860f9406596f907c6031c2078a7f2fea21ec43688752e6206ca0c8d26d0c2e545ca0b950b00860104b2a806700ba57ac0c8831b07ca032c050840f01360d8c2428001038628ac92a82530771070e20781c286df405472891108387472c67d8a050c16070c384859886c70f94bc98e85140a3aec325836e8637030c021804100ce64ea115cc8918c20d7c6ac4191a4da185c309926f2a2e505ca8580430082019c02e95eb0146032c05096f90456000405181b5173657ccafe9173090a064451a92d31ea20a5c18d82c5114206542af97930a120d3c1b78e5106c6434a1b7c93d1e9240421b1c0350852253c45a8e5120fa439ccc99526869f182c1b7431b91461744b7d422b814606d45cd84cb092214242e39255045633ec8e587090c150c4e19a8cce812f097404b42098d7e0822185c7092d150b7e56691c685a7294c2698b18859f22f400696c4857706b4152908700e65074c3c9002855f02443188011254d0aae1218636850f2df45b6977f16ca4d72142c245281a4a2a13fd71d04d909f6a258e511fb5093684b8fbd05b641a2080c24d020201a4043424dac3e389c01195b082030174713824d0e0649a414c951702010936713803b23fe084a01ec27d007a138c00084e7023225fc568971703060424126427d82da138cb8b88ab02ee103cbd680232f1e37bc39542519ee63d5c2c6403d807a46d431c9696849b0f7c08f8e7d0a0908fe0209512839f45a43628eb2836f00ecbdd41ad854a0b4a0afc3f71a26312c0af8b190182028c5f08d1b26ba16ac67d415f9a260f049ae85ad19f505460a88889081e331a0a8c40f199104fe91d824306b255844a189eb128a27d4494837b067228ec51c8b7d18920f0c0a8929f104a0b3c09487f10fde18a4336861112420cdc199813f0615054662483c306f62df41bf877724762254121804b06b216741db81510b62000c12481ad2d6a460475480af0f765dd406686691462283458c802119f6268c689415182a233e42d28d0a82a31d74a1795cd19ed041611f83af07fd02fe3ec84a70c7664fa053cb45004212843438359175e65ec12a802102be06dc13f92dd0a0e02fc43d887310d6010c14c808702a209340538ac7019a08a4082836904a233c2082ca95198a2c1495e8cbb197a082c26886e728a6041466488db0bfa) (q (ReplayFast.packedGroup 6 0x376868881721a503669c980230b2a138c011897f2bc21bcc65d86e109ce2a54051820b160a30cc2ca84cb01fe300406980c5198e021c14c87031986220cc1f8cbd0ebe4f7c0a085ad131251cc7fd84aa818b0e1c01194c30dc21654265986b12fe05b406f80d9114a3dac06293931d4a03dcbd287550abe037408082b900061ea206ec4e70e060edc7ec99352e462e5476193d515362a9c06e8ced19f2223c4a289491282250c9cd81411316237c91b89eb0a724a2c17291371049043e68b8d0b078e072a07bc0232511037e06c897f114a3dac9c984e71ec632ec6618001000a037c58280f70b3a05348a740f789ce4e4c54a824512fe22947b58cbb19924f4406289af12e652f4226923727d2034c446947301be2c145dd91f705b652749c38cc10fda5a7206fc4e70e064e4c54a8245018a1bb40698cc91452289c0dd8975276e51dc1c785af03da024c4d789b1136a02cc91b923111ba4fa494586a7033a30cc7ec813c81b325fc4528f6b2726139c05180d901be32f46608f63066a2c140d080c509ce4e4c54a80d301462c145dd80f72075037e9c984e7014603644bf88a51ed6037c58b82bd16222c542cf80f726b9037e9c984e7014603644bf88a51ed6008c06f8f4b09966474c0193ad041a0d6432940df89ce031408780d301bd043e5508aa714c616b4c5f40dfa726028c06c80df01ee043c5e6972126b9043e0d080b507ea23cc2d38cf881ef028c25040df9a165c84c5f8bca81b3008c75288a527c620042e0984b086a043c1ed40c58e064e4c0118ea5114a25fc2738a731802036460980a315ca3dac60280df181a133c06285ad180d037e2aa827113b5036638183870186008c4bf821309963a942738a7327263004121888f17f20f0c1ff8949136e52e445287e90abe66842718c0c818b030c0118ea5317e2e62061c0c5022e00848bb8cfb01b2346c7bb85bb0185036606297cd022d031608b80c519f6344c06f8043025a33140af94c901ee346c44e80a3163236a42af85611a0a058cc4682ef0f3238dcc7580d881ef037c689812d198a486c4a189eb129223d44db89451316010c08b815f29922aa467d889b018a16ac814855f0ac23414bef9553087e13ac2ee8b190226312c0a08763312a077c41285370d3a02d416140df9a26045c0628cfb008603dc06080030146329c68d85ab025a33140af83b129924b342af856101be163c3548d0481ef045c50280f6825b281408b40f79a2633ec58c85ad00862aa41228117018a331444d815f0996532408992cd07fe157c2b089491a0a23d4aa9816301ee6154625835b06ce51ec63e8b7f1a1a61dc2e58d5f04de303c37088ba8227044c662411799f6346408b8b19025a331409b8d130ace16b4b3c8c4a826f312c08b8b19025a33140218aa904aa34640628cfb02820da4a3e90010ca6341468693b30b7600e40ad95f9294d04b609b82d51a3204b4625835f18fa0dac5bf944919f61d7c08b8b19026e010c554828f047a031492e83a907ee346c1f18151097634342dd82be826f344c6258043155233ec68c811716324b5c4d892310b5a04b40a0835f22ca31f4653840b1a360f3c14781de825b045c58c8d19018a33ec0968d1b026e344c96b89b124625f9c1ea8c4b22ca329a09bc137025b03142078d1919f6045c58c8d130ace5aa462541179a32031467d80430042000c1248aa91a265b5c988856700de4ebc677812d02a6045c6898cfb1eda16ac2cf8d1b276a34320a9ccfb0042344c0218aa9075250bc0aa412d99f634640108d130ace03140a98d1b11de33140b499b9075204b20a9ccfb1a320084689856700862aa42d5812d0752516c96687f5198a0f4c653412d9a32045c33b8cc4822f52cc062cc4b025a2c641ac81171a2603140a9412d86b2045c68980c5198a486c4a488f5136e091c09683a9009633ec0dd85ad1b524f3496b855f0ac2132c68c8d0500860e1c8bd94c91896194c0a0916524c234340ef8ca703364db49b880af2a2e4ee2062c16b16320314625416b80862aa409681171a260ea41ac8cfb0146346c1c2942f1a31031608b8d13025a0ea41ac8cfb037605041c28d190ace4bb40628590822f045c0b58385198905ae08b802116320d6467d91771896194c2dd8d0c822f04b467d8d1918961d7c08b8d1b0eee008458c8141008614bc554887f051e3f5208bc0211632312c1ac8cfb179e0b5466286531a1a16f42c281171a320d6409683a9198a0fec4a488df11ea33ec625814128fa4c54682806f091104b60968b1906b233ec02180211552344c122816b10120ddc68c8c7d2cb605520b5c12d163200846898c4b06b2054e662921b1292250c4db89eb02aa010c55480211a26091467d83c3310a62943fa8d190182329a096cc4b025a0f2c5e7412d99f6312c0a081bb2006061402281532a2e04b410b41558146346a09bc2d51a35045e0218aa88227312c1e08b18818b067c1ea8ca68187343458c85a90fe60684677880f147a28fc021867304ae2aa463e823d01aa030c47980b1016a02cc5028cc503f2072cabd93c30ec2055c0aa839123f1030e1d488092e85028601196d50ba9026e021804124da185c00e926f2caa2e6cb7c838130b25e1a046c01d24da185ca8b804300ce0104af580c508060234bc98a2b24aa07fc10f809a811b010ca0b951724da) (ReplayFast.packedGroup 6 0x389c0c094b3000600ec076931b0106022c64988031d7203641d140ed949207340c0818301fe5d6420f40678302060c0218a4900de389c0e697590fce2e04a8b80670202203c00380c31556331c44c80ed198e000c58d8169145a2f42080c06700060f92033c1810306389cbac8a49039a1f9c5c09517010656d4001804300ce00ec034840f241a0f641198869114605ec24c92e70bf503fe0018183030252cc041808b056a1f9cbac845081db429c857909d2ac642aa045d5172162010c0338fc10066060c0c08a49209200ec0458299056a42f40a4963881bf400c8588035217a412484d90b10c9e50dc3d08bae81b3011417440d1812654940dd869f129e254c45a89d508b2049c2bd8e0c819f001c06140c58e12030a059c0232f6a1b42057d41d2221001600084e30009021e0218a5915ae2df41c78b46800b00140348087040e30cc5dd80a3153e037a043c069000a010c6618b050cbe02bc46e89b50166220c04340b3800a1e4c1bf80d10abe179c65e40af800a2c140218a951986059c65d89c7016a2eea043d83f3295001600084e3010e0dfc0028c4919f200140578d15010e0d6458b8cdd128a24a41e0875f02820cda057c043000a0084553808706fe3454057880f027e33e2057c0210146345a043c0af000e0fdc06287a106da225404380050002008c0219183274602cc13782432ac225144a48941128627d44bb923713d6138c51c8a3b162e059c67680d51d8228c460680b1051a033ca7f8d1724e2286c0898c48819f1e8425940c5815e021c002800107ee001c06280cf16fa3124068836701b1034645287e91c4e034206cc0cf162e036411a8cf881b315d49d18507019e33e44528161000e036498d87e281b32294342867f0e360fe42e687670df25e841c68d9681a3229406c40cf8aee00f40fe40c589c63452059c4e3154d02be0b080b2810f001c1fb879306da1e7400084e30ce9001606288130abe001400080af018a204c2af8a0f0b3a00140038023010e028c06786f5146a10d4a5f9890819f157c44f80010fd6115c400853523ce13741494087913603144098005101e178c021879d010e470a062c00507ee001c000835906da028c1fc87932b5254cc2af80bd99265c8a002c0cf02c200141ac80b3820202f2002c161019e010c44d82470bc600042008813000a25242af89b708c601bc05991c33142137406240b3819e0584409855f08c6010c44d8063141e16842ce80050006178c0038001260602cc1d696b509ba33aa067c0cf0bc60fdc003836d076e283a067c3f70bc6001c14380431136018c2ff800506ce2bba002c001000a178c50780cf01a103663f484750b9a0652068c2df141d018e0318aac819f16740a683b68167058c44d855f07ee0db450780b3314201bc23183b68167010cca840af80460fe463f408780c6021c26580af016503166788ced1ede33a2059c00707ee0db4bb888131a2a340c67c947d31f902be27180878426021c003923329aa18ec96f4087913e001c01180870de64a3421685930f2a19fcbd98e37296a545c5ad85110b8a09d2043c0872f5a139c0518001113e001c15e8f4b17260684109867f2f6602bc32a8481296a125c20385471c6e140cc8e951706c22902057c4e701460af401186ef15b61104c8e83a90b3a501c0a0820c810f008c40085c11b421dbc3b892df0d46600a031c02309ce018c452808700025eb48ef8ecc810f132c0038b8309ba138c68b8063010e02bc1b38c4e815f3424409856119fd021e67997df02c615d467f97d10e2232041b08285141e01bc23198e880c7090c1fb800706da34742008949136e018c04384dd09c633cc68b99532dd5021e0578087163902be000802309ce4f142e18ecd289a477a043cd1d07be345c96b8cfe80c7090c00383f706da10044a489b71a3a34440438d1700c6284c67f40639a22018c043d3c509c60004121800707ee0db420089451322347408f97170abe15cc68484ed01da0762040c75b0f0a158cabe400792fe084c271897f0426132c01194b92f6a031406c83f7010e001c4098a0f0abe1674040889f240a1394bb8864509ad020606c80c507ee021c4bf82130996001c50783b7018a03644bf82130996001c1fb80871026283c2ce855f00ba052a003c0810146001c2ce8d1701b203142738aa7048634545e68c490eba170c08740079a2e020406c80c507ee220c04384e7154e090c2008945125234544bf8023189252e41e1875d066e0ccc09d82fd0242001c057867d1e4e02cc1ab82a506a502ce6d58924800f036406283f71106021c2738aa7048610044a488df147628e414c81032736001c06780d12d09020600080d9018a0fdc441808709ce2a9c1218401128a24a468a8b17010202cc68b97a1189213743ae8ced066e03540e88a308167036406283f71106021c2738aa701fe059405a8bcc8103000406c80c507ee220c04384e7154e090c200894313d625244bb88f5128a27d468a8a3b147225fc14c802318920f0409e9223016602c426e8ced01aa62840898d1701fe578460686e1010238a2089c3c126de1d7494f81cb10be1fbc3f883f1025103de12281d5041503660b680d881bf332466384e7152a021c06f40d989ce03649c98a951986091406295b71992331c0438cbd0eee596c857837b18d9037e661942f1979))) (q (ReplayFast.packedGroup 6 0x2f420e1c023090e11b40618133009600241be80a30d7a5cd4338814f2b5e3f3c91c8b2718221d3c99f413380461a54051804b09e62e04000848702663efc28c8fd10f6662b45a641b3809606c40d99530836f6154aa941b58dfe5c120d9c04b03621624a1e41b180260ae2050c6ff01de02820cec19d20250576111900081db03b40ae41a78c4a37e41a6419f879202020ced90f0001066e7c595791f11010e0218edc80c7010c03140a1808602820c8c04305a5062602196bc830f010c3394181808608e20bdc0430d25051e021814682ef010c2ea41758086130a0b6c0431ed105ae02182ac82cf010c17941658086296a079c04301e5057e021850e82bb010c1d3415b808613e2064c04301910556021826882a7010c6bb4151808626fa0a7c04307e50536021834a8297010c40c41498086257209fc0430fed04f60218cd4826f010c433413380861db2097c043239504b602189948253010cb7c412380862a6a08ec0432f91045e0218d3a8227010c540410f808629da081c04314c903fe0218a6c81f3010c53540e780862a5206fc0431559033e0218a8a818f010c55240a980862a9a047c043154502160218aae8107010c52a407f80862a32033c043153101860218a8480b3010c5294047a17a0a847be4031914a360a009c03100fe0214a8b8013031a019c5248059008e17bc000811f00c21914a908551175e6322030d8d724aa395c5d7404780fe063452499b3008e49a402c807f0026389c0c680cf175e42ac38494152159011e0219269018e0214000846b0062016400988b1149208e41ec8047010601fc0bb818900ce00ec2bc80610b9e023c50e80a904fe152415140a9a4d201fc0bb8031010a00ec04180c700860f64000846b00b215e403085cf143a03340238067037606343bb8a493366120ca8b859d002602a4065d8d7269d02a6021806f086101860bb81b10e4a12d4ae284ff1b72166a02cd26900fe29243888031008e545c0098e27031a019c19382990a2a3f6406f4031818e01fc04295170b3a004c71380671492010c02c84cb2c6e17bca2c84830b8200c42ba828910e621ec9fa91fd0752018444e883724a90186021806f180e33ec67c89df069500c603f8a490086031c04280592c6e5164054818d0bde66cc24184cb0026011c713855f00ce00ec0188060815305dc0c481f480c32ebcc18405980fe02140c68009149201fc9349517018e011c000817703120634033803b00860184a2c94a91612125405498c5038e5a3cb468fdb023a4a74b08944a80634a74018404780fe00ec02380a300b1011e03f8043008e0214242801324d2389c01d80cb091e07fc06791f72321031e0039268810b49a4003961f0109022e01a814523ca2554987842b2219021603f808500ce545cbc9818d003a542c012801d22be03e2042c0672a2e49a4bc98a4900fe389c009803b0086020c4668085031a022c2f18e7d2cf6047c10d8001200227bc8548fbf08da141c0e890a102464292045d9b301162e2c80090a91f7e0744588408bb16247ac19693a6810b5e4c0c4818d0086126c24c858b038e02141ec99b30962117409789ef1716039c2958eba810b162cbc9818d0aee17d426d821b010a465c67f40598086011c0654031ad1a09f4921401380fe49a490688a303120e0c3bb803b24d24ef4a09807f031a0074524920d10d6460c9d0818907064e4c1fb82991c4e019c021808b018e00c407f832f00b20f643038faf127a404c1b78ffd1fe65714907862b04be1a84048864f023a403445b84170e6a24c448788fb06e609cc009951718ad03fe03f818d1c4e42ac03f818d00ce4004934939300764ef4a0980c72a2e292484e91e9129e00c4906886b230601643039047215a41ac907864f116e429202cc27f0c0d00c601d9413006201fc0c68a4924d248344359183008606241c18c4d277a0074713974d07a6296c28c40318116545c93493932742010ca22807f03120e0c626818d277a007471380670076292407f87ad006240cc80c8fb11ff240f481684e9096a12c41308033093a57148179031023a0162018c7ad006208b488d84e9187658ba018d12b1fc6418488c917109d212d4258803104ba048424e915b22ba016602c81a681ff01fc0c680672a2e4004842879b2139022e934807f02ee28749de920d11461c9418e83e280ff01fc71380ff0115040630d8449069903feb0f87e68117587c045807f00ce389ccc3407f9492389c0e6808b00ce010c02582b12d765884605818700fe06dc568861701fe01a492b8419018d03fe0e680ff0711022e0458e2700fe00ec713929d0fcd03b6061887109a60d6c63d407f94920734033804305625aecb108c0b02ea04cc0db861700fe03b2045d665011503fe98180edb1de2dda073c225220d022e5248e27039a022c003801f029d022e045825500ce163c07382491c4e010cb0f951707ca5d64515823307b2132c9b88f4919a62f7c59798bf1aa1022e07380672cfe163c2a08ea9011619745248e27039a587ca8b9759175e175a045c03b0086019c0c9858f2cfe039c04580210eca0f92045c54102ba022c8d440e780ce59fc2c7803b008601a4207825303261504912815d235221b4045c26d0c2613bc06480e680cf022c01d929d00cd022e71380ff030252cc00180ed2636020c7ec808a81ff) (q (ReplayFast.packedGroup 6 0x2004401882b140a028c03291770209019640088030fda028c05e8065010d02f6c8c8c95199a02f490b8d5318dd04166a48caf15c2519c170921680cb0fdc051882b22ee048c4008829100620b43f6835900ca0dfc0ba8cfb19f2225cbaf8949128226dc49b810515e204bca8a8c5a820b0fdc091810502870eac1e08afe820b225c85e81050bd61c248aa4105912e059c2698105017a320c2d18af8820b2bfca8a8cac817b06fca338b28810f021cbd995a5250a132c2af80bc810f041400f85e30abe021c05e410587ee1ffc400876f0ee2028c2f18387096e050c2af8164817b028c1fb80bc80632bc40828c2a8047008c01841a58f563692099c8690265045e01181168323008c37b418980064b1a07bc24301ed03ae2e380ea82f7008ccbf4177804608020bac023295505ae01191de82d3008c39341558aee0dfc0fe8e271d6104ae14f831481e304ac078414987ae115a0a3c3291841050e43a8304826721d41c6412d80563c2208bc905001103a62518cf912b632f2064c2ff067d02b6c9c84628153000c0ca40a79d2e0322050ca051779010e01b804309b60022021c0010096029c0049949008603a408f8fd900460552021c03700461af402181db189e050c61982431b9e311c2d291f7277d010e01f855f008602842bb91470046030c35e83b7028e025496688990ec620940548a171415028602184cb144a0022021c04b2d4604ccb518023018627a401b86bd1992039c43880f71b9e330440e8a0911ea00848a3947b160900de011804b014202b40c4812d022e1ddc01b8149027a589c0214149806e008c05083ef015a00841f2413382d242ba01bc023014200dc1f7412d8142008c0c340e98042002204fcf732572027a056c0092e060282055c5f10925029e20780088143012c004840f001200fc2bb80090002008c01f85f708fe120c009804b0d7a15cc0109379282656d4cbe8019175e094425081488133029c1b6405b80b621042ae800880b71ddcb3d8008807f012c1dd40378096103a00dc4d3265e093a004c02300960024be3801b035e18d41e6997f015a0df401b803f099602840db97be807f0024a8b8023299e5f1c00d8099035e00042418b8d090e632c357837d267e012c01f86350d2219a41cc80230d7a33ec67c8c0715be294437486372056576a01bc0090046006cc65837d2a2e06bc01f94cf2f8e026431a869105ea05d42418b8d006e0adc001816a8037004c004801b0046016c31e96cf0f4a1a5c209405bab6a002402d8001090e120c025801b0fce157ca8b9793140a224c67c97231979016e009804b00361f9ca8b802300b605ecc4c80872b6a4952043c0c300d7128c2698cf88037016c00d802300125f1cb8480ef0096088403581b10c82004c9f099b68037016c00480230096006c0d897d1010e00fc45880ab009606c4011964f0c825d940d9408780b6012c00d81b12fa2002404380ab8c82028601186df2d9e59ba043c0130046016c025801b036250f42a680090c82493c14593e12656510c559401b8012008ca6797c7003601ae004802300b653040e684f30002121c241804b2b7208440438b8280b7002401194cf2f8e016c03582310906121c0508641034d0286001867c80d70024011806b06f9016e011837d2a2e016c243934b0259016e011837d0012016c035c48b27fd016e011837d093a0024241846d00b6441c7e790e3219a18b40198427129e22d4a9c924f20ed016e00483b6806f008c0ba822908390026051802306fa02ac01b9713074a05dc074812d015a196c0258343045e0d540c086d52d4e1bdcbf3800900b62ebc7ad405b825a2b74b018678806f004c011837d00b60284025813303621b5436e8037106220f443e806b02ee53d411482210b0101ae01b8831009604cc0d8883d10fa56d41d4805b241a1b8401180c306fa028405581330532028c02586bd032a075ccdb855f0476070c0e38b710cde545c0b4909d1ef6353c84f403780460df402d80a1009604cc0d8803700121b5436e80ab0146409cbf3817704525a9c9b892a5192642f484d90c103f642ea02dc02306fa012c09981b1006e002436a86dd0156028ca1e86651c3a40e4312805b08ae1df4035872f059a62646b8406b8daa1b740258133036250f481c80a3001200dc011837d00b61df433296b900d6121c23f90f727c219e48af8af080d71b5436e804b026606c4a1e90390146002401b802306fa016c3be806b0002012c00486dd0146008c9f0867903222c5a035d7f50259016e02581b10cca1894035943d004621b481381b523de0c3c97483da806f1b74011804b1086083c1f6874706fa1bfc02d8afd006d02ae099804b113a06940d886dd0daa15a405598f0834b04cc0258023099a148c196837d0dfe0024160824b07521b842af866901461af406181c7070638bc11d821d26e20694385854b0322134c2d180c6834b02a46068d0b194a06945e641c783865d54091c12314a22c5a0e1cbbb1802039c7438cc282cb110c1cd414790e2039a099c0a30046012c1be86dd001204cc44e9663028e63cc160851f2ee656e45eb872130ba200c4008c93213642ec8218b7a828f1dbc414843b00b504ce01186950266012c06181650002051c33890ab06d6050a0b2c13300461a54051804b090e070c8558fd1038e0dac0b241c7827e) (ReplayFast.packedGroup 6 0x3e4430090d280d301a45158b7680d30a94bac4063a0a6336482d405d800a0df202dd90b022a04e484c4057823e000201ec2830c4900e60018038800f001c0098f8e800f00f49f28057007a001c88691110b321eac02e90ac80af00f402d80692222545c003910d21a251844a889cb00c642b4150950121ba00f471d8fd3005650dc3068b3720b225544ee904d0646392c02b851b2206626487d4069a7ca00f2031d51721a200f471d8fd300560114003910d00c6444498d84a5053258e482c4063aa2e001c88690d128c225444e5803d1b4a01cc82c405d830a440a003c03d01b2001402e86692cd242b43e590590536001c86e82770c761964348803d1c763f4c061909730c60cec06780fd183a0c8c18f911105561f349068c6c80bb547401e405b81b2425a01ec03d00b659a4886405baa2e004c33490d1007a3e3c02d880d00ba425c0d69059039a52c202ed51721a2405402d822d2221016ea8b904d0026434480a969912b2233c7c7802d00b6113c82c405b807a1d5415280ae807b00140098f8f215a00f414c82a1053644348a19058807b016c881901500263e3c856802d2a2e434401e894f12b22604467920700f6437400680512c2241648889899287a43ec29d851d29f210d484b405b8026036a01ed0d1202a00d48f49111021244348268426800f44348688007222218cc6a7400780a600bc0849103240e5b1446388cf0c0a09e44ac9503129a14f480a813121f5001601e8007000a0166b3496de800b0164002821280b300f400380770026499490a8274807b01a4452868102d21a0410984cb000e00f405b81cc807b1a0402c864531620d64c45855f000e084c265803d1e0d0166009800724ca1a0410984cb0dea229401e92df04d6005405080b304ea2db45be83591026215c5bc403d915605ac27183df000e613408c92332e2e15cc28186bb007a4e045968001023e01a49e2805d00b6018c02c808f018e1d6c0ec8d0e818f3ea407e8fea80c73474664889500c5023e0478cc109da32fa047c059041607646878d01162a067c688405981ce016406f80c712f2023a002c4cb000902f612a818e816f0014c1740a1800e6622043c3e51fb23df2042c0131ef5020e1c98f1b158a5c74133944908bd01fe3d59543132e149a032c01f0fcd016e03481ee807b063401e40558ae64eaa024cea72cfa218c96c403982fe04da018d68f1fb614cca25402380460e1c011801f113a143429196c30011008e01185770046157c051801f113a0024c5b91fd004a038c40181750b3a545c2ba88090062484c429818520be47ac166963301c2111a018c80902461fb40868cfb19f2225c2f489af137624dc4a58039006230d201cc80922be02f41ac975e8047007c01f91fd30a659a4c71401f8ee209b40098045003e1f0c3e28194803f0114024801f007202dc01181f1073a20b44218041008a012400c8017010e004c00f87d70936126435880551eae4b2c2cb40558ae208c2011c045009200643b7877100461f0c02a85831bf200da02ac01f0092011401c80190ede227442788010a12106a011c01f0072028c44e805b109e200cc1a90251012324a00fc76f0ee2008c02a882b0ee2028c44e80652fb2007c00986970d72115c3c88a471be24cdc9098100803f20ac02a80652fb21a5c35c801e80ab01544158841108a167444e807f16721ae424088092f5a057c061800101da449a03fc76f0ee237e434140558ede1dc402a92df1bf2061c00080658b8e08c202ac84510561ae402a889d081101563b8882b113a1a5c35c8b39108a1dbc0518c931c8e4adc113821d27ca064a01cc0a3140a310c01c83bf160e0f2c222403980722114032889d00aa115c50286970d722ce43b780a300ce1e4422190a70f4203c495c92132226448427b95d1223d00e6be6877100ca227402a8457140a1a5c02d87910f1e120435c8b3918861dbc051884f0752020c033813b2572484c01c807f06260d6c5d5407f997a0d6c03f8c8519062be49d2823703c633ea041c77100ca015435c8697113a115c3c780a30f2210d485380830ede4ae490980390902021489f91152272049439f80131f360444ae891348073165c30f803924e5021605197cd2585020e03280550d721a5c033c01303290156050859d22ee1dc43b78df9006e019444e80a10b3a213c1d48a05252a4b7c67d8c070dc221ec62180a30eaa203c091977719f2225c033805507fe0cf476480831292250431480d3299a237c91b810703ba0b9202ac3a92e46157c2ce936926aa252433489770ef604140b38085297a113402a410586b24da44a2892901a653340e8833680cf1dbc3b892df19f633e4050859d140a4a546038df90146203c0339761199623849ad8d4d089a10bcbef9680814328143b78771252a4b7c67d8c071bf21b8405187a1101e028408297cd02465ddc67c935d029a238444b95d326d64d0c3c48ccb26b6353431492210d3e56144e986cc820b028c58840a19886281405180a1077e2c1a050cc4307820f2c05040878ede1dc4011d2df085a008a032c82b00ca021c8bb8c5c810f28140328c3501462bc44018c2b075e200462d81130b464e940ba8cfa80cb200c50280a300ca050cc8c4065940a028c043812300ca24dc4a0893b136e20040ba8cfb19f24d9c033976124a5021e415917680cb)))) (q (q (ReplayFast.packedGroup 6 0x5bc5d9407d81a6304c68e87870186037c26982450bc601f44098945128227e4496816301c2086406a8341207e33ca070c0df0186134c409855f141e0fac44b8245148a290c4898a3100de00ac2318b1d189e02c40e28301040a055cb4240d39a3a654c06186e90f0e0fac44b80df09a609145228a432a2201247439349136626bc335866f13ea080c3dc869d0e6647ea04ec0df0186134c68e95111376252c4d79237048a027490d8049199219a43388b8306ea512460980d301c20b9a04ecd1d013a0dac627409d86b2037c06184d31a3a54444da89e1135e48dc5c1809d01a60b9c0718544813b304ca24809c81c719a4070c26f0361032e00494a9008500b60e6802c811b542ca8b80c3000e010471d800b0002642414e819d0e12433c31896c5001a584494e910e805b002c00082b9016e4994046931d1dbe38ec003829d0e1200b4867408d80160ae493280b7000202340038709219e18c4073408d9c02002e000804b000e032c0058079aa2e433a005c04b000e157c000863101c2002c7c689f7129e046c03c80e7054a038c05b4079884257ac71d80e5005b079422d400b8002012c00383590e1202dc152800b2bd638ec0168f7123823d9a016c02f0ab62f1482d808d102e4122005c0010e1218c40769461005e156c4ac8951178a3ecc46b89cb01fa19ec03c84d9005a002cb54812c81db3dc4b488f5c81cf3e347e886b320ad03860258007053207340709251129e046c06180e3835a012c000918f000e1c240399215283a067419c8739221d0386014826481b70924001819280d701ac06140cb8e12030a002c0050331030e00280c2817f001405f40c7800a0602062c00503ad02e60028cfa816f00145bf4095800a0252059c005179d029e00280a6815f001427840ab800a24e2050c005032d0246002814e811f0014b88408b800a640a03ec0050a610186002811c809f0014b63404d800a489a016c00500c100567e68fd11eba013400a808f119e2564501802c809b14a4016d5171f8500560458fcb1eba3f4404895170e8a19147e68f5d1b823f0c316802d1f7e129415281ad002a480c2628fbd0242419c1928fc103e24f4a016c02d017225444e5895513362564467862d0f660a84bf4856f302201f48f188970482013402784d305220704a3940919f9a3f440168fd508ca247c7de81ad1f7e545c19782a1156e3f0a045d5171f8610447e88fcd0276315c05c894f12aa27744a889cb01163f544cd8959119e09e40488fbf2a6a1ecc7d992930ada07247e2409189d63f347e896bb1eba335c7e2808f054a198a047c1cd09ea3eca045cfcd0e6a1eaca918ee7335e3ef47df803f000e39140d68fb280ef001409e406d8e12001a02bc05b000e01b402b82590bde01c60028cfb178e1b1467f802501460b541624057800a016c00380110002015c06281e480db17c42fa849a80b7004401d804b0012542c320803f006e457c303840f0106504c9bc845f267e587400a80190c1e155c1a286ad0d1617d405540118cd2389c02d82fd2cd2457c00e808301160aa42908011000e0aa400e8e270cd201b40c8401198ae00ec35e807707d2004419790051ece3f6c7d780711ff90046b46801080db001467d8a05094601b465e80f707ce023c800909d1f7e41ac943913b05b60aba047ca050e22110a045c00500b659a431d924500321f2c21b8c9f063100467bd9001213a3efc8358011019501de992832f200a3ebc4848ffc80e35cb44a989d512b2235c4a791d10c5e582caff92912a1255ac07d933480b700ecb3486068077545c8698077221e18b401d807122be016c0d6905b2cca33947c84071800a01dca8b8071011e022c003804b0012504ca85864126f200fc01b9415081e005400c860f267e117c1a291930aae37e418c86ad0d161df41d98ab30155022e04782fd00e20ea401d951721a601dc887862d202e022c937809b003a599415281ff1f22416cbc994b0811741f435086bd21a600d47ea944b011602448e486c9254e1fd40e89421192e4a0a047c07120fa405c84c8321215e012c00386a12a2e434c03b910f0c5a00d40478fd52896022c04891c907164a9c40781bb07c5023e80b8321215e59947c8804b000e01c483e951721a601dc887862d0822039404d905b03fe193cbc9969906a2253c18188108117434c01a8fd51212050446a4071a02e020c84c8321215e00eca8b90d300ee443c31696651f2201c4672905a80e30014b328f910096001c1ac83a90076545c8698077221e18b480b82a501ca485474481ad16fe09941338fd5069252641768709002e185470f800128d6591c22b8347011e17e48f194c480770014a8b90d300ee443c3169017006a0a640e6803b00b642649379379064204847ea90af2cca3e44038941b04ca485417582ed002e0d2470f946b08ae023c0459793145617c441f8404811f016c80b81bb03a20f9441f999480e3001c7ea972d129e1044a25907d00e257fa01dc077039a0a64887951721a606b48af90af003a4de41508fd5000e3e44b96803b26c6253c13f82e323a24aa203bd1b91c4e3e44a8b90d305320acc154915f215e57f482d805100ee023c3008006811f439c7138f910c76405c0048037093a0e5c83e953912e2233c8ed84db1b4501de7138f9120b6014403b8007001200dc075817a80ef) (q (ReplayFast.packedGroup 6 0x5cc0bf80030c2a46c444580630bbe512cc95824c804f001c00a95170216004c62b8fdb20263d9c80b893d24aa020c15092af004e626480340a98026001c7b392491f1a4f94041803d1f223de43d6832300c9027601e809d2492020c03d409daa2e355c01e80070216005c04e91a712b223ac6c280a92486020c84a40a982760a8472896c5007662e204ecfd11ca23f5203dd9a31ef100f6a8b8017219e5a3c86980830f5a64ac8444029802e0054322929d24d65074a8b8435003200a414c8069007a3dfcb478fc3200a433484483210242361447188e5023622d44c088c9240e430c73c90c90f620c24862838b254101a63df841a807b001c3188359283a0ae414c801724d64a74014951708562564467803d1ece581c903901b08ce401a01ec01724d6001c94e8029085625644758631283a0a6421a8d851f7a3de484981d1059d005e5028069002a01ec83686450f9e04243eb961f283a09b415c80172ed61a5c2ed86b7007a1ad203dc7cf003e04243eb961f253a0f7400b941d07ca06ac15c864509be3bec9e988072ed6176a034c0150abe01a40518023113a15dc50282070aea4f8c5c2859d2a2e004c188807324aa110c81b407387b6061471e96032b4612f439d97871d5a0ae2034c089000d0196317806513da255c8d38429005e3d72032c6090d8a02e2031c2eb0371005600a9603002a389cb348194802b004c054951700e60dfc1bd8161283a568c1338463145602ec00a8063035a5c3405c81530ce201a2031c0a90096001c032807306f65074ad182670176005416e837f039a018ccb28b8080e702a40258013019201cc9f28645283a49e49c6826d070e0e0400b8019233e01ec22f809d24fa4ec43ba409d83ee001c0638765011101ee83696fd27de16d4c574073815203240e680132a2e012c003806522e601cc62b8a2b00c6646c056842912b2233c03d805101624122031c1cd0152012c00395170026019406280630106512c92181cf2491018e5158c5722e60734003970d01a6027482d8063332e2ada04ec42912a2272c6b186c5013a52c40a38f9081a73de4a58904481930a9490a40c5ad1e434c7bf90cf200a020c48f908880e7004c054951700960194ad18073000605c40be93e105320e0430a80c507ca03247e190d31efe412c867802b00a24ab40d240c9901e0a64064944b248645a492440c983723a0c06340c58532012cc8d80b10c8502a6009819527ca02a499b888b2eb21f9c054825504a60312032c0131f123f34064803f000e0b6c83a80652a2e432c04180892122028c0699105045a03cc8078b8d0a364b9c87a40d3aa2e432c9f2941d108a0a6415283952962414a032c03f000e022405180652b0604fa064cfcd31ba42e400382d7022e41d204bc0131eb900b67bf802d209611ac04b90c481832564007c0b5001d02c600382dd2d5a11c47ea40ad9eba0b747be409da02e3d9c80981cf20090256152812b1fe50056b3296690029022602486c501850216450852c806f136c01b407d8146121404d8024809b210c41c88450bb61d1435884af009a592428b4077813604a436740498092345c03e8cc900ee02140aa8c8106b6313a042c07d199201dc68e8369189d01de03e8cc90092345c0108b1d01be030cc54894911ea01dc03e8cc901be030cc54894713c2252449f80491a2e008458e80852baa61b40448cf31826373c5478d11089a33fc0d085a70b0d0216334809500fa33240248d1700422c7406f80c3010a34740aa96731eee32046848cf302b212a2042cc4f00fa332406f80950092345c042809d1a1102169d9806f01090276a3e8cfe812b030c03e8cc91132012468b8021163a291406f8a4306b262a44a2892d012a34740568001018202743388c810f0e313c7ec830109b633cc51998a1203a014c05881f2818302b4000807d1992037c06183590092345caea84db19e502b603e8cc901be030c1ac98a9129223d40248d1700422c7403bc0771b9e047c68896f5189d025603e8cc901be030c1ac98a9129223d40248d1700422c748bb8c4f0b76025467f409d81860dfc1bd8d691a390256b7a8d1080fb030c04a8b8300fa0e141d08d1d0ce2209c795409580924e8468b407d8092103c68b40498186225c06f84d30bc601f458e83b7009233241de8bd28093178c024807d076e2c7406f80c310120ea43c48bd280fb037c12280c309a601f42af967d136624b402485751a1209240608ca9012a081c6278c8128ae0d741c18b82812b012403e80c10abe178c5f0809480fb012406f80c309a601f404e8a05199202949ae409d81be027403780c300fa390c2608b1c80fb178c1db807d0b3a03d41e2407d813a01bc03e8c810092030c44b80df09a60d641c282fb1992313c060921b122632a45f080c8813b027406980ad05f5034e04e859d0bc612341db409d8092037c06184d3013a0d641c299b0813b037c12280c309a65f744da88dd136248c40548195163a04ec29f8bd280fb01242f180df0186134c0b0837f01b601f466483b71fb24d7203ec37f2299012668e804932a60272024cd1d190201241af8c4e8093320468e80df0186134c122807d0ce2654c024407d9a3a1e1c061889701be134c2f18b8301a6304c03e8cc900ba031c99f80ef0502094c1c080d52a2226cc4fa96a30f7103562af89f9245a) (ReplayFast.packedGroup 6 0x228402a917706b2003c0308de304b20ed409a82c8801f106c030400da2ee0b544508021058a52a426d88a12756002c02a82550b0a52a4010951702121d542af818d06b20ea40e6800d03e223643bf997d170202dc44887b913f6252c16580b6801b552c0bc808f1e3e026c32284991bb20132005d4a91142002c8bb80552756545c00682d509b6003c41681090b6e06c40e6978f16ee2e0400a847916ae3864a3e8b6c802b060c0de8250801f0084042400da5ba460c21a92d2801700840429517001a003c00b88a1105a21f4005805f05020954cdb400b91420034416887d052e12e400f8017002a10d41d4825500aa002c37f82ed05e2144c2c6801325965f049d880aa802f2284416887d003e0084909829704aa015400582f111150056450801f001a12e45d7400f801a2284010800f105a21f4363886f0d96484c05e400f914212e400694a909b6228442487fd10061924a8b800f00aa5e3c04f8060801f52a4450802105824be42fb8294801b05840068353086a2284424813304aa004c0c7400d801a1914969400da5a61e4c3cb8778801720e446c4005800a38ec00a800b001a003c0c2817302fe41ecb4693e12b4618540d8964700c61cea007c0130032001471d800b0276003c0138359002e001c06c80b930261864362822a8033001400793e106b2568c8d886151c760054022845f02e605fc00183e5100600649e380730346018cc4d4019801e001400183e5101e38ec00693e5001604ec013803d015200bc9f083592b4646c414c80070216545c214895912aa254446789dd1396126c24c93f1240e436cb7790de801f00149f2800d1c76002c00b800700ca0b7485e90c101121eb4051813e801b580c002400bab6a0016a8b8005001e0074af5941d0532587c322800700160a9400680ad323618c4b62805120920b747d9400d800a003c00e941d0c8a57acb0f829900160dec1368019233e0e0415280150f8205e40c580172af2117c0348f1307ca20e44168c5700520054abc8109002e001c0068f7f219e5a3c7e190c92096422486691170c5223c439f844b03a205142ed81490d82238c1fe90c2801b00542af80070c62034c09088bd001a066c0e88f5c801b581ca5880b51f65002e00b80072002427483d8f7b0c625b14935800d00d23bac45e40058026545c00e8005002a065402080e5047e09940e68381002a001c04480a3013612843214005803a001c0129669021600147b39005202600bc04480a300ee27dc00b8faf012a0242002c0252cd2002c00e8007000a00ec05780a3006100160129669001659a42af801d000e003c04480c3014600d4299803101e601f47e8801700ae00141c080e8806b00740038089014600c4198827b00fa42c4041968e8063310c0a59793090a079a014cf67200a52c47f94025804a003cc6b802900d60002014c00f215e400484e802523d2253c45a805d093a007400384cb005212142358fbf2b164282014c0250abe003c00e8007215e18bcc6b909d200200d48cb8147210a02e4014825301d100a605c90a900ba4b2c755818f0a825b5c2838017140a33e49c4993902da256cbb04025803a001c00798d7023e00042f785f500e10076007804b0012545c800909d0026065400e805b215e635c08f8001090e17bc7758622803b012c0048e7d004209542079517001e065475581770a26426cc64840c801f0d6400780092a2e103c009801d032a3aac12a85730aee1c8c0658513090616ca00ec00f00260d64004840f2a2e032c241825922ee1c8c5c5400f86b2003c00e835900ce00a4009800f000e00c4023808d01121214af580248063505c0074029801e0104ca0800f000e0b640098041005200c47ba4029801e001c16c8041005241e4018c45501460222014c00f000e0b64a8b801305420234242802902521b3c83781d320ed00a61ac8188801f001c007803100a600a402780659f820d6404480a32fce1282027c007002a004c056804f0abe0d6416e90bd0c52545cc8d8b3701860224b0390490e12028cbf380b52fa203acc9a4053800e003c018805300ca0b7404b406580a6004c7be4053800e014c027807500ca42f203ac04f00a6001cb5680658c525b14a8b991a809f01bcc9680468063003c00b83590ba602fc5d740299f8a0b74859400faa2e003c00a81090026013c62b8011006260a40144031a492020c0324029802e149400380312d1e020c01440318a4a09dcb9f860080533f0c844904b03d2014446388e300ea02d4ab7400f8026003c0278015000e0d6401495170216027462b81e524aa079c0188e8f00ca0a8413382b900f6434c3d692af3132430a03dc533084e581c01d80c080cb01ec7bf400f8026013c31d86450c8e189c00b809d03ca079c72890d31f2200ecb4c82a112b2003cb03404f800e009c7ed8083014e013c31d86470c8a401480b893d00c9029e013806f1c4e02a2027cfdb0106009c0038359009e404c014815d007a405c032c60300c9013e1ac8eab1fb6020c7ff8017002a14947f992dd067602ec02787d904ee1a3417c86572b820b4422b85f5014d009e00b801506b2009c08485250c764f847d78fdb202e3fcc04192dd0c063ffc19d80b081773d9c80d80ce816314bc0878c25016a028c57440278026009c9f28028804f004c00b801506b2009c9f095a301b2))) (q (ReplayFast.packedGroup 5 0x1d740128bad06be00848574025803e004c012401d8042441200dc0c3003e4834451886d110e0e049de8a05001e157c0008033002e006c011802b004e1ddc00e4033803e00140078001140a2fbc5f6875d00631ddc01d4029a7ca42ba00ac0b317e200545a7402181ae4a7200ac0151761007e014800524ca5074ad18031003e002c2b980210aee00d200fc029283a568c9328005003e00c65158bc68053003c01480112fc100a600780290042002c1f291472a2e42c400980870bc60a6485e8031007e42e403f90c127ca065415d86428063003c01480210016451c1f28001000a400c56e8141178d00a6014838706b20014050905d306100a600f97e10052001400f8013032a4f94bac8bd08053007c00981eb0329007e01980050142003c000855f006260c4014801f065500d600281510d0e2eec5e88049178e2f247ec808080670014050855f0d0e60c2018c0050aee02842ba855f00520294643402f800a30dc01d401180020424008402d800e4274823863119c9008ea24802280570bdc0114029800a0284beb402787263c6a00bc4d3049e26dc00b402584a60094cbe401b819a59fc755855f00de006a012c0012431008e0028b988023545c008401d8c0e00ea000c185004a030c00e8001004e002c02480290eee103c2f180450046010c8cb809909b600e2014c577004f017401180091c76545c24d84990962000c0bf888a804b0614b0190ab01b24254007832327ca443a011d603004617bc01380cb000e00940004027804617bc00080cb00da030a011c0230002009c00e80c2804f002401180012c06001c012c0791c763f440098f8d000a18c456c402388fa38ec0098009000e580c0028025219e3f443188027004611ac872402588fa38ec0098009000e413402e846b093a00a42088027129e09e40158025005d00ae02e8045096a000c0bf85428053017424e8009209a036471d8013000e580c00290c51efe3f0c84480292b164714015897112da203c46b89872a4a06ec2e7857b005a4324973813101ba42c2016c0130e7e049401681c909f500be7c1958d21a900a68628f7f1f86430c34f80930bb1009eb9689f71eb9009600480070d3e036471d8013000a253c4a9827913aa049c40780231eba3ef47e282610c9a541447e853b0e621cdc39f93d325723faa011c95911ae00cc068401d8996032c036401980b2073200bc6e91236279432880e30e2500563c383650ce21ef2007c0051739003612d88af2b59002e2e394a9006e002c450802328fd002e0028bc7001652a423f88432b6a0962005c8a12756003400582a52952002c00682d501d606142fb94a92a2e) (q (ReplayFast.packedGroup 4 0x60018005003e030c1f08a0501f2000452b8671001e0dac00880ff01462b749ef81028003007c0028003140a03e49068381114603fc007875d0002009400e815b0052008a000c01f000a000c90688a301fe281407c800f0eba000401840038006568c061801f000a004c269824500120ddc1ac8007000628140078015002e4f3cb34941d1172022cb9440178186001400f8253140a2fc45a786712c262f948318018802b006c00f4013803e00140018a05001e2fb40098bef0023568c00840138186007c0028003169628145f6867100120ddc5d6800f25664f3c5dc83a9124e1d7c5ed40118eba507401d4009800e000c009992e800f030c002801f000600240038a05001e157c0008011031a0ddc00b824f136659a44fa8021002a4f3c932941d019222e408581cd084a09ec67299968043007c00780030002006e502880f283a00ba00bc0051799004600f800500022814934801128862cfc7bd9517242a07340164003803e483445180490186007c00293bd241a003c00d8021002e008c0018add0276134c44383a9070228142d792eb042a4cc4037922f1d79008e00f80050702094c502967f0b1e150475e40178186007c90688870702429c00e801700260c8c01181951c7a4242010c01f000a006c90688a3070228140078bef17da) (ReplayFast.packedGroup 1 0x2007c0048003000a001c02c808b104e06a4887400180024e8400f40098002103c00f40078002003400f40038016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38965 : (runProg 6 (evenMask 217) (s38965,get4 s38965 0) p38965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h86 h88 h90 h100 h102 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s38965 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3153 127),(R (R Z7083 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z718,Z3873,Z718,Z718⟩,⟨(R Z1631 u24 24),(R (R Z5454 u36 36) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2504,Z6144,Z2504,Z2504⟩⟩,⟨⟨Z173,(R u127 Z3260 127),Z7467,Z173⟩,⟨Z949,(R (R Z4819 u90 90) u106 106),Z949,Z949⟩,⟨(R u102 Z1963 102),(R (R Z5616 u36 36) u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2680,(R (R Z6379 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R Z374 u24 24),Z3500,(R (R Z7558 u24 24) u88 88),(R Z374 u24 24)⟩,⟨Z1238,Z5134,Z1238,Z1238⟩,⟨Z2125,(R (R Z5774 u36 36) u100 100),Z2125,Z2125⟩,⟨Z2855,Z6568,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z605 76),Z3697,Z7852,(R u76 Z605 76)⟩,⟨(R u76 Z1437 76),(R (R Z5275 u36 36) u100 100),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2302,Z5956,Z2302,Z2302⟩,⟨(R u63 Z3019 63),(R (R Z6797 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3200,Z7117,(R u65 Z27 65)⟩,⟨(R u79 Z744 79),(R Z4379 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,(R Z5517 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2535 113),Z6252,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z227 65),(R u127 Z3293 127),(R (R Z7504 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z990,(R (R (R Z4861 u36 36) u100 100) u106 106),Z990,Z990⟩,⟨Z1980,(R (R (R Z5665 u36 36) u100 100) u106 106),Z1980,Z1980⟩,⟨(R u49 Z2707 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3559,Z7637,(R u1 Z414 1)⟩,⟨Z1291,Z5166,Z1291,Z1291⟩,⟨Z2147,(R Z5818 u106 106),Z2147,Z2147⟩,⟨Z2899,Z6615,Z2899,Z2899⟩⟩,⟨⟨(R u15 Z622 15),Z3737,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1495,(R (R Z5335 u86 86) u90 90),Z1495,Z1495⟩,⟨Z2351,Z5995,Z2351,Z2351⟩,⟨Z3071,Z6842,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3220,(R (R Z7293 u24 24) u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z762 15),(R (R Z4580 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1810,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1810,Z1810⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6311,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3326,(R (R Z7521 u24 24) u88 88),(R u102 Z277 102)⟩,⟨Z1038,Z4890,Z1038,Z1038⟩,⟨Z2024,(R (R Z5712 u36 36) u100 100),Z2024,Z2024⟩,⟨Z2757,Z6476,Z2757,Z2757⟩⟩,⟨⟨Z478,Z3614,Z7684,Z478⟩,⟨Z1366,(R Z5195 u86 86),Z1366,Z1366⟩,⟨Z2204,(R Z5838 u106 106),Z2204,Z2204⟩,⟨(R u113 Z2940 113),Z6675,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z678,Z3769,Z678,Z678⟩,⟨Z1512,(R Z5369 u86 86),Z1512,Z1512⟩,⟨(R u102 Z2382 102),(R (R Z6045 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3099,(R (R Z6948 u24 24) u88 88),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 Z3239 63),Z7359,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4788 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1901 102),(R (R Z5571 u90 90) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2634 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3399,(R (R Z7539 u24 24) u88 88),(R u79 Z331 79)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5084 u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2064,Z5749,Z2064,Z2064⟩,⟨Z2806,Z6536,Z2806,Z2806⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3647,Z7753,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1399,(R (R Z5237 u36 36) u100 100),Z1399,Z1399⟩,⟨Z2243,Z5857,Z2243,Z2243⟩,⟨Z2982,Z6721,Z2982,Z2982⟩⟩,⟨⟨Z697,Z3829,Z697,Z697⟩,⟨(R Z1550 u86 86),(R (R Z5402 u86 86) u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6095,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3118,Z6994,Z3118,Z3118⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3164 127),(R (R Z7087 u24 24) u88 88),(R u1 Z7 1)⟩,⟨Z722,Z3878,Z722,Z722⟩,⟨(R Z1654 u88 88),(R (R Z5467 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2511 49),Z6152,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u76 Z184 76),(R u63 Z3265 63),(R (R Z7491 u24 24) u88 88),(R u76 Z184 76)⟩,⟨Z953,Z4827,Z953,Z953⟩,⟨(R u102 Z1967 102),(R Z5637 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2688,(R (R Z6384 u24 24) u88 88),Z2688,Z2688⟩⟩,⟨⟨(R Z379 u24 24),Z3517,(R (R Z7562 u24 24) u88 88),(R Z379 u24 24)⟩,⟨Z1260,Z5143,Z1260,Z1260⟩,⟨(R Z2134 u106 106),(R (R Z5778 u36 36) u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2871,Z6584,Z2871,Z2871⟩⟩,⟨⟨(R u76 Z609 76),Z3708,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1442 u90 90),(R Z5293 u106 106),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2326,Z5972,Z2326,Z2326⟩,⟨(R u63 Z3036 63),(R (R Z6801 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨Z35,Z3208,Z7132,Z35⟩,⟨(R u79 Z748 79),(R (R Z4515 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1736 u36 36),(R (R (R Z5522 u36 36) u90 90) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2542 49),Z6272,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z238 65),(R u127 Z3297 127),(R (R Z7508 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R u82 Z1000 82),(R (R Z4865 u36 36) u100 100),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2001,(R (R Z5671 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u113 Z2727 113),Z6412,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3566,Z7642,(R u65 Z437 65)⟩,⟨Z1298,(R Z5173 u106 106),Z1298,Z1298⟩,⟨Z2151,(R Z5822 u106 106),Z2151,Z2151⟩,⟨(R Z2908 u88 88),Z6628,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 Z646 79),Z3745,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1500,(R Z5341 u86 86),Z1500,Z1500⟩,⟨Z2358,Z6004,Z2358,Z2358⟩,⟨Z3082,Z6873,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3224,(R (R Z7309 u24 24) u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4637,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1815 u100 100),(R (R (R Z5547 u36 36) u90 90) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2594,Z6324,Z2594,Z2594⟩⟩,⟨⟨(R u102 Z291 102),Z3352,(R (R Z7525 u24 24) u88 88),(R u102 Z291 102)⟩,⟨Z1063,Z4900,Z1063,Z1063⟩,⟨Z2029,(R (R Z5716 u36 36) u100 100),Z2029,Z2029⟩,⟨(R Z2776 u38 38),Z6492,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z483 u12 12),Z3618,Z7712,(R Z483 u12 12)⟩,⟨Z1376,(R (R Z5201 u86 86) u106 106),Z1376,Z1376⟩,⟨Z2218,(R Z5843 u106 106),Z2218,Z2218⟩,⟨(R u113 Z2952 113),Z6684,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z683,Z3793,Z683,Z683⟩,⟨Z1516,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1516,Z1516⟩,⟨(R u102 Z2389 102),Z6051,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3106,(R (R Z6952 u24 24) u88 88),Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 Z3248 127),(R (R Z7398 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z4795 u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u102 Z1951 102),(R Z5581 u90 90),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2647,(R (R Z6364 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z341 79),Z3418,(R (R Z7546 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1155,(R Z5102 u90 90),Z1155,Z1155⟩,⟨(R Z2081 u100 100),(R (R Z5762 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z2815 63),Z6543,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3663,Z7758,(R u79 Z555 79)⟩,⟨Z1407,Z5247,Z1407,Z1407⟩,⟨(R Z2263 u36 36),Z5864,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z2989,Z6738,Z2989,Z2989⟩⟩,⟨⟨Z705,Z3842,Z705,Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5411 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2477,(R (R Z6115 u24 24) u88 88),Z2477,Z2477⟩,⟨Z3122,Z7015,Z3122,Z3122⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3185,(R (R Z7091 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R u15 Z730 15),Z3882,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5471 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),Z6163,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z200 1),(R u63 Z3269 63),(R (R Z7496 u24 24) u88 88),(R u1 Z200 1)⟩,⟨(R Z965 u81 81),(R (R Z4839 u36 36) u100 100),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1971 102),Z5652,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2696 u100 100),(R (R Z6389 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z400 u88 88),Z3528,(R (R Z7566 u24 24) u88 88),(R Z400 u88 88)⟩,⟨Z1277,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1277,Z1277⟩,⟨Z2139,(R (R Z5782 u36 36) u100 100),Z2139,Z2139⟩,⟨(R Z2883 u24 24),Z6596,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u76 Z613 76),Z3719,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1471,(R Z5297 u106 106),Z1471,Z1471⟩,⟨Z2339,(R (R Z5976 u24 24) u88 88),Z2339,Z2339⟩,⟨(R u127 Z3050 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3212,Z7149,(R u1 Z40 1)⟩,⟨(R u79 Z752 79),(R (R (R Z4563 u36 36) u100 100) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1783,(R Z5531 u90 90),Z1783,Z1783⟩,⟨(R u49 Z2547 49),Z6284,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z249,Z3316,(R (R Z7512 u24 24) u88 88),Z249⟩,⟨(R u82 Z1010 82),Z4879,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2007,(R Z5692 u106 106),Z2007,Z2007⟩,⟨(R u113 Z2738 113),Z6443,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3581,Z7648,(R u65 Z447 65)⟩,⟨Z1307,(R Z5177 u106 106),Z1307,Z1307⟩,⟨Z2155,Z5827,Z2155,Z2155⟩,⟨Z2912,Z6652,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z657 79),Z3759,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1504,(R Z5351 u86 86),Z1504,Z1504⟩,⟨Z2367,Z6016,Z2367,Z2367⟩,⟨Z3088,Z6898,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3228,(R (R Z7314 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4757,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1886,(R (R Z5559 u90 90) u106 106),Z1886,Z1886⟩,⟨(R u49 Z2609 49),Z6336,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3372,(R (R Z7529 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5060,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2040,(R Z5735 u106 106),Z2040,Z2040⟩,⟨Z2781,Z6504,Z2781,Z2781⟩⟩,⟨⟨(R u76 Z496 76),Z3633,Z7725,(R u76 Z496 76)⟩,⟨Z1389,(R (R Z5212 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2229,(R Z5848 u106 106),Z2229,Z2229⟩,⟨(R u113 Z2958 113),Z6700,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z689,Z3810,Z689,Z689⟩,⟨Z1520,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1520,Z1520⟩,⟨Z2401,Z6067,Z2401,Z2401⟩,⟨Z3110,(R (R Z6956 u24 24) u88 88),Z3110,Z3110⟩⟩⟩,⟨⟨⟨Z147,(R u127 Z3252 127),(R (R Z7402 u24 24) u88 88),Z147⟩,⟨Z922,Z4802,Z922,Z922⟩,⟨(R u102 Z1955 102),Z5604,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2665,(R (R Z6370 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨Z349,Z3454,(R (R Z7550 u24 24) u88 88),Z349⟩,⟨Z1174,(R (R Z5108 u90 90) u106 106),Z1174,Z1174⟩,⟨Z2096,(R (R Z5766 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u127 Z2837 127),Z6551,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z594 76),Z3670,Z7766,(R u76 Z594 76)⟩,⟨(R Z1418 u12 12),Z5264,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2274,Z5870,Z2274,Z2274⟩,⟨Z3002,(R (R Z6765 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨Z709,Z3858,Z709,Z709⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5417 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2492,Z6128,Z2492,Z2492⟩,⟨(R u63 Z3126 63),Z7036,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3196,Z7104,(R u65 Z21 65)⟩,⟨(R u15 Z735 15),Z3886,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5509 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2528 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z213 1),(R u63 Z3273 63),(R (R Z7500 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z970,(R Z4852 u106 106),Z970,Z970⟩,⟨(R u102 Z1975 102),Z5659,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2700,(R (R Z6394 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R Z404 u88 88),Z3540,Z7594,(R Z404 u88 88)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5154 u36 36) u100 100),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2143,(R (R Z5786 u36 36) u100 100),Z2143,Z2143⟩,⟨Z2888,Z6607,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z617 76),Z3727,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1482,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1482,Z1482⟩,⟨Z2345,Z5987,Z2345,Z2345⟩,⟨(R u127 Z3061 127),Z6815,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3216,Z7160,(R u65 Z63 65)⟩,⟨(R u79 Z757 79),(R (R Z4573 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),(R Z5537 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2570 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3320,(R (R Z7517 u24 24) u88 88),(R Z270 u38 38)⟩,⟨(R Z1021 u88 88),(R Z4884 u106 106),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2015,Z5706,Z2015,Z2015⟩,⟨(R u113 Z2745 113),Z6460,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z455,Z3591,Z7674,Z455⟩,⟨Z1341,Z5187,Z1341,Z1341⟩,⟨Z2162,Z5834,Z2162,Z2162⟩,⟨(R u49 Z2926 49),Z6660,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z669,Z3763,Z669,Z669⟩,⟨Z1508,(R Z5359 u86 86),Z1508,Z1508⟩,⟨(R Z2374 u38 38),Z6031,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3094,(R (R Z6932 u24 24) u88 88),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z3234 63),(R (R Z7318 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R u79 Z793 79),(R (R Z4774 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1896 u38 38),(R Z5565 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2623 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3392,(R (R Z7535 u24 24) u88 88),(R u15 Z317 15)⟩,⟨Z1085,(R Z5066 u106 106),Z1085,Z1085⟩,⟨(R (R Z2056 u36 36) u38 38),Z5743,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u102 Z2791 102),Z6519,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z531 15),Z3641,Z7731,(R u15 Z531 15)⟩,⟨Z1394,(R (R Z5228 u90 90) u106 106),Z1394,Z1394⟩,⟨Z2238,(R Z5852 u106 106),Z2238,Z2238⟩,⟨Z2969,Z6712,Z2969,Z2969⟩⟩,⟨⟨Z693,Z3816,Z693,Z693⟩,⟨Z1542,(R (R Z5398 u86 86) u106 106),Z1542,Z1542⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6080,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3114,Z6972,Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u127 Z3256 127),(R (R Z7408 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z940,(R Z4814 u90 90),Z940,Z940⟩,⟨(R u102 Z1959 102),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2671 u36 36),(R (R Z6374 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z360,Z3460,(R (R Z7554 u24 24) u88 88),Z360⟩,⟨(R Z1180 u88 88),(R Z5120 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2108,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2108,Z2108⟩,⟨(R u127 Z2847 127),Z6558,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 Z601 76),Z3688,Z7836,(R u76 Z601 76)⟩,⟨Z1427,(R (R Z5271 u36 36) u100 100),Z1427,Z1427⟩,⟨(R (R Z2289 u100 100) u106 106),Z5883,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z6793 u24 24) u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z714,Z3863,Z714,Z714⟩,⟨(R Z1627 u24 24),(R (R (R Z5421 u36 36) u90 90) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2500,Z6136,Z2500,Z2500⟩,⟨(R u63 Z3138 63),Z7065,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3154 127),(R (R Z7084 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z719,Z3874,Z719,Z719⟩,⟨Z1644,(R Z5457 u106 106),Z1644,Z1644⟩,⟨Z2505,Z6147,Z2505,Z2505⟩⟩,⟨⟨(R u76 Z175 76),(R u127 Z3261 127),Z7488,(R u76 Z175 76)⟩,⟨Z950,(R Z4822 u90 90),Z950,Z950⟩,⟨(R u102 Z1964 102),(R Z5633 u106 106),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2682,(R (R Z6380 u24 24) u88 88),Z2682,Z2682⟩⟩,⟨⟨(R Z376 u24 24),Z3505,(R (R Z7559 u24 24) u88 88),(R Z376 u24 24)⟩,⟨Z1239,Z5137,Z1239,Z1239⟩,⟨(R Z2130 u106 106),(R (R Z5775 u36 36) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2859,Z6571,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z606 76),Z3699,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1438,(R (R Z5276 u36 36) u100 100),Z1438,Z1438⟩,⟨Z2303,Z5959,Z2303,Z2303⟩,⟨(R u63 Z3023 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3201,Z7121,(R u65 Z28 65)⟩,⟨(R u79 Z745 79),(R (R (R Z4381 u36 36) u90 90) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5518 u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2537 113),Z6256,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z232 65),(R u127 Z3294 127),(R (R Z7505 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R Z995 u24 24),(R (R Z4862 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1983,(R (R Z5666 u36 36) u100 100),Z1983,Z1983⟩,⟨(R u49 Z2712 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3561,Z7638,(R u1 Z415 1)⟩,⟨Z1292,Z5167,Z1292,Z1292⟩,⟨Z2148,(R Z5819 u106 106),Z2148,Z2148⟩,⟨Z2902,Z6619,Z2902,Z2902⟩⟩,⟨⟨(R u15 Z630 15),Z3739,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1496,(R (R Z5336 u86 86) u90 90),Z1496,Z1496⟩,⟨Z2352,Z5996,Z2352,Z2352⟩,⟨Z3073,Z6847,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3221,Z7304,(R u65 Z68 65)⟩,⟨(R u15 Z766 15),(R (R Z4585 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1812 u100 100),(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2575 113),Z6312,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3327,(R (R Z7522 u24 24) u88 88),(R u102 Z282 102)⟩,⟨Z1046,Z4894,Z1046,Z1046⟩,⟨Z2025,(R (R Z5713 u36 36) u100 100),Z2025,Z2025⟩,⟨Z2764,Z6482,Z2764,Z2764⟩⟩,⟨⟨(R Z480 u12 12),Z3615,Z7685,(R Z480 u12 12)⟩,⟨Z1369,(R Z5196 u86 86),Z1369,Z1369⟩,⟨Z2210,(R Z5839 u106 106),Z2210,Z2210⟩,⟨(R u113 Z2943 113),Z6676,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z679,Z3771,Z679,Z679⟩,⟨Z1513,(R Z5371 u86 86),Z1513,Z1513⟩,⟨(R u102 Z2383 102),(R (R Z6046 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3100,(R (R Z6949 u24 24) u88 88),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 Z3241 63),Z7361,(R u65 Z126 65)⟩,⟨(R u82 Z906 82),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u102 Z1906 102),(R Z5573 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2635 113),(R (R Z6360 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3412,(R (R Z7542 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1129,(R Z5087 u86 86),Z1129,Z1129⟩,⟨(R u102 Z2070 102),Z5750,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u63 Z2808 63),Z6539,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3649,Z7754,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1401,(R Z5240 u106 106),Z1401,Z1401⟩,⟨Z2245,Z5858,Z2245,Z2245⟩,⟨Z2984,Z6728,Z2984,Z2984⟩⟩,⟨⟨Z702,Z3830,Z702,Z702⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5404 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2454,Z6100,Z2454,Z2454⟩,⟨Z3119,Z6998,Z3119,Z3119⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3165 127),(R (R Z7088 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z723,Z3879,Z723,Z723⟩,⟨Z1655,(R (R Z5468 u36 36) u100 100),Z1655,Z1655⟩,⟨(R u49 Z2514 49),Z6155,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R Z190 u100 100),(R u63 Z3266 63),(R (R Z7493 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z960,(R (R Z4828 u36 36) u100 100),Z960,Z960⟩,⟨(R u102 Z1968 102),Z5639,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2691,(R (R Z6386 u24 24) u88 88),Z2691,Z2691⟩⟩,⟨⟨Z383,Z3521,(R (R Z7563 u24 24) u88 88),Z383⟩,⟨Z1261,Z5144,Z1261,Z1261⟩,⟨Z2135,(R (R Z5779 u36 36) u100 100),Z2135,Z2135⟩,⟨Z2880,Z6587,Z2880,Z2880⟩⟩,⟨⟨(R u76 Z610 76),Z3710,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1447,(R Z5294 u106 106),Z1447,Z1447⟩,⟨Z2327,(R (R Z5973 u24 24) u88 88),Z2327,Z2327⟩,⟨(R u63 Z3037 63),(R (R Z6802 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3209,Z7133,(R u1 Z36 1)⟩,⟨(R u79 Z749 79),(R (R Z4516 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1737 u38 38),(R (R Z5525 u90 90) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2543 49),Z6276,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z239 65),(R u127 Z3298 127),(R (R Z7509 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1004,(R (R Z4866 u36 36) u100 100),Z1004,Z1004⟩,⟨Z2002,Z5681,Z2002,Z2002⟩,⟨(R u113 Z2731 113),Z6428,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3572,Z7645,(R u65 Z440 65)⟩,⟨Z1300,(R Z5174 u106 106),Z1300,Z1300⟩,⟨Z2152,Z5823,Z2152,Z2152⟩,⟨(R Z2909 u88 88),Z6632,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z647 79),Z3746,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1501,(R (R Z5345 u86 86) u106 106),Z1501,Z1501⟩,⟨Z2360,Z6008,Z2360,Z2360⟩,⟨Z3085,Z6877,Z3085,Z3085⟩⟩⟩,⟨⟨⟨Z88,Z3225,(R (R Z7310 u24 24) u88 88),Z88⟩,⟨(R u79 Z786 79),(R Z4661 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1817,Z1817⟩,⟨(R u49 Z2596 49),Z6328,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3355,(R (R Z7526 u24 24) u88 88),(R Z294 u86 86)⟩,⟨Z1064,Z4901,Z1064,Z1064⟩,⟨Z2030,(R Z5725 u106 106),Z2030,Z2030⟩,⟨(R Z2777 u38 38),Z6495,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z484,Z3619,Z7713,Z484⟩,⟨Z1381,(R Z5204 u86 86),Z1381,Z1381⟩,⟨Z2219,(R Z5844 u106 106),Z2219,Z2219⟩,⟨(R u113 Z2953 113),Z6688,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z684,Z3794,Z684,Z684⟩,⟨Z1517,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1517,Z1517⟩,⟨Z2390,Z6059,Z2390,Z2390⟩,⟨Z3107,(R (R Z6953 u24 24) u88 88),Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 Z3249 127),(R (R Z7399 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4797 u86 86),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1952 102),(R Z5583 u90 90),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2652,(R (R Z6366 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u79 Z343 79),Z3420,(R (R Z7547 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1167,(R Z5103 u90 90),Z1167,Z1167⟩,⟨Z2083,(R (R Z5763 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u63 Z2824 63),Z6544,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3665,Z7759,(R u79 Z556 79)⟩,⟨Z1409,Z5256,Z1409,Z1409⟩,⟨(R (R Z2264 u12 12) u36 36),Z5865,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z2990,Z6742,Z2990,Z2990⟩⟩,⟨⟨Z706,Z3847,Z706,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5412 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2478,(R (R Z6116 u24 24) u88 88),Z2478,Z2478⟩,⟨Z3123,Z7026,Z3123,Z3123⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3191,(R (R Z7092 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z731 15),Z3883,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5472 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),Z6164,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z201 1),(R u63 Z3270 63),(R (R Z7497 u24 24) u88 88),(R u1 Z201 1)⟩,⟨(R Z966 u81 81),Z4848,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1972 102),(R (R Z5653 u36 36) u100 100),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2697 u100 100),(R (R Z6390 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z401,Z3531,Z7567,Z401⟩,⟨Z1280,(R (R Z5151 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2140,(R (R Z5783 u36 36) u100 100),Z2140,Z2140⟩,⟨(R Z2884 u24 24),Z6600,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u76 Z614 76),Z3722,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1478,Z5308,Z1478,Z1478⟩,⟨Z2342,Z5980,Z2342,Z2342⟩,⟨(R u127 Z3051 127),Z6809,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3213,Z7155,(R u1 Z42 1)⟩,⟨(R u79 Z753 79),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5532 u36 36) u90 90) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2549 49),Z6287,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z258,Z3317,(R (R Z7513 u24 24) u88 88),Z258⟩,⟨(R u82 Z1011 82),Z4881,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2009,Z5694,Z2009,Z2009⟩,⟨(R u113 Z2739 113),Z6448,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3585,Z7651,(R u65 Z449 65)⟩,⟨(R Z1310 u18 18),Z5179,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2156,Z5828,Z2156,Z2156⟩,⟨(R u49 Z2917 49),Z6655,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z658 79),Z3760,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1505,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1505,Z1505⟩,⟨(R Z2369 u38 38),Z6023,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3091,(R (R Z6918 u24 24) u88 88),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3229,(R (R Z7315 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R Z4758 u36 36) u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1892 u38 38),(R Z5561 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2610 49),Z6338,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3375,(R (R Z7530 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5061,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2050,(R Z5736 u106 106),Z2050,Z2050⟩,⟨(R u102 Z2782 102),Z6508,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3635,Z7726,(R (R Z510 u90 90) u106 106)⟩,⟨Z1390,(R Z5223 u90 90),Z1390,Z1390⟩,⟨Z2235,(R Z5849 u106 106),Z2235,Z2235⟩,⟨Z2961,Z6702,Z2961,Z2961⟩⟩,⟨⟨Z690,Z3811,Z690,Z690⟩,⟨Z1529,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6071,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3111,(R (R Z6957 u24 24) u88 88),Z3111,Z3111⟩⟩⟩,⟨⟨⟨Z153,(R u127 Z3253 127),(R (R Z7404 u24 24) u88 88),Z153⟩,⟨Z934,(R (R Z4803 u36 36) u100 100),Z934,Z934⟩,⟨(R u102 Z1956 102),Z5605,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2668 u36 36),(R (R Z6371 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z353,Z3455,(R (R Z7551 u24 24) u88 88),Z353⟩,⟨(R Z1176 u88 88),(R Z5112 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2104,(R (R Z5767 u36 36) u100 100),Z2104,Z2104⟩,⟨(R u127 Z2840 127),Z6552,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u76 Z595 76),Z3680,Z7767,(R u76 Z595 76)⟩,⟨(R Z1419 u12 12),Z5267,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R u76 Z2275 76),Z5871,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3012 u106 106),Z6768,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z711,Z3859,Z711,Z711⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5418 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2493,Z6131,Z2493,Z2493⟩,⟨(R u63 Z3127 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3197,Z7108,(R u65 Z23 65)⟩,⟨(R u15 Z741 15),(R (R Z4012 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5510 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z221 65),(R u63 Z3274 63),(R (R Z7501 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z978,Z4855,Z978,Z978⟩,⟨(R u102 Z1976 102),Z5661,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u49 Z2701 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3542,Z7615,(R Z405 u88 88)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5155 u36 36) u100 100),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2144,(R (R Z5787 u36 36) u100 100),Z2144,Z2144⟩,⟨Z2891,Z6608,Z2891,Z2891⟩⟩,⟨⟨Z618,Z3729,Z618,Z618⟩,⟨Z1490,(R (R Z5327 u86 86) u90 90),Z1490,Z1490⟩,⟨Z2347,Z5988,Z2347,Z2347⟩,⟨(R u127 Z3062 127),Z6825,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3217,Z7163,(R u82 (R u65 Z64 65) 82)⟩,⟨Z758,(R (R Z4575 u36 36) u100 100),Z758,Z758⟩,⟨Z1791,(R Z5538 u90 90),Z1791,Z1791⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z6296 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3321,(R (R Z7518 u24 24) u88 88),(R Z271 u38 38)⟩,⟨Z1023,(R Z4885 u106 106),Z1023,Z1023⟩,⟨Z2016,(R (R Z5709 u36 36) u100 100),Z2016,Z2016⟩,⟨Z2750,Z6464,Z2750,Z2750⟩⟩,⟨⟨Z459,Z3595,Z7677,Z459⟩,⟨Z1343,Z5188,Z1343,Z1343⟩,⟨Z2189,Z5835,Z2189,Z2189⟩,⟨(R u49 Z2927 49),Z6667,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z671,Z3764,Z671,Z671⟩,⟨Z1509,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1509,Z1509⟩,⟨(R u102 Z2376 102),Z6039,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3095,Z6945,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 Z3235 63),(R (R Z7319 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u79 Z794 79),(R Z4777 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1897,(R (R Z5567 u90 90) u106 106),Z1897,Z1897⟩,⟨(R u113 Z2624 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3393,(R (R Z7536 u24 24) u88 88),(R u15 Z318 15)⟩,⟨Z1086,Z5071,Z1086,Z1086⟩,⟨(R u102 Z2058 102),Z5746,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u102 Z2793 102),Z6522,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z536 u12 12),Z3642,Z7738,(R Z536 u12 12)⟩,⟨Z1395,(R Z5231 u90 90),Z1395,Z1395⟩,⟨Z2240,Z5853,Z2240,Z2240⟩,⟨Z2977,Z6715,Z2977,Z2977⟩⟩,⟨⟨Z694,Z3817,Z694,Z694⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5399 u86 86) u106 106),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6083,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3115,Z6979,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R u127 Z3257 127),(R (R Z7409 u24 24) u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨Z941,(R Z4815 u90 90),Z941,Z941⟩,⟨(R u102 Z1960 102),(R (R Z5613 u36 36) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2672 u36 36),(R (R Z6375 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z364,Z3464,(R (R Z7555 u24 24) u88 88),Z364⟩,⟨Z1181,Z5127,Z1181,Z1181⟩,⟨Z2109,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2109,Z2109⟩,⟨(R u127 Z2849 127),Z6559,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z602 76),Z3689,Z7839,(R u76 Z602 76)⟩,⟨(R u76 Z1428 76),(R (R Z5272 u36 36) u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2295,Z5890,Z2295,Z2295⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6794 u24 24) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z715,Z3864,Z715,Z715⟩,⟨(R Z1628 u24 24),(R (R Z5424 u90 90) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2501,Z6139,Z2501,Z2501⟩,⟨(R u63 Z3140 63),Z7067,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3162 127),(R (R Z7085 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z720,Z3875,Z720,Z720⟩,⟨Z1645,(R (R Z5465 u36 36) u100 100),Z1645,Z1645⟩,⟨(R u49 Z2509 49),Z6148,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u76 Z178 76),(R u127 Z3263 127),(R (R Z7489 u24 24) u88 88),(R u76 Z178 76)⟩,⟨Z951,(R Z4823 u90 90),Z951,Z951⟩,⟨(R u102 Z1965 102),(R Z5634 u106 106),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2684,(R (R Z6382 u24 24) u88 88),Z2684,Z2684⟩⟩,⟨⟨(R Z377 u24 24),Z3506,(R (R Z7560 u24 24) u88 88),(R Z377 u24 24)⟩,⟨Z1256,(R (R Z5138 u36 36) u100 100),Z1256,Z1256⟩,⟨(R Z2131 u106 106),(R (R Z5776 u36 36) u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2860,Z6576,Z2860,Z2860⟩⟩,⟨⟨(R u76 Z607 76),Z3701,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u76 Z1439 76),(R Z5285 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2318,Z5960,Z2318,Z2318⟩,⟨(R u63 Z3024 63),(R (R Z6799 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3202,Z7123,(R u65 Z30 65)⟩,⟨(R u79 Z746 79),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5520 u90 90),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6264,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨(R u65 Z233 65),(R u127 Z3295 127),(R (R Z7506 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R u82 Z998 82),(R (R Z4863 u36 36) u100 100),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1989,(R (R Z5668 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u49 Z2717 49),(R (R Z6400 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3563,Z7640,(R u1 Z426 1)⟩,⟨Z1294,Z5168,Z1294,Z1294⟩,⟨Z2149,(R Z5820 u106 106),Z2149,Z2149⟩,⟨Z2906,Z6623,Z2906,Z2906⟩⟩,⟨⟨(R u15 Z634 15),Z3741,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1497,(R (R Z5339 u86 86) u90 90),Z1497,Z1497⟩,⟨Z2354,Z5999,Z2354,Z2354⟩,⟨Z3079,Z6855,Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3222,(R (R Z7307 u24 24) u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z767 15),(R (R Z4587 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1813 u100 100),(R (R (R Z5545 u36 36) u90 90) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6316,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3328,(R (R Z7523 u24 24) u88 88),(R u102 Z286 102)⟩,⟨Z1048,Z4897,Z1048,Z1048⟩,⟨Z2027,(R (R Z5714 u36 36) u100 100),Z2027,Z2027⟩,⟨Z2768,Z6487,Z2768,Z2768⟩⟩,⟨⟨(R Z481 u12 12),Z3616,Z7690,(R Z481 u12 12)⟩,⟨Z1371,(R Z5197 u86 86),Z1371,Z1371⟩,⟨Z2212,(R Z5840 u106 106),Z2212,Z2212⟩,⟨(R u113 Z2946 113),Z6679,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z680,Z3773,Z680,Z680⟩,⟨Z1514,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1514,Z1514⟩,⟨Z2384,(R (R Z6047 u24 24) u88 88),Z2384,Z2384⟩,⟨Z3101,(R (R Z6950 u24 24) u88 88),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 Z3244 63),Z7368,(R u65 Z127 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R Z4792 u86 86) u106 106),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨Z1911,(R Z5577 u90 90),Z1911,Z1911⟩,⟨(R u113 Z2636 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3413,(R (R Z7543 u24 24) u88 88),(R u79 Z335 79)⟩,⟨(R Z1153 u24 24),(R (R Z5092 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u102 Z2071 102),Z5752,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u63 Z2811 63),Z6540,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3651,Z7755,(R u79 Z550 79)⟩,⟨Z1403,Z5243,Z1403,Z1403⟩,⟨Z2248,Z5859,Z2248,Z2248⟩,⟨Z2986,Z6730,Z2986,Z2986⟩⟩,⟨⟨Z703,Z3831,Z703,Z703⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5407 u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2465,Z6108,Z2465,Z2465⟩,⟨Z3120,Z7000,Z3120,Z3120⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3166 127),(R (R Z7089 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z726 15),Z3880,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1656 u88 88),(R (R Z5469 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2515 49),Z6156,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z194,(R u63 Z3267 63),(R (R Z7494 u24 24) u88 88),Z194⟩,⟨Z961,(R Z4831 u106 106),Z961,Z961⟩,⟨(R u102 Z1969 102),Z5648,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2694 u100 100),(R (R Z6387 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z390,Z3524,(R (R Z7564 u24 24) u88 88),Z390⟩,⟨Z1273,Z5147,Z1273,Z1273⟩,⟨Z2137,(R (R Z5780 u36 36) u100 100),Z2137,Z2137⟩,⟨(R Z2881 u24 24),Z6588,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u76 Z611 76),Z3715,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1452,(R Z5295 u106 106),Z1452,Z1452⟩,⟨Z2328,(R (R Z5974 u24 24) u88 88),Z2328,Z2328⟩,⟨(R u127 Z3045 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3210,Z7134,(R u1 Z37 1)⟩,⟨(R u79 Z750 79),(R (R Z4560 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5528 u90 90),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2544 49),Z6279,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z244,(R u127 Z3299 127),(R (R Z7510 u24 24) u88 88),Z244⟩,⟨Z1005,(R (R Z4867 u36 36) u100 100),Z1005,Z1005⟩,⟨Z2004,(R Z5688 u106 106),Z2004,Z2004⟩,⟨(R u113 Z2732 113),Z6438,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3575,Z7646,(R u65 Z441 65)⟩,⟨Z1301,(R Z5175 u106 106),Z1301,Z1301⟩,⟨Z2153,Z5824,Z2153,Z2153⟩,⟨(R Z2910 u88 88),Z6636,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z648 79),Z3756,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1502,(R Z5348 u86 86),Z1502,Z1502⟩,⟨Z2361,Z6011,Z2361,Z2361⟩,⟨Z3086,Z6882,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3226,(R (R Z7311 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R u79 Z787 79),Z4680,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1871,Z1871⟩,⟨(R u49 Z2597 49),Z6332,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z300,Z3357,(R (R Z7527 u24 24) u88 88),Z300⟩,⟨(R (R Z1070 u81 81) u86 86),Z4902,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2038,(R Z5733 u106 106),Z2038,Z2038⟩,⟨(R Z2778 u38 38),Z6496,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z485 u12 12),Z3620,Z7723,(R Z485 u12 12)⟩,⟨Z1382,(R Z5206 u86 86),Z1382,Z1382⟩,⟨Z2223,(R Z5845 u106 106),Z2223,Z2223⟩,⟨(R u113 Z2955 113),Z6691,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z685,Z3797,Z685,Z685⟩,⟨Z1518,(R (R (R Z5378 u36 36) u86 86) u100 100),Z1518,Z1518⟩,⟨(R u102 Z2394 102),Z6063,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3108,(R (R Z6954 u24 24) u88 88),Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z139,(R u127 Z3250 127),(R (R Z7400 u24 24) u88 88),Z139⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z4798 u86 86),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1953 102),(R (R Z5598 u36 36) u100 100),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2656,(R (R Z6367 u24 24) u88 88),Z2656,Z2656⟩⟩,⟨⟨(R u79 Z344 79),Z3430,(R (R Z7548 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1168,(R Z5104 u90 90),Z1168,Z1168⟩,⟨Z2084,(R (R Z5764 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u63 Z2826 63),Z6547,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z557 79),Z3666,Z7762,(R u79 Z557 79)⟩,⟨Z1412,(R (R Z5258 u36 36) u100 100),Z1412,Z1412⟩,⟨(R (R Z2266 u12 12) u36 36),Z5868,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z2991,Z6747,Z2991,Z2991⟩⟩,⟨⟨Z707,Z3848,Z707,Z707⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5413 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2479,Z6120,Z2479,Z2479⟩,⟨Z3124,Z7033,Z3124,Z3124⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3194,(R (R Z7093 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z732 15),Z3884,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5493 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),Z6168,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z211 1),(R u63 Z3271 63),(R (R Z7498 u24 24) u88 88),(R u1 Z211 1)⟩,⟨(R Z967 u81 81),(R (R Z4849 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1973 102),(R Z5656 u106 106),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2698 u100 100),(R (R Z6391 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z402 u88 88),Z3536,Z7574,(R Z402 u88 88)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5152 u36 36) u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2141,(R (R Z5784 u36 36) u100 100),Z2141,Z2141⟩,⟨(R Z2885 u24 24),Z6603,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u76 Z615 76),Z3725,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1480,Z5312,Z1480,Z1480⟩,⟨Z2343,Z5984,Z2343,Z2343⟩,⟨(R u127 Z3056 127),Z6812,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3214,Z7158,(R u1 Z44 1)⟩,⟨(R u79 Z754 79),(R (R Z4565 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),(R (R Z5535 u90 90) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2568 113),Z6288,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z261,Z3318,(R (R Z7515 u24 24) u88 88),Z261⟩,⟨(R u82 Z1012 82),Z4882,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2010,Z5700,Z2010,Z2010⟩,⟨(R u113 Z2743 113),Z6452,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3586,Z7656,(R u65 Z450 65)⟩,⟨Z1311,Z5183,Z1311,Z1311⟩,⟨Z2159,Z5831,Z2159,Z2159⟩,⟨(R u49 Z2920 49),Z6656,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z659 79),Z3761,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1506,(R (R Z5356 u86 86) u106 106),Z1506,Z1506⟩,⟨(R Z2370 u38 38),Z6024,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3092,Z6920,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 Z3232 63),(R (R Z7316 u24 24) u88 88),(R u1 Z102 1)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4761 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1893 u38 38),(R Z5562 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2621 113),Z6343,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3378,(R (R Z7531 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R Z1075 u81 81),Z5062,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5737 u106 106),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2787 102),Z6512,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z524 15),Z3637,Z7728,(R u15 Z524 15)⟩,⟨Z1392,(R Z5224 u90 90),Z1392,Z1392⟩,⟨Z2236,(R Z5850 u106 106),Z2236,Z2236⟩,⟨Z2965,Z6703,Z2965,Z2965⟩⟩,⟨⟨Z691,Z3813,Z691,Z691⟩,⟨Z1530,(R Z5393 u86 86),Z1530,Z1530⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6075,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3112,(R (R Z6958 u24 24) u88 88),Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R u127 Z3254 127),(R (R Z7406 u24 24) u88 88),(R Z162 u12 12)⟩,⟨Z935,(R Z4806 u106 106),Z935,Z935⟩,⟨(R u102 Z1957 102),Z5607,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2669,(R (R Z6372 u24 24) u88 88),Z2669,Z2669⟩⟩,⟨⟨Z354,Z3456,(R (R Z7552 u24 24) u88 88),Z354⟩,⟨(R Z1177 u88 88),(R Z5114 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2105,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2105,Z2105⟩,⟨(R u127 Z2841 127),Z6555,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 Z599 76),Z3684,Z7768,(R u76 Z599 76)⟩,⟨Z1425,(R (R Z5269 u36 36) u100 100),Z1425,Z1425⟩,⟨(R u76 Z2278 76),Z5874,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3013 u90 90),(R (R Z6779 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z712,Z3860,Z712,Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5419 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2497,Z6132,Z2497,Z2497⟩,⟨(R u63 Z3128 63),Z7058,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3198,Z7112,(R u65 Z24 65)⟩,⟨(R u79 Z742 79),(R Z4225 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),Z6244,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z225 65),(R u127 Z3291 127),(R (R Z7502 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z979,Z4857,Z979,Z979⟩,⟨Z1977,Z5662,Z1977,Z1977⟩,⟨(R u49 Z2705 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z406,Z3543,Z7633,Z406⟩,⟨(R Z1287 u81 81),(R (R Z5156 u36 36) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2145,(R (R Z5788 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2896,Z6611,Z2896,Z2896⟩⟩,⟨⟨(R u15 Z619 15),Z3733,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1492,(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),Z1492,Z1492⟩,⟨Z2348,Z5991,Z2348,Z2348⟩,⟨(R u127 Z3063 127),Z6828,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3218,Z7170,(R u65 Z65 65)⟩,⟨(R u15 Z760 15),(R (R Z4577 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R Z5539 u90 90),Z1808,Z1808⟩,⟨(R u113 Z2572 113),Z6304,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3324,(R (R Z7519 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1025,(R Z4887 u106 106),Z1025,Z1025⟩,⟨Z2019,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2019,Z2019⟩,⟨Z2753,Z6472,Z2753,Z2753⟩⟩,⟨⟨Z465,Z3596,Z7681,Z465⟩,⟨Z1356,Z5189,Z1356,Z1356⟩,⟨Z2191,Z5836,Z2191,Z2191⟩,⟨(R u49 Z2929 49),Z6668,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z676,Z3765,Z676,Z676⟩,⟨Z1510,(R (R Z5366 u86 86) u106 106),Z1510,Z1510⟩,⟨Z2377,Z6040,Z2377,Z2377⟩,⟨Z3096,(R (R Z6946 u24 24) u88 88),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u63 Z3237 63),Z7350,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4786 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1899 102),(R (R Z5568 u90 90) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2632 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3395,(R (R Z7537 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1096,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1096,Z1096⟩,⟨(R u102 Z2059 102),Z5747,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u102 Z2796 102),Z6527,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3644,Z7745,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1396,(R Z5234 u90 90),Z1396,Z1396⟩,⟨Z2241,Z5855,Z2241,Z2241⟩,⟨Z2978,(R (R Z6717 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z695,Z3823,Z695,Z695⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5400 u86 86) u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6087,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3116,Z6981,Z3116,Z3116⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R u127 Z3258 127),(R (R Z7410 u24 24) u88 88),(R (R Z166 u12 12) u36 36)⟩,⟨Z943,(R (R (R Z4816 u36 36) u90 90) u100 100),Z943,Z943⟩,⟨(R u102 Z1961 102),(R (R Z5614 u36 36) u100 100),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2673 u36 36),(R (R Z6376 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z366,Z3465,(R (R Z7556 u24 24) u88 88),Z366⟩,⟨Z1235,(R (R Z5128 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2121,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2121,Z2121⟩,⟨(R u127 Z2850 127),Z6563,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z603 76),Z3690,Z7841,(R u76 Z603 76)⟩,⟨Z1429,(R (R Z5273 u36 36) u100 100),Z1429,Z1429⟩,⟨Z2300,Z5911,Z2300,Z2300⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z6795 u24 24) u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z716,Z3866,Z716,Z716⟩,⟨Z1629,(R Z5430 u90 90),Z1629,Z1629⟩,⟨Z2502,Z6140,Z2502,Z2502⟩,⟨(R u127 Z3151 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3163 127),(R (R Z7086 u24 24) u88 88),(R u1 Z6 1)⟩,⟨Z721,Z3877,Z721,Z721⟩,⟨(R Z1653 u88 88),(R (R (R Z5466 u36 36) u100 100) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2510 49),Z6151,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3264,(R (R Z7490 u24 24) u88 88),(R u76 Z181 76)⟩,⟨Z952,(R Z4825 u90 90),Z952,Z952⟩,⟨(R u102 Z1966 102),(R Z5636 u106 106),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2686,(R (R Z6383 u24 24) u88 88),Z2686,Z2686⟩⟩,⟨⟨(R Z378 u24 24),Z3510,(R (R Z7561 u24 24) u88 88),(R Z378 u24 24)⟩,⟨Z1259,(R Z5141 u106 106),Z1259,Z1259⟩,⟨(R Z2133 u106 106),(R (R Z5777 u36 36) u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2870,Z6583,Z2870,Z2870⟩⟩,⟨⟨(R u76 Z608 76),Z3703,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u76 Z1440 76),(R Z5292 u106 106),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2319,Z5968,Z2319,Z2319⟩,⟨(R u63 Z3025 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3203,Z7131,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z747 79),(R (R Z4513 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5521 u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2541,Z6268,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z237 65),(R u127 Z3296 127),(R (R Z7507 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R u82 Z999 82),(R (R Z4864 u36 36) u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1990,(R (R Z5669 u36 36) u100 100),Z1990,Z1990⟩,⟨(R u49 Z2719 49),Z6407,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3564,Z7641,(R u65 Z434 65)⟩,⟨Z1295,(R Z5172 u106 106),Z1295,Z1295⟩,⟨Z2150,(R Z5821 u106 106),Z2150,Z2150⟩,⟨(R Z2907 u88 88),Z6624,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z645 79),Z3742,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1499,(R Z5340 u86 86),Z1499,Z1499⟩,⟨Z2355,Z6000,Z2355,Z2355⟩,⟨Z3080,Z6869,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3223,(R (R Z7308 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u15 Z768 15),(R (R Z4588 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1814 u100 100),(R (R (R Z5546 u36 36) u90 90) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6320,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3351,(R (R Z7524 u24 24) u88 88),(R u102 Z288 102)⟩,⟨Z1049,Z4899,Z1049,Z1049⟩,⟨Z2028,(R (R Z5715 u36 36) u100 100),Z2028,Z2028⟩,⟨(R Z2774 u38 38),Z6488,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z482 u12 12),Z3617,Z7692,(R Z482 u12 12)⟩,⟨Z1375,(R (R (R Z5198 u36 36) u86 86) u100 100),Z1375,Z1375⟩,⟨Z2217,(R Z5841 u106 106),Z2217,Z2217⟩,⟨(R u113 Z2947 113),Z6683,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z682,Z3774,Z682,Z682⟩,⟨Z1515,(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),Z1515,Z1515⟩,⟨(R u102 Z2388 102),(R (R Z6048 u24 24) u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3105,(R (R Z6951 u24 24) u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 Z3247 63),Z7387,(R u65 Z128 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R Z4794 u86 86),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z1923,(R Z5580 u90 90),Z1923,Z1923⟩,⟨Z2645,(R (R Z6363 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u79 Z340 79),Z3417,(R (R Z7545 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R Z1154 u24 24),(R Z5095 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u102 Z2072 102),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z2814 63),Z6542,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3661,Z7756,(R u79 Z551 79)⟩,⟨Z1405,Z5246,Z1405,Z1405⟩,⟨Z2254,Z5863,Z2254,Z2254⟩,⟨Z2988,(R (R Z6734 u24 24) u88 88),Z2988,Z2988⟩⟩,⟨⟨Z704,Z3832,Z704,Z704⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5408 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2476,(R (R Z6114 u24 24) u88 88),Z2476,Z2476⟩,⟨Z3121,Z7008,Z3121,Z3121⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3177,(R (R Z7090 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z728 15),Z3881,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1657 u88 88),(R (R Z5470 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2518 49),Z6159,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z195 1),(R u63 Z3268 63),(R (R Z7495 u24 24) u88 88),(R u1 Z195 1)⟩,⟨(R Z964 u81 81),Z4836,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1970 102),Z5650,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2695,(R (R Z6388 u24 24) u88 88),Z2695,Z2695⟩⟩,⟨⟨Z392,Z3525,(R (R Z7565 u24 24) u88 88),Z392⟩,⟨Z1274,(R (R Z5149 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2138,(R (R Z5781 u36 36) u100 100),Z2138,Z2138⟩,⟨(R Z2882 u24 24),Z6595,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u76 Z612 76),Z3716,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1470,(R Z5296 u106 106),Z1470,Z1470⟩,⟨Z2329,(R (R Z5975 u24 24) u88 88),Z2329,Z2329⟩,⟨(R u127 Z3049 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3211,Z7142,(R u1 Z39 1)⟩,⟨(R u79 Z751 79),(R (R (R Z4561 u36 36) u100 100) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,(R Z5529 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2546 49),Z6280,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z247,(R u127 Z3300 127),(R (R Z7511 u24 24) u88 88),Z247⟩,⟨Z1006,(R Z4876 u106 106),Z1006,Z1006⟩,⟨Z2006,(R Z5689 u106 106),Z2006,Z2006⟩,⟨(R u113 Z2733 113),Z6439,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3579,Z7647,(R u65 Z446 65)⟩,⟨Z1304,(R Z5176 u106 106),Z1304,Z1304⟩,⟨Z2154,Z5826,Z2154,Z2154⟩,⟨(R Z2911 u88 88),Z6639,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z656 79),Z3758,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1503,(R Z5350 u86 86),Z1503,Z1503⟩,⟨Z2364,Z6015,Z2364,Z2364⟩,⟨Z3087,(R (R Z6887 u24 24) u88 88),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3227,(R (R Z7313 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R u79 Z788 79),Z4721,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1885,(R (R (R Z5550 u36 36) u90 90) u100 100),Z1885,Z1885⟩,⟨(R u49 Z2598 49),Z6335,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3359,(R (R Z7528 u24 24) u88 88),(R u15 Z302 15)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5059 u90 90),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2039,(R Z5734 u106 106),Z2039,Z2039⟩,⟨(R Z2779 u38 38),Z6503,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u76 Z486 76),Z3632,Z7724,(R u76 Z486 76)⟩,⟨Z1388,(R Z5207 u86 86),Z1388,Z1388⟩,⟨Z2224,(R Z5846 u106 106),Z2224,Z2224⟩,⟨(R u113 Z2956 113),Z6695,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z688,Z3799,Z688,Z688⟩,⟨Z1519,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1519,Z1519⟩,⟨(R Z2397 u106 106),Z6064,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3109,(R (R Z6955 u24 24) u88 88),Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z141,(R u127 Z3251 127),(R (R Z7401 u24 24) u88 88),Z141⟩,⟨Z917,(R Z4799 u90 90),Z917,Z917⟩,⟨(R u102 Z1954 102),(R Z5601 u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2658,(R (R Z6368 u24 24) u88 88),Z2658,Z2658⟩⟩,⟨⟨(R u79 Z346 79),Z3452,(R (R Z7549 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1171,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1171,Z1171⟩,⟨Z2095,(R (R Z5765 u36 36) u100 100),Z2095,Z2095⟩,⟨(R u127 Z2834 127),Z6548,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 Z593 76),Z3668,Z7765,(R u76 Z593 76)⟩,⟨(R Z1415 u12 12),(R Z5261 u106 106),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R (R Z2268 u12 12) u36 36),Z5869,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z2992,Z6764,Z2992,Z2992⟩⟩,⟨⟨Z708,Z3854,Z708,Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5414 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2491,Z6127,Z2491,Z2491⟩,⟨(R u63 Z3125 63),Z7035,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3195,(R (R Z7094 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z734 15),Z3885,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5495,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),Z6236,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z212 1),(R u63 Z3272 63),(R (R Z7499 u24 24) u88 88),(R u1 Z212 1)⟩,⟨(R Z969 u81 81),Z4851,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1974 102),Z5658,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2699 u100 100),(R (R Z6392 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R Z403 u88 88),Z3538,Z7591,(R Z403 u88 88)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5153 u36 36) u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2142,(R (R Z5785 u36 36) u100 100),Z2142,Z2142⟩,⟨Z2886,Z6604,Z2886,Z2886⟩⟩,⟨⟨(R u76 Z616 76),Z3726,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1481,(R (R Z5313 u86 86) u90 90),Z1481,Z1481⟩,⟨Z2344,Z5986,Z2344,Z2344⟩,⟨(R u127 Z3057 127),Z6813,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3215,Z7159,(R u65 Z62 65)⟩,⟨(R u79 Z755 79),(R (R Z4572 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),(R Z5536 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2569 113),Z6292,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3319,(R (R Z7516 u24 24) u88 88),(R Z269 u38 38)⟩,⟨Z1016,(R Z4883 u106 106),Z1016,Z1016⟩,⟨Z2013,Z5704,Z2013,Z2013⟩,⟨(R u113 Z2744 113),Z6456,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3589,Z7673,(R u65 Z452 65)⟩,⟨(R Z1314 u18 18),Z5186,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2161,Z5833,Z2161,Z2161⟩,⟨(R u49 Z2921 49),Z6659,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z660 79),Z3762,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1507,(R Z5358 u86 86),Z1507,Z1507⟩,⟨(R Z2373 u38 38),Z6028,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3093,Z6929,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u63 Z3233 63),(R (R Z7317 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R u79 Z792 79),(R Z4768 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1894 u38 38),(R Z5563 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2622 113),Z6348,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3380,(R (R Z7532 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1084,(R (R Z5063 u36 36) u100 100),Z1084,Z1084⟩,⟨(R (R Z2052 u36 36) u38 38),Z5739,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2790,Z6515,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z529 15),Z3639,Z7729,(R u15 Z529 15)⟩,⟨Z1393,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1393,Z1393⟩,⟨Z2237,(R Z5851 u106 106),Z2237,Z2237⟩,⟨Z2966,Z6706,Z2966,Z2966⟩⟩,⟨⟨Z692,Z3814,Z692,Z692⟩,⟨Z1536,(R (R Z5397 u86 86) u106 106),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6079,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3113,Z6971,Z3113,Z3113⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R u127 Z3255 127),(R (R Z7407 u24 24) u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨Z939,(R Z4813 u90 90),Z939,Z939⟩,⟨(R u102 Z1958 102),(R (R Z5609 u36 36) u100 100),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2670 u36 36),(R (R Z6373 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z357,Z3458,(R (R Z7553 u24 24) u88 88),Z357⟩,⟨(R Z1179 u88 88),(R (R Z5117 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2107,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2107,Z2107⟩,⟨(R u127 Z2846 127),Z6556,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u76 Z600 76),Z3686,Z7833,(R u76 Z600 76)⟩,⟨(R u76 Z1426 76),(R (R (R Z5270 u36 36) u100 100) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2287 76),Z5882,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6790,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z713,Z3861,Z713,Z713⟩,⟨Z1606,(R Z5420 u90 90),Z1606,Z1606⟩,⟨Z2498,Z6135,Z2498,Z2498⟩,⟨(R u63 Z3136 63),Z7062,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3199,Z7114,(R u65 Z25 65)⟩,⟨(R u79 Z743 79),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5514 u90 90) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),Z6248,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z226 65),(R u127 Z3292 127),(R (R Z7503 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z980,(R (R Z4860 u36 36) u100 100),Z980,Z980⟩,⟨Z1978,(R (R Z5664 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u49 Z2706 49),(R (R Z6397 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3553,Z7634,(R u1 Z408 1)⟩,⟨Z1289,(R Z5165 u106 106),Z1289,Z1289⟩,⟨Z2146,(R Z5817 u106 106),Z2146,Z2146⟩,⟨Z2897,Z6612,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z621 15),Z3735,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1494,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1494,Z1494⟩,⟨Z2349,Z5992,Z2349,Z2349⟩,⟨Z3068,Z6836,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3219,Z7171,(R u65 Z66 65)⟩,⟨(R u15 Z761 15),(R (R Z4579 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1809,(R Z5541 u90 90),Z1809,Z1809⟩,⟨(R u113 Z2573 113),Z6308,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3325,(R (R Z7520 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1027,(R Z4888 u106 106),Z1027,Z1027⟩,⟨Z2022,(R (R Z5711 u36 36) u100 100),Z2022,Z2022⟩,⟨Z2755,Z6474,Z2755,Z2755⟩⟩,⟨⟨Z469,Z3613,Z7682,Z469⟩,⟨Z1364,(R (R Z5194 u86 86) u90 90),Z1364,Z1364⟩,⟨Z2203,Z5837,Z2203,Z2203⟩,⟨(R u49 Z2932 49),Z6672,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z677,Z3767,Z677,Z677⟩,⟨Z1511,(R Z5368 u86 86),Z1511,Z1511⟩,⟨Z2378,Z6043,Z2378,Z2378⟩,⟨Z3097,(R (R Z6947 u24 24) u88 88),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z3238 63),Z7356,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4787 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1900 102),(R (R Z5569 u90 90) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2633 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3397,(R (R Z7538 u24 24) u88 88),(R u79 Z328 79)⟩,⟨(R Z1100 u24 24),(R (R Z5081 u86 86) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u102 Z2060 102),Z5748,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2801 u86 86),Z6532,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3645,Z7751,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1398,Z5235,Z1398,Z1398⟩,⟨Z2242,Z5856,Z2242,Z2242⟩,⟨Z2981,Z6719,Z2981,Z2981⟩⟩,⟨⟨Z696,Z3826,Z696,Z696⟩,⟨(R Z1549 u90 90),(R (R Z5401 u86 86) u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6091,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3117,Z6991,Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R u127 Z3259 127),Z7445,(R (R Z167 u12 12) u36 36)⟩,⟨Z948,(R Z4818 u90 90),Z948,Z948⟩,⟨(R u102 Z1962 102),(R (R Z5615 u36 36) u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2678,(R (R Z6378 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z368,Z3498,(R (R Z7557 u24 24) u88 88),Z368⟩,⟨Z1236,(R Z5131 u106 106),Z1236,Z1236⟩,⟨Z2122,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2122,Z2122⟩,⟨(R u127 Z2852 127),Z6564,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z604 76),Z3691,Z7845,(R u76 Z604 76)⟩,⟨(R u76 Z1430 76),(R (R Z5274 u36 36) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2301,Z5955,Z2301,Z2301⟩,⟨Z3018,(R (R Z6796 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z717,Z3868,Z717,Z717⟩,⟨(R Z1630 u24 24),Z5453,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2503,Z6143,Z2503,Z2503⟩,⟨(R u127 Z3152 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38965 ok38965)
