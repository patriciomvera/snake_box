import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s33027 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375377) (lf 738667310608580620) (lf 90117)) (node (lf 516129) (lf 1008913530592428078) (lf 97862441107506) (lf 516129)) (node (lf 138001394393259) (lf 9298077833243826683932) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 122604942458892) (lf 778319) (lf 778319))) (node (node (lf 79174032212100) (lf 3440961) (lf 6789140490831622602772) (lf 79174032212100)) (node (lf 25841275035655) (lf 138551552344128) (lf 945864778902536262) (lf 25841275035655)) (node (lf 1613893) (lf 810743594733699118) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 1099000915765919782) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389081661512728584) (lf 3449251) (lf 765702102512386084) (lf 10035389081661512728584)) (node (lf 1966224) (lf 783705504295010320) (lf 1966224) (lf 1966224)) (node (lf 59928820162573) (lf 1008906378532094006) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104933028083) (lf 122608834936902) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 84628054252200188107210772) (lf 1080953530968047640) (lf 828753598149492774) (lf 84628054252200188107210772)) (node (lf 9002857884217955877012) (lf 819738699360550936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134154513055892) (lf 9298140915524447191126) (lf 134154513055892) (lf 134154513055892)) (node (lf 14020102025499227619436) (lf 6789167505832317108232) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1597587) (lf 3391773) (lf 6936777489418304241676) (lf 1597587)) (node (lf 1564827) (lf 1135014320561684532) (lf 7748515317645549535288) (lf 1564827)) (node (lf 4094124085) (lf 927840484519739432) (lf 4094124085) (lf 4094124085)) (node (lf 1925349) (lf 1004411578487455764) (lf 1925349) (lf 1925349))) (node (node (lf 11476885643) (lf 3359055) (lf 7231925398996240449556) (lf 11476885643)) (node (lf 31338833174565) (lf 1080977171206242382) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035941177349128326) (lf 7896026217641687826484) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110016824881924623630630988) (lf 1004411580500721714) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161191059) (lf 3506559) (lf 828752497295687716) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 918813493921579024) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 113813078204559) (lf 9150548933142830039098) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147479) (lf 115455096979538) (lf 8121147479) (lf 8121147479))) (node (node (lf 828750302635262088) (lf 918823944650850332) (lf 801734197529428010) (lf 828750302635262088)) (node (lf 135801968418983) (lf 7896125281440327368728) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288983) (lf 1004384089891045384) (lf 6510288983) (lf 6510288983)) (node (lf 1056863) (lf 7231952413996934955016) (lf 1056863) (lf 1056863)))) (node (node (node (lf 11074117765) (lf 3375401) (lf 846753701128798220) (lf 11074117765)) (node (lf 4362346513) (lf 1135007172595253302) (lf 882808886426894396) (lf 4362346513)) (node (lf 103916399665309) (lf 1080966172666970152) (lf 103916399665309) (lf 103916399665309)) (node (lf 7315693637) (lf 860285396368900132) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 3490135) (lf 7748479269057321205780) (lf 112709673787525)) (node (lf 837765199679471754) (lf 1080987068958376032) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1477229061658411016) (lf 1008905279020466228) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 1657395039200723052) (lf 122607895412792) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12147925139) (lf 918841536031588368) (lf 882795694166409252) (lf 12147925139)) (node (lf 64325524332597) (lf 8043744265628499492880) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510223437) (lf 1117010363385823296) (lf 6510223437) (lf 6510223437)) (node (lf 13872528070710259515480) (lf 6567671468958578475016) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14698373275) (lf 107214061027368) (lf 891806190077001770) (lf 14698373275)) (node (lf 66524279136281) (lf 837755296490520604) (lf 66524279136281) (lf 66524279136281)) (node (lf 16846119123) (lf 1004411577682149384) (lf 16846119123) (lf 16846119123)) (node (lf 2056383) (lf 882780301003620360) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208417415) (lf 3309875) (lf 9002902897670079692812) (lf 11208417415)) (node (lf 1400995) (lf 112161125400640) (lf 1098981670956761148) (lf 1400995)) (node (lf 1564855) (lf 1080977167783411752) (lf 1564855) (lf 1564855)) (node (lf 1892551) (lf 105014367027236) (lf 1892551) (lf 1892551))) (node (node (lf 5301985295) (lf 3309923) (lf 6567788577942053109796) (lf 5301985295)) (node (lf 1351139265865924644) (lf 6862891436130552741904) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 120410416439435) (lf 9298086853637220974644) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662547) (lf 107758515519556) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268893331) (lf 878300893584719896) (lf 945846087607533604) (lf 10268893331)) (node (lf 99517816152213) (lf 918817891967893528) (lf 99517816152213) (lf 99517816152213)) (node (lf 12470512451469747699730) (lf 8855419052257054507084) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255266875) (lf 666607518889443336) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537361549) (lf 123158389325864) (lf 9002839868166017318962) (lf 10537361549)) (node (lf 101717040857240) (lf 8264961085922410414108) (lf 101717040857240) (lf 101717040857240)) (node (lf 16980336797) (lf 860280996711710732) (lf 16980336797) (lf 16980336797)) (node (lf 8657969217) (lf 7305577262904345001996) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 747674509326467084) (lf 1138821)) (node (lf 778267) (lf 819754099167117364) (lf 1098976173398622258) (lf 778267)) (node (lf 138001260109979) (lf 8265105201110486532124) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827023) (lf 860277698713649172) (lf 1827023) (lf 1827023))) (node (node (lf 1138699) (lf 3547567) (lf 738671708655091732) (lf 1138699)) (node (lf 30239724199943) (lf 981896879892283468) (lf 108858899628102) (lf 30239724199943)) (node (lf 13758931077) (lf 8264961095818015064110) (lf 13758931077) (lf 13758931077)) (node (lf 16040943819) (lf 882810541734133802) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520417976457) (lf 3187075) (lf 7231925407792333471780) (lf 88520417976457)) (node (lf 63225610018867) (lf 7600869285471334072336) (lf 63225610018867) (lf 63225610018867)) (node (lf 12249124497688531386380) (lf 9150503894947532996662) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104664576181) (lf 111063492919370) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84122774184073) (lf 1134996726496591896) (lf 846767994779959334) (lf 84122774184073)) (node (lf 30239992635415) (lf 9150404799263056248856) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 9298276023513268551766) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347516) (lf 7453250292487068925960) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 9002812825677532119052) (lf 2483101701)) (node (lf 1826967) (lf 107214598045750) (lf 891813886658396216) (lf 1826967)) (node (lf 8389107771) (lf 1080962874132037672) (lf 8389107771) (lf 8389107771)) (node (lf 1925351) (lf 1004418175557320724) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3490127) (lf 801722103438393364) (lf 1155085)) (node (lf 1333096278779019300) (lf 981902379597906006) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 5973270597) (lf 9150404814656219037748) (lf 5973270597) (lf 5973270597)) (node (lf 7449960527) (lf 105015306715186) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161240211) (lf 10939293760) (lf 7305757420083579682852) (lf 14161240211)) (node (lf 33538930286643) (lf 1116971880478670864) (lf 33538930286643) (lf 33538930286643)) (node (lf 1071978770998018190) (lf 927853678659469376) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130803) (lf 7248535640) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107127827) (lf 963877533110681628) (lf 828755795293700138) (lf 6107127827)) (node (lf 9076653869361651826838) (lf 9150503878454858579992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401625) (lf 860280996443275272) (lf 5973401625) (lf 5973401625)) (node (lf 1007679) (lf 9002839845076273135624) (lf 1007679) (lf 1007679)))) (node (node (node (lf 13221798021) (lf 3522857) (lf 9002857861673805905932) (lf 13221798021)) (node (lf 10805813393) (lf 918836589504331834) (lf 9002893916859104002108) (lf 10805813393)) (node (lf 103916332548252) (lf 117653516058664) (lf 103916332548252) (lf 103916332548252)) (node (lf 6778560549) (lf 860290893927120932) (lf 6778560549) (lf 6778560549))) (node (node (lf 7526974222789667537028) (lf 3473755) (lf 7453367392674450538516) (lf 7526974222789667537028)) (node (lf 8633913991695749628042) (lf 1135030264486920288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50032947060747) (lf 7600977391653600460852) (lf 50032947060747) (lf 50032947060747)) (node (lf 1657395039200706640) (lf 1004411581171810364) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 99516071190661) (lf 981874338628845584) (lf 7748524313849688014884) (lf 99516071190661)) (node (lf 33538661720085) (lf 8855419019271705673744) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750395921) (lf 1135030259721961536) (lf 53331750395921) (lf 53331750395921)) (node (lf 13872528070710259286072) (lf 7305541231908302716936) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 33537051025429) (lf 100066497314856) (lf 93464394596394) (lf 33537051025429)) (node (lf 31339638497305) (lf 1080949679992406044) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003407855819) (lf 945860934235734024) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958111) (lf 891787500258377736) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1122313) (lf 3408183) (lf 909804097791148044) (lf 1122313)) (node (lf 2751766533) (lf 117658683621440) (lf 891820485607211076) (lf 2751766533)) (node (lf 96718788228421268288241696) (lf 1117010363385823272) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 122606553235492) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892722831) (lf 3408241) (lf 7305658340891777351716) (lf 13892722831)) (node (lf 11142328850567594819598) (lf 8264843985735028801552) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8634004080183119200394) (lf 8265123228703135580212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315731) (lf 107758515585092) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159251) (lf 878304192119652376) (lf 1098968476817391652) (lf 12282159251)) (node (lf 103916265447573) (lf 1080947480969150488) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 9150593979034708475980) (lf 14430134419) (lf 14430134419)) (node (lf 16980599003) (lf 6936714436824497684488) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805813397) (lf 138551552344104) (lf 9002857882564526833714) (lf 10805813397)) (node (lf 136351858458776) (lf 9150422815860589019164) (lf 136351858458776) (lf 136351858458776)) (node (lf 16980385997) (lf 860290892316508172) (lf 16980385997) (lf 16980385997)) (node (lf 17249018097) (lf 666609716570521612) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 6936741460621285212172) (lf 1138823)) (node (lf 86441664369572614215221262) (lf 98966985769012) (lf 7453331383668640809016) (lf 86441664369572614215221262)) (node (lf 9224227824150620029082) (lf 9298275991627431346204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450662432) (lf 860280997248581652) (lf 12987084341976450662432) (lf 12987084341976450662432))) (node (node (lf 5033287691) (lf 3342661) (lf 747678907909849108) (lf 5033287691)) (node (lf 88859811084653856798556166) (lf 1080976071694614604) (lf 111057922883658) (lf 88859811084653856798556166)) (node (lf 5839118407) (lf 1116988373153087534) (lf 5839118407) (lf 5839118407)) (node (lf 15772246187) (lf 105014769680426) (lf 15772246187) (lf 15772246187))) (node (node (lf 720655664502898824) (lf 3416479) (lf 7748434241857140441124) (lf 720655664502898824)) (node (lf 92487031319405306755432466) (lf 6863008529720864587792) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 13758931085) (lf 8265123229802647207990) (lf 13758931085) (lf 13758931085)) (node (lf 139104933028021) (lf 6376063056) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 101715631349909) (lf 783715955829489692) (lf 882796791798988838) (lf 101715631349909)) (node (lf 93696104730989123407757334) (lf 9297996766251510611992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 9150666044325327929434) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598973) (lf 9002776794681489833992) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 7453313345080875483148) (lf 2483200005)) (node (lf 1318945) (lf 963870386754863158) (lf 909828287046959160) (lf 1318945)) (node (lf 68723839311925) (lf 918834384642424872) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990891) (lf 105013293449236) (lf 1990891) (lf 1990891))) (node (node (lf 42333143965709) (lf 3162451) (lf 7231952420594004721684) (lf 42333143965709)) (node (lf 3959808043) (lf 1117010366271782998) (lf 3959808043) (lf 3959808043)) (node (lf 5973270537) (lf 7600896326860307644468) (lf 5973270537) (lf 5973270537)) (node (lf 16175194319) (lf 1004406083345154104) (lf 16175194319) (lf 16175194319))) (node (node (lf 29139004497941) (lf 89619861667856) (lf 846766895805202468) (lf 29139004497941)) (node (lf 33538661834789) (lf 8265060158517142978576) (lf 33538661834789) (lf 33538661834789)) (node (lf 62127843434573) (lf 1080976068271767616) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880279) (lf 134155384815704) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361555) (lf 1008913529384468508) (lf 7231970447087142141994) (lf 10537361555)) (node (lf 31339772813353) (lf 8855364980474223640600) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769369) (lf 846751500964691976) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105595) (lf 846751502105542664) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 7748515293456293724172) (lf 4764852231)) (node (lf 1008894837687255184) (lf 963877535123947578) (lf 891816086218522684) (lf 1008894837687255184)) (node (lf 1135011022429913244) (lf 138546787123240) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16443547813) (lf 1004410480049553444) (lf 16443547813) (lf 16443547813))) (node (node (lf 918820095555379332) (lf 3375457) (lf 9002902902068126203924) (lf 918820095555379332)) (node (lf 4093992973) (lf 1135043458626453624) (lf 4093992973) (lf 4093992973)) (node (lf 99740291179273090748661770) (lf 8855355988668131672116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255348851) (lf 103360469073980) (lf 8255348851) (lf 8255348851))) (node (node (lf 12147925125) (lf 1080953530431176720) (lf 909817290051633188) (lf 12147925125)) (node (lf 93091568025198314593337364) (lf 6862891440528599253016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965201) (lf 8265069198701746569292) (lf 7583965201) (lf 7583965201)) (node (lf 17249018101) (lf 630578721870413832) (lf 17249018101) (lf 17249018101))) (node (node (lf 10477894764999764770828) (lf 13086752808) (lf 93465736839210) (lf 10477894764999764770828)) (node (lf 66524816023593) (lf 6862999529118679597084) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843419) (lf 105012488142856) (lf 1843419) (lf 1843419)) (node (lf 8658067577) (lf 1098953083654373384) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1677860873) (lf 3359035) (lf 1098955282677628940) (lf 1677860873)) (node (lf 88255274414891845003001860) (lf 123156241842240) (lf 945863679390908484) (lf 88255274414891845003001860)) (node (lf 565315) (lf 1080987063388209192) (lf 565315) (lf 565315)) (node (lf 16712081637) (lf 860285396503117862) (lf 16712081637) (lf 16712081637))) (node (node (lf 13892706439) (lf 3539313) (lf 9002758795676143108132) (lf 13892706439)) (node (lf 11745419407) (lf 819734300642836496) (lf 11745419407) (lf 11745419407)) (node (lf 44535388921925) (lf 9298167918430513791028) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007157) (lf 1098986074036666436) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 918841536568459288) (lf 765703202024013862) (lf 14429905047)) (node (lf 134702591025301) (lf 6715425574329711493144) (lf 134702591025301) (lf 134702591025301)) (node (lf 2007251) (lf 8265123242996786741326) (lf 2007251) (lf 2007251)) (node (lf 16846250203) (lf 738665111585325064) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386137229) (lf 95668450885678) (lf 882803389405626418) (lf 103914386137229)) (node (lf 67623924949035) (lf 1116978477548437532) (lf 67623924949035) (lf 67623924949035)) (node (lf 1679517) (lf 1004411577950584844) (lf 1679517) (lf 1679517)) (node (lf 3162371) (lf 6567779557548658819084) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 765688907835981836) (lf 1204363)) (node (lf 1564833) (lf 963877534721294388) (lf 9002857885863061717048) (lf 1564833)) (node (lf 35738222026805) (lf 819754091852234792) (lf 35738222026805) (lf 35738222026805)) (node (lf 942181) (lf 860290892853379092) (lf 942181) (lf 942181))) (node (node (lf 11476770955) (lf 3162443) (lf 765693305882492948) (lf 11476770955)) (node (lf 819750800901554310) (lf 963883580894396494) (lf 134148203937872) (lf 819750800901554310)) (node (lf 127008023109831) (lf 6863008549512073887796) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389533805) (lf 860290894866645042) (lf 8389533805) (lf 8389533805))) (node (node (lf 5570453523) (lf 3359103) (lf 6936804524210208047140) (lf 5570453523)) (node (lf 102816485367955) (lf 9150404794865009737744) (lf 102816485367955) (lf 102816485367955)) (node (lf 100949364644900102929465414) (lf 1116994970222854202) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104664461493) (lf 134153237332048) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 720660063086346376) (lf 837759151358033948) (lf 1098969576328790054) (lf 720660063086346376)) (node (lf 101717107859607) (lf 1080947480969347096) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 12818571352) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153060609606975676) (lf 801715505831755784) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 9002839847275296391180) (lf 10000343173)) (node (lf 6509830173) (lf 1008906383028650038) (lf 101162318233656) (lf 6509830173)) (node (lf 4094074909) (lf 1135007169977434152) (lf 4094074909) (lf 4094074909)) (node (lf 1990819) (lf 860278799299035172) (lf 1990819) (lf 1990819))) (node (node (lf 86321394720907) (lf 3342675) (lf 9002839851673342902292) (lf 86321394720907)) (node (lf 7181131819) (lf 1008926176385433690) (lf 7181131819) (lf 7181131819)) (node (lf 5973352457) (lf 9297996781644673400884) (lf 5973352457) (lf 5973352457)) (node (lf 16040911055) (lf 105015709139000) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836931263069331460) (lf 837759150552727568) (lf 7453367401470543560740) (lf 10182836931263069331460)) (node (lf 64324987412517) (lf 8265069165716397735952) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465169) (lf 1080977167783411776) (lf 5436465169) (lf 5436465169)) (node (lf 16577650871) (lf 5460866824533992112136) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627475) (lf 1116999920441557020) (lf 882798990822244394) (lf 12550627475)) (node (lf 35737953558553) (lf 8265123213309972791320) (lf 35737953558553) (lf 35737953558553)) (node (lf 12765570287405265141786) (lf 882810539452432392) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2105535) (lf 7305793433487435923464) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208302727) (lf 3506479) (lf 7453376395475658784780) (lf 11208302727)) (node (lf 352291) (lf 1116994973108994106) (lf 103359999246396) (lf 352291)) (node (lf 516155) (lf 1080976068271767592) (lf 516155) (lf 516155)) (node (lf 7986798631) (lf 105014366961700) (lf 7986798631) (lf 7986798631))) (node (node (lf 5301739535) (lf 3490145) (lf 1098959680724140052) (lf 5301739535)) (node (lf 7315365925) (lf 684626312492679184) (lf 7315365925) (lf 7315365925)) (node (lf 129206509478091) (lf 8043708256622689763380) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255332435) (lf 1099000917242314812) (lf 8255332435) (lf 8255332435))) (node (node (lf 5838675991) (lf 878287699444989976) (lf 945846087204864036) (lf 5838675991)) (node (lf 134702591025331) (lf 9297861658262689251352) (lf 134702591025331) (lf 134702591025331)) (node (lf 63228026216531) (lf 8265105227498765598796) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056315) (lf 6789068426640514777096) (lf 2056315) (lf 2056315))) (node (node (lf 10478020867438799912972) (lf 117658683621416) (lf 828760193340211250) (lf 10478020867438799912972)) (node (lf 101717107974297) (lf 9150395794262824747036) (lf 101717107974297) (lf 101717107974297)) (node (lf 2072795) (lf 860268902083624972) (lf 2072795) (lf 2072795)) (node (lf 8658034801) (lf 1098953083654602760) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 84122371432583) (lf 3506491) (lf 1098955282677694476) (lf 84122371432583)) (node (lf 1026919682161262724) (lf 131954482479168) (lf 945863681135755332) (lf 1026919682161262724)) (node (lf 1614019) (lf 1135039055815114792) (lf 1614019) (lf 1614019)) (node (lf 16644882660) (lf 1004410480183771174) (lf 16644882660) (lf 16644882660))) (node (node (lf 10035172900632860393480) (lf 3342709) (lf 7231889378995314442276) (lf 10035172900632860393480)) (node (lf 16174669969) (lf 1008885487810969616) (lf 16174669969) (lf 16174669969)) (node (lf 42336231399437) (lf 8264979114614571089974) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936103172250681396) (lf 122608834707526) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 31337759285257) (lf 981874339165716504) (lf 6936804525309719674918) (lf 31337759285257)) (node (lf 6936804533563976614036) (lf 8264952076524132401176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2007237) (lf 9298167932724164952142) (lf 2007237) (lf 2007237)) (node (lf 2072701) (lf 747672310303211528) (lf 2072701) (lf 2072701))) (node (node (lf 6936696433977169445004) (lf 927848737299611694) (lf 7748524321546269409330) (lf 6936696433977169445004)) (node (lf 103916399648939) (lf 8043699236229295472668) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 122604942393356) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 7305649320498383061004) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3408145) (lf 738667311950757900) (lf 155653)) (node (lf 778273) (lf 1080959579020197934) (lf 97863783284786) (lf 778273)) (node (lf 138001394393243) (lf 8265069172313467502620) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843423) (lf 105012756578316) (lf 1843423) (lf 1843423))) (node (node (lf 83572078723204) (lf 3473729) (lf 6936714443421567451156) (lf 83572078723204)) (node (lf 56628003282983) (lf 927853684363739212) (lf 108857557385286) (lf 56628003282983)) (node (lf 5167947781) (lf 8043591159733843034158) (lf 5167947781) (lf 5167947781)) (node (lf 7315742795) (lf 860285396771553322) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389081661512712200) (lf 3473785) (lf 765702103854563364) (lf 10035389081661512712200)) (node (lf 1466419) (lf 6715425569931664982032) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 1116992771199598646) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712114419) (lf 1098987168514957382) (lf 16712114419) (lf 16712114419))) (node (node (lf 84628054252196339615170568) (lf 1080971123154092056) (lf 7231970444888118886438) (lf 84628054252196339615170568)) (node (lf 9002857885867424645268) (lf 7527091320773662916632) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 8855446079352376918102) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419772) (lf 6936741458422261956616) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 7158066364012550996100) (lf 3440925) (lf 7231925394598193938444) (lf 7158066364012550996100)) (node (lf 1826971) (lf 837769597188259894) (lf 882806687940509752) (lf 1826971)) (node (lf 33539064504349) (lf 963869282075574312) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990885) (lf 105013293219860) (lf 1990885) (lf 1990885))) (node (node (lf 13624369291) (lf 3408207) (lf 7305712375291212873748) (lf 13624369291)) (node (lf 22542605918217) (lf 1080977173353726030) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 8043600170231632674868) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 97862910869554) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 89620667195420) (lf 828752498637864996) (lf 12013723795)) (node (lf 8929061900174174208146) (lf 927820693310537744) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1071978770998051014) (lf 8855419042361449857082) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 1098993765584724050) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 918820090991370268) (lf 6936804527508742930474) (lf 1269787)) (node (lf 7010591510958326464662) (lf 8043699234030272217112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 860277697908342792) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007735) (lf 828737103596027912) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221601413) (lf 3424553) (lf 7748479264659274694668) (lf 13221601413)) (node (lf 6509830161) (lf 1135014320695902262) (lf 7748515319844572790844) (lf 6509830161)) (node (lf 139100906021045) (lf 1135009369000722472) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315693605) (lf 1004400584444756004) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479126669) (lf 3539287) (lf 846758099712180244) (lf 112710479126669)) (node (lf 1053944579064422562) (lf 1117015863829921888) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1663051) (lf 1080962874132135988) (lf 1663051) (lf 1663051)) (node (lf 1657386792662171728) (lf 1099000916973879352) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 86321931657349) (lf 927831143100301328) (lf 9002893903664964468772) (lf 86321931657349)) (node (lf 31339638464533) (lf 8265105194513416765456) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965261) (lf 1008926169741606976) (lf 7583965261) (lf 7583965261)) (node (lf 13872528070710259515448) (lf 6789032397843495747592) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8043618171440365453450) (lf 98959536488483) (lf 891806190613872682) (lf 8043618171440365453450)) (node (lf 35737953542185) (lf 85766202261532) (lf 35737953542185) (lf 35737953542185)) (node (lf 14698569883) (lf 74772159913992) (lf 14698569883) (lf 14698569883)) (node (lf 2023663) (lf 9002893888271801679880) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355901063) (lf 3326259) (lf 909804095912099852) (lf 13355901063)) (node (lf 1466531) (lf 112163272884288) (lf 7453376426261984362564) (lf 1466531)) (node (lf 1564847) (lf 981902372551442472) (lf 1564847) (lf 1564847)) (node (lf 1892519) (lf 90166329540644) (lf 1892519) (lf 1892519))) (node (node (lf 9731956875) (lf 3342691) (lf 6789149506826970382372) (lf 9731956875)) (node (lf 1433647) (lf 702640711002193936) (lf 1433647) (lf 1433647)) (node (lf 129206509461643) (lf 8043744285419708792884) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662515) (lf 122608700489796) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893319) (lf 819744752580083736) (lf 9002956954059747770404) (lf 10268893319)) (node (lf 134702322573477) (lf 927825091356852248) (lf 134702322573477) (lf 134702322573477)) (node (lf 12470512453668770955282) (lf 9150566957436944203852) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255135803) (lf 6125057697579801018376) (lf 8255135803) (lf 8255135803))) (node (node (lf 12684861595) (lf 131952334995496) (lf 7453331380370105925682) (lf 12684861595)) (node (lf 136351858475188) (lf 837755296893321244) (lf 136351858475188) (lf 136351858475188)) (node (lf 1843405) (lf 860285394758287372) (lf 1843405) (lf 1843405)) (node (lf 8657838145) (lf 7453151215494289850380) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 747674509863337996) (lf 1204357)) (node (lf 188431) (lf 878301994975412276) (lf 1098976173398786098) (lf 188431)) (node (lf 138001260044443) (lf 8265123215508996046876) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843297) (lf 1004392886789505044) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3178821) (lf 738671709997269012) (lf 1006739467)) (node (lf 56628540203047) (lf 981896882039767116) (lf 111056580640842) (lf 56628540203047)) (node (lf 15369543813) (lf 8264979110216524578862) (lf 15369543813) (lf 15369543813)) (node (lf 16040943787) (lf 882798991828877354) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940489) (lf 3219847) (lf 7305712384087305895972) (lf 9731940489)) (node (lf 32439284424723) (lf 8264952072126085890064) (lf 32439284424723) (lf 32439284424723)) (node (lf 13758980293) (lf 8265069186607118663734) (lf 13758980293) (lf 13758980293)) (node (lf 16443662517) (lf 111057050468426) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715094462613) (lf 1135014318682636312) (lf 846767995316830246) (lf 101715094462613)) (node (lf 65424633258023) (lf 837753097870065688) (lf 65424633258023) (lf 65424633258023)) (node (lf 47834326425623) (lf 8855446081551400173658) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020102025498824900668) (lf 765686708812726280) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 6936804511016068513804) (lf 1409392645)) (node (lf 1564815) (lf 918841538581725238) (lf 891813887195267128) (lf 1564815)) (node (lf 68723570860061) (lf 1116991671687872552) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 105013293285396) (lf 1990887) (lf 1990887))) (node (node (lf 1140957195) (lf 3539279) (lf 801722104780570644) (lf 1140957195)) (node (lf 1333096278779019272) (lf 1008923975214694486) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 4765294601) (lf 9297978767246163886132) (lf 4765294601) (lf 4765294601)) (node (lf 7449731119) (lf 1098983324385181746) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 119857706909763) (lf 7453331372673524531236) (lf 14161436819)) (node (lf 31339638579237) (lf 1134986279256588304) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092016033906830) (lf 963882476215304256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 14966161496) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959644171) (lf 981874339434151964) (lf 828755795830571050) (lf 3959644171)) (node (lf 9076653868811560468630) (lf 9298077831044803428376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882073) (lf 1004400582565707784) (lf 66526426882073) (lf 66526426882073)) (node (lf 974959) (lf 7231970428395444469768) (lf 974959) (lf 974959)))) (node (node (node (lf 7231862348606289805445) (lf 3391789) (lf 7305793435686459179020) (lf 7231862348606289805445)) (node (lf 10805780625) (lf 918841538850160698) (lf 7453376421863937851452) (lf 10805780625)) (node (lf 138551150198964) (lf 123151745286184) (lf 138551150198964) (lf 138551150198964)) (node (lf 2007269) (lf 1004406082002976804) (lf 2007269) (lf 2007269))) (node (node (lf 918813498284261508) (lf 3490139) (lf 882786896194338836) (lf 918813498284261508)) (node (lf 4093992997) (lf 1117024662070427760) (lf 4093992997) (lf 4093992997)) (node (lf 50033081278475) (lf 7896125296833490157620) (lf 50033081278475) (lf 50033081278475)) (node (lf 1974511) (lf 105015977574460) (lf 1974511) (lf 1974511))) (node (node (lf 10268876933) (lf 1008895936393117712) (lf 891802892078989348) (lf 10268876933)) (node (lf 64325524299813) (lf 8855446040869469945872) (lf 64325524299813) (lf 64325524299813)) (node (lf 62127843418129) (lf 1135039055815114816) (lf 62127843418129) (lf 62127843418129)) (node (lf 13872528070710125068344) (lf 7453115184498247565320) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 33537319477269) (lf 107214597963816) (lf 93465736773674) (lf 33537319477269)) (node (lf 66524279119913) (lf 1116978477548240924) (lf 66524279119913) (lf 66524279119913)) (node (lf 120410684874907) (lf 105012487979016) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958079) (lf 909801898767892488) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1677795335) (lf 3424567) (lf 945832893065330700) (lf 1677795335)) (node (lf 6778331173) (lf 117660831105088) (lf 909834882237677636) (lf 6778331173)) (node (lf 11806492703664705601568) (lf 1008926169741606952) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781927) (lf 1098983323445657636) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222795) (lf 3457393) (lf 747687703466000420) (lf 11745222795)) (node (lf 11745452199) (lf 9150287701274697891856) (lf 11745452199) (lf 11745452199)) (node (lf 8634058123378647646346) (lf 9150566944242804670516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846315699) (lf 122608700555332) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642899) (lf 89620398735384) (lf 6789167522324991524902) (lf 14429642899)) (node (lf 134702859493557) (lf 1116976278524985368) (lf 134702859493557) (lf 134702859493557)) (node (lf 14698569875) (lf 9298167931624653324364) (lf 14698569875) (lf 14698569875)) (node (lf 16980598971) (lf 7231862342004387381256) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638221) (lf 810743601377476654) (lf 7305793456577180106802) (lf 103914654638221)) (node (lf 1531963) (lf 9297996768450533867548) (lf 1531963) (lf 1531963)) (node (lf 15101173917) (lf 882810539720867852) (lf 15101173917) (lf 15101173917)) (node (lf 17249018081) (lf 666609717912698892) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 7231889365801174908940) (lf 1204359)) (node (lf 1319067) (lf 107214463828020) (lf 846777890384609336) (lf 1319067)) (node (lf 9224227824150619963546) (lf 95661806960680) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450596896) (lf 860285395295158292) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 5033517067) (lf 3375433) (lf 747678909252026388) (lf 5033517067)) (node (lf 88859811120685952352403462) (lf 1080976073842098252) (lf 1098989367538319434) (lf 88859811120685952352403462)) (node (lf 6912925767) (lf 1135002771931004974) (lf 6912925767) (lf 6912925767)) (node (lf 1126030764498567338) (lf 105014769844266) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1204243) (lf 3441021) (lf 801730899531415588) (lf 1204243)) (node (lf 102816619602099) (lf 819734301314039824) (lf 102816619602099) (lf 102816619602099)) (node (lf 112713499443340) (lf 9150593966940080570422) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712114405) (lf 14965997648) (lf 16712114405) (lf 16712114405))) (node (node (lf 101715094446217) (lf 878300893853155356) (lf 882796792335859750) (lf 101715094446217)) (node (lf 101717107957927) (lf 918817891968090136) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 9298240000213807661152) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050869) (lf 6936777487219280986120) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 828739302619283468) (lf 4630683653)) (node (lf 2214830105) (lf 963877534855512118) (lf 101160975990840) (lf 2214830105)) (node (lf 4362575901) (lf 1008906378532012072) (lf 4362575901) (lf 4362575901)) (node (lf 1925315) (lf 1098983322371915796) (lf 1925315) (lf 1925315))) (node (node (lf 5167521805) (lf 3227987) (lf 828743700665794580) (lf 5167521805)) (node (lf 3154468875) (lf 1117010368419266646) (lf 3154468875) (lf 3154468875)) (node (lf 5973352517) (lf 7896044232040197341236) (lf 5973352517) (lf 5973352517)) (node (lf 16175194287) (lf 882810542673657912) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182836931263069331474) (lf 107212047712272) (lf 846766897147379748) (lf 10182836931263069331474)) (node (lf 33538661834773) (lf 8855355968876922372112) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523155985) (lf 1117004865827602496) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880247) (lf 134153237332076) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361547) (lf 1080953531236483100) (lf 846770193803214890) (lf 10537361547)) (node (lf 31339772813337) (lf 8265105198911463276568) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120901657) (lf 860290892048072712) (lf 8120901657) (lf 8120901657)) (node (lf 2105591) (lf 846751502642413576) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4765048839) (lf 3408175) (lf 882782498684698636) (lf 4765048839)) (node (lf 1335331) (lf 981886984287633466) (lf 891816087560699964) (lf 1335331)) (node (lf 138551150149788) (lf 927853678659469352) (lf 138551150149788) (lf 138551150149788)) (node (lf 15369543845) (lf 1004411579561197604) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3408225) (lf 909808495837659156) (lf 1171471)) (node (lf 7315365931) (lf 5756068777307456864272) (lf 7315365931) (lf 7315365931)) (node (lf 99740291233316286277107722) (lf 9150503893848021368884) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852679251) (lf 122608163684412) (lf 7852679251) (lf 7852679251))) (node (node (lf 6641530511650192507012) (lf 1080971122617221136) (lf 7748542328248197529636) (lf 6641530511650192507012)) (node (lf 103916265447603) (lf 702645109048705048) (lf 103916265447603) (lf 103916265447603)) (node (lf 62128917192721) (lf 8855365009061525962828) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712114361) (lf 9002641686692668473352) (lf 16712114361) (lf 16712114361))) (node (node (lf 10478020867438799962132) (lf 112161125400616) (lf 6936804531906789441586) (lf 10478020867438799962132)) (node (lf 66524816023577) (lf 810733699129049116) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980386011) (lf 1098983321566609416) (lf 16980386011) (lf 16980386011)) (node (lf 8658067569) (lf 945830695786921992) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2751602697) (lf 3391803) (lf 945832894810177548) (lf 2751602697)) (node (lf 98967120789636) (lf 123151745310784) (lf 107758045757508) (lf 98967120789636)) (node (lf 581699) (lf 1117015860944044072) (lf 581699) (lf 581699)) (node (lf 136355549855972) (lf 860288695038050342) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 13892968591) (lf 3178869) (lf 6567806592340562624548) (lf 13892968591)) (node (lf 16040452263) (lf 79169132494864) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162635) (lf 9150666023434607001652) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727597867123) (lf 1098986069003329604) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7896026202252887867526) (lf 927848735823216664) (lf 765703203366191142) (lf 7896026202252887867526)) (node (lf 103915996881045) (lf 810731500105793560) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728661) (lf 8855419053356566134862) (lf 1728661) (lf 1728661)) (node (lf 16846250171) (lf 738665112927502344) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312397) (lf 107214061174830) (lf 882803390747803698) (lf 10537312397)) (node (lf 94905178124558541550665754) (lf 1134992876326354972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2072733) (lf 909832137485139980) (lf 2072733) (lf 2072733)) (node (lf 3260675) (lf 6789140486433576091660) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335435) (lf 3490073) (lf 765688908372852748) (lf 1335435)) (node (lf 1826977) (lf 981891933230809140) (lf 7305793459875714990136) (lf 1826977)) (node (lf 4362575931) (lf 837768490630152232) (lf 4362575931) (lf 4362575931)) (node (lf 942183) (lf 1004406080929234964) (lf 942183) (lf 942183))) (node (node (lf 13624254603) (lf 3244363) (lf 7748398204264028389396) (lf 13624254603)) (node (lf 1035927981531652258) (lf 963883583041880142) (lf 134148204101712) (lf 1035927981531652258)) (node (lf 118211393151111) (lf 819754092523339828) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584194637) (lf 1004406082942500914) (lf 7584194637) (lf 7584194637))) (node (node (lf 10134659219) (lf 3383707) (lf 7231952429390097743908) (lf 10134659219)) (node (lf 133603213615283) (lf 837748699823554576) (lf 133603213615283) (lf 133603213615283)) (node (lf 100949364644900102929465358) (lf 1135009369000771642) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549813) (lf 134148203995216) (lf 16980549813) (lf 16980549813))) (node (node (lf 828750302635278484) (lf 878304192388087836) (lf 91266713583654) (lf 828750302635278484)) (node (lf 135802102669479) (lf 1116976278525181976) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 134153237332063) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056891) (lf 801715506368626696) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11074084997) (lf 3326245) (lf 7231970430594467725324) (lf 11074084997)) (node (lf 2214797329) (lf 1008913531129298998) (lf 1098979471933505592) (lf 2214797329)) (node (lf 8389107765) (lf 102258876825640) (lf 8389107765) (lf 8389107765)) (node (lf 8929278100447367282850) (lf 1004393987374891044) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112709673787531) (lf 3359063) (lf 7231970434992514236436) (lf 112709673787531)) (node (lf 102816082649227) (lf 1117012567442522202) (lf 102816082649227) (lf 102816082649227)) (node (lf 1477229061658427460) (lf 918833285130879028) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 16040911023) (lf 105015709204536) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321931657363) (lf 89619861864464) (lf 882795692287361060) (lf 86321931657363)) (node (lf 64324987412501) (lf 8855364976076177129488) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192783) (lf 1117005965339246656) (lf 62128917192783) (lf 62128917192783)) (node (lf 9150697582724241866934) (lf 6051162634893771505672) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111123) (lf 1134996726765027356) (lf 7748515309948968140842) (lf 14698111123)) (node (lf 66524816023607) (lf 8855446045267516456984) (lf 66524816023607) (lf 66524816023607)) (node (lf 12765696389844703002650) (lf 882780300131205128) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056439) (lf 7453367386077380771848) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355786375) (lf 3162419) (lf 891789697402585100) (lf 13355786375)) (node (lf 417827) (lf 1116999922454822970) (lf 103361341423676) (lf 417827)) (node (lf 516151) (lf 1117004865827602472) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 90166329475108) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154239499) (lf 3514795) (lf 81371108933652) (lf 3154239499)) (node (lf 7315169293) (lf 7526956208386795044880) (lf 7315169293) (lf 7315169293)) (node (lf 113813212455051) (lf 8265069185507607035956) (lf 113813212455051) (lf 113813212455051)) (node (lf 7718199347) (lf 891820484734795844) (lf 7718199347) (lf 7718199347))) (node (node (lf 3691175955) (lf 107212584583192) (lf 90165859713060) (lf 3691175955)) (node (lf 103915996995749) (lf 810731499300388888) (lf 103915996995749) (lf 103915996995749)) (node (lf 50033618214931) (lf 9150548943038434689100) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615707) (lf 6936642379230459625480) (lf 8389615707) (lf 8389615707))) (node (node (lf 86322065875085) (lf 117660831105064) (lf 7748461271151486107698) (lf 86322065875085)) (node (lf 136901614297269) (lf 9297969746852769595420) (lf 136901614297269) (lf 136901614297269)) (node (lf 1794205) (lf 860277698176778252) (lf 1794205) (lf 1794205)) (node (lf 8658034785) (lf 6567707499954620760076) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 84122371432581) (lf 3350935) (lf 1098955282677858316) (lf 84122371432581)) (node (lf 1026919682161262724) (lf 136350381572160) (lf 107759388000324) (lf 1026919682161262724)) (node (lf 1630403) (lf 1135043453861691432) (lf 1630403) (lf 1630403)) (node (lf 16644964582) (lf 105014501244966) (lf 16644964582) (lf 16644964582))) (node (node (lf 82209907356971112272592904) (lf 3252619) (lf 7305676355290286866468) (lf 82209907356971112272592904)) (node (lf 1425552) (lf 1080943082922639376) (lf 1425552) (lf 1425552)) (node (lf 59928551710733) (lf 918834384642506806) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724918087124272316468) (lf 108864469663814) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 48929945329673) (lf 981891931351760920) (lf 7231952430489609371686) (lf 48929945329673)) (node (lf 9002857885867424759972) (lf 8855247886883911794712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1613973) (lf 9298239990318203011150) (lf 1613973) (lf 1613973)) (node (lf 68727732084845) (lf 747672310840082440) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270363) (lf 963877534318641198) (lf 9002902918560800620594) (lf 270363)) (node (lf 103916399648923) (lf 8265060165114212745244) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 945860934504169484) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 7453223273088327909388) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440913) (lf 6272640659568023879692) (lf 77978150488493595035746308)) (node (lf 221207) (lf 1116999921649516590) (lf 1098976173398556722) (lf 221207)) (node (lf 102816351084699) (lf 8855364982673246896156) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 1098983321835044876) (lf 1827035) (lf 1827035))) (node (node (lf 83572548509830) (lf 3506497) (lf 7305649324896429572116) (lf 83572548509830)) (node (lf 30239321546759) (lf 927853686511222860) (lf 108858899562566) (lf 30239321546759)) (node (lf 11953940561512599404548) (lf 8264952088618760306734) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315742763) (lf 1004403883382341674) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956877) (lf 3506553) (lf 6789203550022498926628) (lf 9731956877)) (node (lf 32439284441139) (lf 810727102059282448) (lf 32439284441139) (lf 32439284441139)) (node (lf 12249124497688531386436) (lf 1135007169977516086) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136905641320629) (lf 1099000917913403462) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 84628054252200188107210760) (lf 1116982327987077144) (lf 7305757421183091310630) (lf 84628054252200188107210760)) (node (lf 1499191) (lf 7896026202248525037592) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 9150593984532266614870) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025499227619388) (lf 7231889363602151653384) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1089541) (lf 3473693) (lf 7305712370893166362636) (lf 1089541)) (node (lf 1237135) (lf 878304194132918326) (lf 882806689282687032) (lf 1237135)) (node (lf 68723570860085) (lf 981883680853491752) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876163) (lf 81370236452884) (lf 1876163) (lf 1876163))) (node (node (lf 13624500363) (lf 3440975) (lf 801722102901522452) (lf 13624500363)) (node (lf 31338833174537) (lf 1117005970372755534) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466157489704943750) (lf 8264961099116549947444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 105015306551346) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 100066497421366) (lf 9002839860469435924516) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 1008885487811166224) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 999912930287337614) (lf 9150593969139103825978) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986798647) (lf 1099000918718709842) (lf 7986798647) (lf 7986798647))) (node (node (lf 3959660571) (lf 918841536836894748) (lf 7231952432688632627242) (lf 3959660571)) (node (lf 9076653869361651925158) (lf 8265060162915189489688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 1004392885984198664) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007727) (lf 828737104132898824) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11074183301) (lf 3457321) (lf 846753701665669132) (lf 11074183301)) (node (lf 6510092321) (lf 102265520652346) (lf 882808886963765308) (lf 6510092321)) (node (lf 139100906021021) (lf 112155286831144) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564549) (lf 860288694903832612) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093893) (lf 3359067) (lf 846758101054357524) (lf 112710479093893)) (node (lf 1053937981793255562) (lf 1117015865977405536) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 50033081294923) (lf 1116991671687970868) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161132323242064) (lf 882810542942093372) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 99516339658901) (lf 963859940119330832) (lf 7453376408669798318116) (lf 99516339658901)) (node (lf 64325255864357) (lf 9150548910053085855760) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448785) (lf 1080987063388209216) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955258445950812216) (lf 6936606350433440595976) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1286173) (lf 98960543219752) (lf 891806191956049962) (lf 1286173)) (node (lf 35737953542169) (lf 918820090991149084) (lf 35737953542169) (lf 35737953542169)) (node (lf 16846119115) (lf 74773166686216) (lf 16846119115) (lf 16846119115)) (node (lf 2023647) (lf 891787498379329544) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 7748542315054057996300) (lf 13356032135)) (node (lf 1351717) (lf 113260637044800) (lf 891820483728162884) (lf 1351717)) (node (lf 11806208975238779568160) (lf 1008923970718318632) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 122606553071652) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956871) (lf 3244397) (lf 6936723459416915230756) (lf 9731956871)) (node (lf 11142112669538808283150) (lf 7526974222785304559632) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8634058124478226456770) (lf 8265105214304626065460) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880275) (lf 945863686705791044) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282175639) (lf 878301993096364056) (lf 90167201955876) (lf 12282175639)) (node (lf 134702322573461) (lf 963853888912687128) (lf 134702322573461) (lf 134702322573461)) (node (lf 14698602707) (lf 9298140910026889052236) (lf 14698602707) (lf 14698602707)) (node (lf 16980599027) (lf 6272631650169745866760) (lf 16980599027) (lf 16980599027))) (node (node (lf 88521223348365) (lf 131954482479144) (lf 846774591849726002) (lf 88521223348365)) (node (lf 1116994424628740248) (lf 7527109337371195686940) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 2072801) (lf 1004400582834143244) (lf 2072801) (lf 2072801)) (node (lf 17249050873) (lf 666609716033650700) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 747674511205515276) (lf 1335429)) (node (lf 778263) (lf 837768497676632116) (lf 7231970454783723536440) (lf 778263)) (node (lf 7010609527555859234970) (lf 8855446047466539712540) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450662480) (lf 860278798225293332) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 2885787659) (lf 3260741) (lf 9002749779680795328532) (lf 2885787659)) (node (lf 56628540137479) (lf 1008918477656555596) (lf 111057922818122) (lf 56628540137479)) (node (lf 1026932878448541828) (lf 918829986595995694) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16846250187) (lf 1004410480452206634) (lf 16846250187) (lf 16846250187))) (node (node (lf 10805715085) (lf 3375485) (lf 7453286336677250744356) (lf 10805715085)) (node (lf 63225878470707) (lf 9150395787665754980368) (lf 63225878470707) (lf 63225878470707)) (node (lf 112713566560397) (lf 8265105215404137693238) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104933028069) (lf 115455096930384) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 101715094462601) (lf 89620666974236) (lf 846767996659007526) (lf 101715094462601)) (node (lf 93696104730989123407855654) (lf 7527109335172172431384) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 9150593986731289870426) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599029) (lf 765686709349597192) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 7231952416195958210572) (lf 2483134469)) (node (lf 1826959) (lf 927841589735833654) (lf 891813888537444408) (lf 1826959)) (node (lf 4362575925) (lf 1135006070465789992) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 81370236518420) (lf 1892547) (lf 1892547))) (node (node (lf 1140957189) (lf 3260753) (lf 9002812830075578630164) (lf 1140957189)) (node (lf 1333096278779002888) (lf 1008923977362178134) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 5973352519) (lf 837768491032854580) (lf 5973352519) (lf 5973352519)) (node (lf 16175194347) (lf 1099000916571226162) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 878285499884830736) (lf 846766895268331556) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 7600977371862391160848) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436465229) (lf 981896874993221696) (lf 5436465229) (lf 5436465229)) (node (lf 16712130775) (lf 134153237332056) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107127819) (lf 981891931620196380) (lf 828755797172748330) (lf 6107127819)) (node (lf 1515577) (lf 7896134288639582126104) (lf 1515577) (lf 1515577)) (node (lf 8120967257) (lf 860288693024784392) (lf 8120967257) (lf 8120967257)) (node (lf 974943) (lf 7305757404690416893960) (lf 974943) (lf 974943)))) (node (node (node (lf 1105927) (lf 3457325) (lf 7453367388276404027404) (lf 1105927)) (node (lf 15100813465) (lf 927843788759089210) (lf 891816085681651772) (lf 15100813465)) (node (lf 1135011022429913244) (lf 131948912050216) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876165) (lf 882810541331480612) (lf 1876165) (lf 1876165))) (node (node (lf 918820095555379338) (lf 3539291) (lf 882786898073387028) (lf 918820095555379338)) (node (lf 2885984269) (lf 1135039058432458864) (lf 2885984269) (lf 2885984269)) (node (lf 99740291233317385855918146) (lf 8043699249423435006004) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2105585) (lf 103360469008444) (lf 2105585) (lf 2105585))) (node (node (lf 12147957909) (lf 1008885487811190800) (lf 891802893421166628) (lf 12147957909)) (node (lf 64325524299797) (lf 9150593946049359642640) (lf 64325524299797) (lf 64325524299797)) (node (lf 7584096337) (lf 1135043453861691456) (lf 7584096337) (lf 7584096337)) (node (lf 16712130805) (lf 630578719991365640) (lf 16712130805) (lf 16712130805))) (node (node (lf 33537050976269) (lf 102265520603176) (lf 1098971775352045610) (lf 33537050976269)) (node (lf 66524279119897) (lf 1134992876326158364) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003407790235) (lf 74773166751752) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445859000902036996286) (lf 74772696924168) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1140924421) (lf 3506487) (lf 76971720179724) (lf 1140924421)) (node (lf 29139809902597) (lf 119857706909760) (lf 7748542345840383574084) (lf 29139809902597)) (node (lf 11806492703664705568800) (lf 1080983764853276712) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 1099000915631702052) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706443) (lf 3482023) (lf 747687704002871332) (lf 13892706443)) (node (lf 11745452175) (lf 9297861653864642740240) (lf 11745452175) (lf 11745452175)) (node (lf 8634058124478159274122) (lf 8855446060660679245876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 107764958199876) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159239) (lf 107212584779800) (lf 6936741474914936373286) (lf 12282159239)) (node (lf 101716973625493) (lf 1134990677302902808) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929206034056095482002) (lf 9298239989218691383372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315739) (lf 7305649318299359805448) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805813389) (lf 878301994572759086) (lf 882803388868755506) (lf 10805813389)) (node (lf 33539064487979) (lf 918820090991345692) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980385949) (lf 882782499154460684) (lf 16980385949) (lf 16980385949)) (node (lf 17248952545) (lf 6125057699778824273932) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335431) (lf 3326229) (lf 7305676342096147333132) (lf 1335431)) (node (lf 1319063) (lf 918841538447507508) (lf 846777890921480248) (lf 1319063)) (node (lf 9224227823600260169882) (lf 963865983540641832) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471083827036192) (lf 1004400583371014164) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 9597722763) (lf 3424585) (lf 6789167512429386874900) (lf 9597722763)) (node (lf 100617059360903) (lf 1117004870861127756) (lf 115455969345616) (lf 100617059360903)) (node (lf 5839052807) (lf 7896134300734210031662) (lf 5839052807) (lf 5839052807)) (node (lf 68726792478797) (lf 1098983323848310826) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3422724115) (lf 3506557) (lf 801730900873592868) (lf 3422724115)) (node (lf 100617462112403) (lf 7600878292670588829712) (lf 100617462112403) (lf 100617462112403)) (node (lf 1695823) (lf 918836583665762362) (lf 1695823) (lf 1695823)) (node (lf 136905641205941) (lf 7248535632) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 101715631349897) (lf 819744752848519196) (lf 91265371340838) (lf 101715631349897)) (node (lf 101717107957911) (lf 963853888912883736) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 9298276029010826690656) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050813) (lf 7231925392399170682888) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 828739303156154380) (lf 4630814725)) (node (lf 2214830097) (lf 981884785264377910) (lf 101162318168120) (lf 2214830097)) (node (lf 8389140541) (lf 1080963973643681832) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 1098959680724262932) (lf 1925283) (lf 1925283))) (node (node (lf 1946263557) (lf 3277139) (lf 828743701202665492) (lf 1946263557)) (node (lf 7181033515) (lf 1135024766928781398) (lf 7181033515) (lf 7181033515)) (node (lf 5436383241) (lf 8264979113515059462196) (lf 5436383241) (lf 5436383241)) (node (lf 16040943823) (lf 1004410481391730744) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182836929063844724740) (lf 878300893047848976) (lf 9002857874867945439268) (lf 10182836929063844724740)) (node (lf 64325524299827) (lf 9298077826646756917264) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510223439) (lf 1135019264605519936) (lf 6510223439) (lf 6510223439)) (node (lf 16577781975) (lf 134148204101727) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550643867) (lf 1080971123422527516) (lf 846770194340085802) (lf 12550643867)) (node (lf 66524279136309) (lf 9150548914451132366872) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 846751503112175624) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 846751503984590856) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9597689991) (lf 3440943) (lf 882782500026875916) (lf 9597689991)) (node (lf 303139) (lf 1008908582051905594) (lf 7748542341442337062972) (lf 303139)) (node (lf 1564735) (lf 963882476215304232) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 909832139095752740) (lf 1892455) (lf 1892455))) (node (node (lf 1140973579) (lf 3440993) (lf 81369766690836) (lf 1140973579)) (node (lf 7315218445) (lf 684626310882066448) (lf 7315218445) (lf 7315218445)) (node (lf 99740291233317385788735498) (lf 9298077846437966217268) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679219) (lf 105015977803836) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 1134996725959720976) (lf 909817290588504100) (lf 1237015)) (node (lf 101716973740197) (lf 7526974227183351070744) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901350691461298487312) (lf 9298086866831360507980) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17249018041) (lf 6051198663690790535176) (lf 17249018041) (lf 17249018041))) (node (node (lf 10478020867438799962124) (lf 113260637044776) (lf 7231952437086679138354) (lf 10478020867438799962124)) (node (lf 66524279021593) (lf 7527082315773431414812) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101288605) (lf 1098953083654496264) (lf 15101288605) (lf 15101288605)) (node (lf 8658067553) (lf 74774039166984) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2751668233) (lf 3440955) (lf 9002956940865608237068) (lf 2751668233)) (node (lf 125356406513826) (lf 123158389325888) (lf 107759387934788) (lf 125356406513826)) (node (lf 614467) (lf 1135030259721961512) (lf 614467) (lf 614467)) (node (lf 136355549855972) (lf 860290894061338662) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 7600842263877932630150) (lf 3277173) (lf 6789167521225479897124) (lf 7600842263877932630150)) (node (lf 131403384971407) (lf 918813493921382416) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388921869) (lf 9298276004821570879540) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727597867109) (lf 1099000917779185732) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1253401) (lf 963859940656201752) (lf 801731998506172454) (lf 1253401)) (node (lf 134702859460773) (lf 7527082313574408159256) (lf 134702859460773) (lf 134702859460773)) (node (lf 14161584277) (lf 8855446074954330406990) (lf 14161584277) (lf 14161584277)) (node (lf 16846119099) (lf 6272640657369000624136) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684861589) (lf 918829992434565166) (lf 9002893911361545863218) (lf 12684861589)) (node (lf 94905178124558541550600218) (lf 7600977378459460927516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980222109) (lf 105012756348940) (lf 16980222109) (lf 16980222109)) (node (lf 3285391) (lf 6936714439023520940044) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597579) (lf 3522841) (lf 765688909715030028) (lf 1597579)) (node (lf 1269911) (lf 1008905283517022260) (lf 7453367412465659838520) (lf 1269911)) (node (lf 35738222026781) (lf 98960341893160) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 882810540257738772) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3391821) (lf 6789203541226405904404) (lf 11476787339)) (node (lf 1035923583015338118) (lf 1008919577168183374) (lf 134148204101720) (lf 1035923583015338118)) (node (lf 1035945575865442498) (lf 7527091336166825705524) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8389501029) (lf 882810542271004722) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403094675) (lf 3408255) (lf 7305739405685070168100) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 8264979093723850162192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364644900102929432590) (lf 8265069188806141919290) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298276040563618513076) (lf 134155384815696) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 828746454143238280) (lf 89620667170844) (lf 1098969576328855590) (lf 828746454143238280)) (node (lf 135802102669463) (lf 1134990677303099416) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553853078) (lf 860268901815189512) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056887) (lf 801715507710803976) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13221568645) (lf 3162407) (lf 7305757406889440149516) (lf 13221568645)) (node (lf 4362346521) (lf 1080971125167358006) (lf 1098979471933669432) (lf 4362346521)) (node (lf 68723570810909) (lf 963872580610506792) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 860280998322323492) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093899) (lf 3424599) (lf 7305757411287486660628) (lf 112710479093899)) (node (lf 129205167055019) (lf 1135026965952036954) (lf 129205167055019) (lf 129205167055019)) (node (lf 1477229060987322376) (lf 927840484519837748) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16040714415) (lf 122607895248952) (lf 16040714415) (lf 16040714415))) (node (node (lf 99516071190675) (lf 107212047908880) (lf 7748515306650433257508) (lf 99516071190675)) (node (lf 33538930286629) (lf 9150512881256066826256) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750412305) (lf 981902372551442496) (lf 53331750412305) (lf 53331750412305)) (node (lf 2039929) (lf 6124949611188743929864) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 1135014318951071772) (lf 882798991359115306) (lf 12550627467)) (node (lf 31339772715033) (lf 9150593950447406153752) (lf 31339772715033) (lf 31339772715033)) (node (lf 12765696389844702937114) (lf 1004410478170505224) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2056431) (lf 882780299124572168) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208351879) (lf 3227955) (lf 891789697939456012) (lf 11208351879)) (node (lf 1351843) (lf 1135009371618508858) (lf 1098981670956695612) (lf 1351843)) (node (lf 516143) (lf 1135019264605519912) (lf 516143) (lf 516143)) (node (lf 1958119) (lf 945860936114782244) (lf 1958119) (lf 1958119))) (node (node (lf 5301723147) (lf 3539297) (lf 1098959680724205588) (lf 5301723147)) (node (lf 7315365901) (lf 702640709391581200) (lf 7315365901) (lf 7315365901)) (node (lf 129206375243915) (lf 8855364995867386429492) (lf 129206375243915) (lf 129206375243915)) (node (lf 16577896691) (lf 1004411581708681284) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659591) (lf 878297595049787416) (lf 90167201890340) (lf 5838659591)) (node (lf 103915996995733) (lf 819738698689347608) (lf 103915996995733) (lf 103915996995733)) (node (lf 12470512453668972421186) (lf 9298122895628379537484) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615675) (lf 666607517010395144) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186389) (lf 119857706909736) (lf 828760193877082162) (lf 103914386186389)) (node (lf 136901614297241) (lf 7527091322972686172188) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980336845) (lf 1004392886252634124) (lf 16980336845) (lf 16980336845)) (node (lf 8658034753) (lf 6789068428839538032652) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 684626317392527492) (lf 3375425) (lf 6125057704176870785044) (lf 684626317392527492)) (node (lf 1368103) (lf 136352529055808) (lf 1098986069003436100) (lf 1368103)) (node (lf 1663171) (lf 6715425586424339398702) (lf 1663171) (lf 1663171)) (node (lf 16644964580) (lf 105014501408806) (lf 16644964580) (lf 16644964580))) (node (node (lf 10035389073414974177288) (lf 3375481) (lf 765702101975515172) (lf 10035389073414974177288)) (node (lf 1966254) (lf 1116971880478474256) (lf 1966254) (lf 1966254)) (node (lf 59928820162629) (lf 927841584031465526) (lf 59928820162629) (lf 59928820162629)) (node (lf 13724936101522781798452) (lf 108858027212870) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 48932092846101) (lf 1008895936929988632) (lf 828753596270444582) (lf 48932092846101)) (node (lf 9002857885867424759956) (lf 9150395792063801491480) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2007189) (lf 8265123247394833252438) (lf 2007189) (lf 2007189)) (node (lf 70926889558125) (lf 747672312182259720) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 270359) (lf 981880387217866798) (lf 9002920932959310135346) (lf 270359)) (node (lf 138001394393267) (lf 8855355975473992138780) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 105012756414476) (lf 778331) (lf 778331)) (node (lf 3350935) (lf 738667310071709708) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1106053) (lf 3457297) (lf 6789149493632830849036) (lf 1106053)) (node (lf 221199) (lf 1135002774548742190) (lf 9002956961756329164850) (lf 221199)) (node (lf 138001260109995) (lf 8043744272225569259548) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 1099000914021089292) (lf 1827031) (lf 1827031))) (node (node (lf 83572548509828) (lf 3522881) (lf 738671708118220820) (lf 83572548509828)) (node (lf 56628540153895) (lf 963882483530252364) (lf 945864780647383110) (lf 56628540153895)) (node (lf 15369609413) (lf 819750793988456494) (lf 15369609413) (lf 15369609413)) (node (lf 7181262891) (lf 860290894329774122) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956873) (lf 3539321) (lf 6936777502612443775012) (lf 9731956873)) (node (lf 30240126951443) (lf 7527082309176361648144) (lf 30240126951443) (lf 30240126951443)) (node (lf 12248998395249496195084) (lf 8265060179407863906358) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16980549875) (lf 111057050402890) (lf 16980549875) (lf 16980549875))) (node (node (lf 84628054252200188107194376) (lf 1116999920173121560) (lf 7453331373773036159014) (lf 84628054252200188107194376)) (node (lf 31339772796967) (lf 8264961083723387158552) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587159) (lf 9298167937122211463254) (lf 48934106587159) (lf 48934106587159)) (node (lf 14020102025499227553852) (lf 7305676339897124077576) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 801717704855011340) (lf 1409359877)) (node (lf 1564823) (lf 100066497396790) (lf 9002893914660080746552) (lf 1564823)) (node (lf 4094124061) (lf 1008905279020367912) (lf 4094124061) (lf 4094124061)) (node (lf 1876131) (lf 122605479264276) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 7748434233061047418900) (lf 7453250302387237781643)) (node (lf 31338833158153) (lf 1135020368882270286) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436399685) (lf 8855256909476329340980) (lf 5436399685) (lf 5436399685)) (node (lf 7584210991) (lf 122607492595762) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 102265520676922) (lf 7231970443788607258660) (lf 12013756563)) (node (lf 1482805) (lf 1080943082922835984) (lf 1482805) (lf 1482805)) (node (lf 1071978770998050958) (lf 9298167921729048674362) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986667575) (lf 12818677848) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 927831143905607708) (lf 7305739408983605051434) (lf 6107144219)) (node (lf 9076653869361651925142) (lf 8855355973274968883224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901719) (lf 860278797419986952) (lf 8120901719) (lf 8120901719)) (node (lf 1007711) (lf 828737105475076104) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221666949) (lf 3506473) (lf 846753703007846412) (lf 13221666949)) (node (lf 10805813401) (lf 107214866481210) (lf 882808888305942588) (lf 10805813401)) (node (lf 139100905971869) (lf 113254932676648) (lf 139100905971869) (lf 139100905971869)) (node (lf 7852564517) (lf 1004403882979688484) (lf 7852564517) (lf 7852564517))) (node (node (lf 702640716170477700) (lf 3391835) (lf 9002857866071852417044) (lf 702640716170477700)) (node (lf 1053944578863022218) (lf 1135030262339436640) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 58829979623499) (lf 1135006070465888308) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657395039200723024) (lf 1004410481660166204) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10537345173) (lf 963877532305375248) (lf 891802891542118436) (lf 10537345173)) (node (lf 64325255864341) (lf 8265123208911926280208) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192781) (lf 1117015860944044096) (lf 62128917192781) (lf 62128917192781)) (node (lf 13872496543863466033208) (lf 7231754255613330292744) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15944730714125) (lf 107214463729704) (lf 9002902914162754109482) (lf 15944730714125)) (node (lf 66524816023605) (lf 1008892084880736284) (lf 66524816023605) (lf 66524816023605)) (node (lf 14698504347) (lf 122604673957896) (lf 14698504347) (lf 14698504347)) (node (lf 2023615) (lf 891787498916200456) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 909804096448970764) (lf 7305658333200028598407)) (node (lf 3557105701) (lf 113262784528448) (lf 891820484265033796) (lf 3557105701)) (node (lf 11806492703664705601592) (lf 1080981565829988392) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 105014367191076) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745239183) (lf 3285391) (lf 7231871364596804927524) (lf 11745239183)) (node (lf 11142328850567594852366) (lf 7600761199080276983824) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8043708269824413548682) (lf 9150548929844295155764) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880243) (lf 1004418178778546244) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429659287) (lf 837759151089598488) (lf 1098968476817227812) (lf 14429659287)) (node (lf 103916265447589) (lf 1008889885857480728) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 8855446073854818779212) (lf 16309215443) (lf 16309215443)) (node (lf 16980599019) (lf 6789140484234552836104) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914654638229) (lf 138549404860456) (lf 846774593728774194) (lf 103914654638229)) (node (lf 136351858475160) (lf 8264979100320919928860) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843357) (lf 860288693293219852) (lf 1843357) (lf 1843357)) (node (lf 17249050865) (lf 7748299120674179547148) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 6789167508031340363788) (lf 1597573)) (node (lf 778255) (lf 878304193998700596) (lf 7305757431078695960632) (lf 778255)) (node (lf 9224227824150620029098) (lf 9298167905236374257692) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12986944728738332016672) (lf 1004393986301149204) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 5033271307) (lf 3293509) (lf 747678907372978196) (lf 5033271307)) (node (lf 88858040197222780681601030) (lf 1008918479804039244) (lf 945866979670638666) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 1008901980485582894) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 93464864358442) (lf 16846250155) (lf 16846250155))) (node (node (lf 10805715081) (lf 3391869) (lf 801730898994544676) (lf 10805715081)) (node (lf 92487031301390908245950482) (lf 9297969740255699828752) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 13758980237) (lf 9150548930943806783542) (lf 13758980237) (lf 13758980237)) (node (lf 16980582645) (lf 122609640030288) (lf 16980582645) (lf 16980582645))) (node (node (lf 88520954912905) (lf 107212853018652) (lf 9002857875967457067046) (lf 88520954912905)) (node (lf 93696104730989123407855638) (lf 8264979098121896673304) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 9298167939321234718810) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067245757) (lf 765686710691774472) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 7305739392490930634764) (lf 4630618117)) (node (lf 8191210140627507527822) (lf 927848737836482614) (lf 9002902921859335503928) (lf 8191210140627507527822)) (node (lf 35738221977629) (lf 100059853537320) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892515) (lf 122605479329812) (lf 1892515) (lf 1892515))) (node (node (lf 1946296333) (lf 3293521) (lf 6936804515414115024916) (lf 1946296333)) (node (lf 1400875) (lf 1080981571400237142) (lf 1400875) (lf 1400875)) (node (lf 5436399625) (lf 7527109350565335220276) (lf 5436399625) (lf 5436399625)) (node (lf 16175194343) (lf 860290895269298232) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 734172510832263184) (lf 7748479277853414228004) (lf 1220629)) (node (lf 64325255864371) (lf 8043699229632225706000) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412365) (lf 1008918473160097856) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130743) (lf 134148203995224) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107389979) (lf 1008895937198424092) (lf 9002839863767970807850) (lf 6107389979)) (node (lf 35737953558581) (lf 8265069170114444247064) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288921) (lf 1004403881100640264) (lf 6510288921) (lf 6510288921)) (node (lf 115457138689183988937637950) (lf 7453331357280361742344) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2617319431) (lf 3522861) (lf 882782498147827724) (lf 2617319431)) (node (lf 15100813457) (lf 963872585778118714) (lf 7748524327043827548220) (lf 15100813457)) (node (lf 138551150198940) (lf 136347495432232) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876133) (lf 882795693293994020) (lf 1876133) (lf 1876133))) (node (node (lf 918820095354028164) (lf 3318163) (lf 891794097328144404) (lf 918820095354028164)) (node (lf 7315218469) (lf 1135039060579942512) (lf 7315218469) (lf 7315218469)) (node (lf 99739700883462732043010058) (lf 8265060178308352278580) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1990771) (lf 105015977639996) (lf 1990771) (lf 1990771))) (node (node (lf 12147990677) (lf 1008913528579162128) (lf 9002902910864219226148) (lf 12147990677)) (node (lf 64324987297813) (lf 9298167898639304491024) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223377) (lf 8043708269816829296716) (lf 6510223377) (lf 6510223377)) (node (lf 16712130745) (lf 630578720528236552) (lf 16712130745) (lf 16712130745))) (node (node (lf 85835946946058649289785356) (lf 10939269160) (lf 9002956957358282653738) (lf 85835946946058649289785356)) (node (lf 35737953443865) (lf 6715425576528734748700) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956382669815962) (lf 122604674023432) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 74774039101448) (lf 2105473) (lf 2105473)))) (node (node (node (lf 22541666230281) (lf 3211577) (lf 76973062357004) (lf 22541666230281)) (node (lf 55528894308389) (lf 119859854393408) (lf 909834884116725828) (lf 55528894308389)) (node (lf 1597507) (lf 1117012562409111592) (lf 1597507) (lf 1597507)) (node (lf 16712081639) (lf 860280998456541222) (lf 16712081639) (lf 16712081639))) (node (node (lf 11745222791) (lf 3506545) (lf 747687705345048612) (lf 11745222791)) (node (lf 16040452267) (lf 810727101253877776) (lf 16040452267) (lf 16040452267)) (node (lf 1679437) (lf 9150593965840568942644) (lf 1679437) (lf 1679437)) (node (lf 9224480056519836713138) (lf 107759388057668) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642887) (lf 918823944382414872) (lf 765703201487142950) (lf 14429642887)) (node (lf 134702591025317) (lf 7527055291976643887128) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728709) (lf 8265105228598277226574) (lf 1728709) (lf 1728709)) (node (lf 16846315707) (lf 738665111048454152) (lf 16846315707) (lf 16846315707))) (node (node (lf 12684894365) (lf 837765199141748782) (lf 7748515314347014651954) (lf 12684894365)) (node (lf 32439015923739) (lf 1008892084880932892) (lf 32439015923739) (lf 32439015923739)) (node (lf 2072781) (lf 1004410478438940684) (lf 2072781) (lf 2072781)) (node (lf 1157563659344281824) (lf 6272631652368769122316) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1597575) (lf 3375385) (lf 7453250294686092181516) (lf 1597575)) (node (lf 1319055) (lf 927840490224205876) (lf 846777892263657528) (lf 1319055)) (node (lf 1548349) (lf 1008901980485435432) (lf 1548349) (lf 1548349)) (node (lf 140752589668512) (lf 1004403881905946644) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 10403029131) (lf 3490121) (lf 7305676346494193844244) (lf 10403029131)) (node (lf 127005875364007) (lf 1135019269370642508) (lf 7248478288) (lf 127005875364007)) (node (lf 47834057990151) (lf 9150593962542034059310) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930637) (lf 1004403883919212594) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5570207763) (lf 3539325) (lf 9002812838871671652388) (lf 5570207763)) (node (lf 133602945179827) (lf 8264961079325340647440) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523139655) (lf 1008908577555349562) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712114357) (lf 14966161488) (lf 16712114357) (lf 16712114357))) (node (node (lf 6789122479188201341064) (lf 878301993364799516) (lf 91266713518118) (lf 6789122479188201341064)) (node (lf 135802102669491) (lf 1008889885857677336) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951430) (lf 107764958093380) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549821) (lf 7305712368694143107080) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 828739304498331660) (lf 9463472261)) (node (lf 4362346525) (lf 981891933365026870) (lf 1098979471933440056) (lf 4362346525)) (node (lf 68723839311901) (lf 1116992771199516712) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 1099000914557960212) (lf 1990851) (lf 1990851))) (node (node (lf 5167620109) (lf 3293523) (lf 828743702544842772) (lf 5167620109)) (node (lf 3959775243) (lf 1008926174237950042) (lf 3959775243) (lf 3959775243)) (node (lf 5973254153) (lf 9150422829054728552500) (lf 5973254153) (lf 5973254153)) (node (lf 16040943791) (lf 1004411580903374904) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182836931262867980292) (lf 878301992559493136) (lf 7305793448880598712356) (lf 10182836931262867980292)) (node (lf 29140480991253) (lf 8043708236831480463376) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965263) (lf 1008919572671742016) (lf 7583965263) (lf 7583965263)) (node (lf 16577781943) (lf 134155384815724) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698127515) (lf 1116982328255512604) (lf 846770195682263082) (lf 14698127515)) (node (lf 35737953558569) (lf 9298122867041077215256) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626072694859) (lf 1004406080123928584) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105567) (lf 9002857859474782650376) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 9002893890470824935436) (lf 10134560903)) (node (lf 319523) (lf 1008913531397734458) (lf 909830486070214716) (lf 319523)) (node (lf 532543) (lf 1008918473160097832) (lf 532543) (lf 532543)) (node (lf 7449927719) (lf 1004413778584485924) (lf 7449927719) (lf 7449927719))) (node (node (lf 3154255887) (lf 3473761) (lf 81371108868116) (lf 3154255887)) (node (lf 4093943821) (lf 6641512492847125954576) (lf 4093943821) (lf 4093943821)) (node (lf 120410416455883) (lf 7896134304032744914996) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986896979) (lf 1098983325056270396) (lf 7986896979) (lf 7986896979))) (node (node (lf 3691192343) (lf 734172511369134104) (lf 909817291930681380) (lf 3691192343)) (node (lf 101716973740181) (lf 8264843990133075312664) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 8043744298613848326220) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 6272559592575707807752) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10478020865789331144716) (lf 113262784528424) (lf 7305739413381651562546) (lf 10478020865789331144716)) (node (lf 94298575369917379513745432) (lf 8264952078723155656732) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1794253) (lf 1099000913752653832) (lf 1794253) (lf 1794253)) (node (lf 8658067521) (lf 1098953083654438920) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 79790579942186610048679940) (lf 3473723) (lf 76973062422540) (lf 79790579942186610048679940)) (node (lf 125355399856260) (lf 131952334995520) (lf 1098986069003206724) (lf 125355399856260)) (node (lf 680003) (lf 1117024657037197352) (lf 680003) (lf 680003)) (node (lf 16108011748) (lf 882810541465698342) (lf 16108011748) (lf 16108011748))) (node (node (lf 1187857) (lf 3309941) (lf 6936741473815424745508) (lf 1187857)) (node (lf 8781505959233624260750) (lf 927820693310341136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551710789) (lf 837769590544482358) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727597867061) (lf 108858027147334) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 31338296188949) (lf 963877532842246168) (lf 801731999043043366) (lf 31338296188949)) (node (lf 134702322458773) (lf 7896017195049270280216) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443400341) (lf 9150593980134220103758) (lf 16443400341) (lf 16443400341)) (node (lf 9298289549712696230074) (lf 6936723444023752441864) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12684861581) (lf 918841538044854318) (lf 7453376416366379712562) (lf 12684861581)) (node (lf 94905178124557991190806554) (lf 7896125283639350624284) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1135030266031079580) (lf 76972189941772) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 3293443) (lf 7231862344203410636812) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335443) (lf 3375389) (lf 6789203536828359393292) (lf 1335443)) (node (lf 1269903) (lf 1008913530995081268) (lf 882806687403638840) (lf 1269903)) (node (lf 68723839311931) (lf 918833285130780712) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 1004410478975811604) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3457357) (lf 6936777493816350752788) (lf 13624270987)) (node (lf 1035927981061849222) (lf 1008919579315667022) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 963883583311200390) (lf 7600878312461798129716) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8389501005) (lf 1004410480989077554) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013707411) (lf 3441023) (lf 828752496758816804) (lf 12013707411)) (node (lf 8929061901273753084066) (lf 9297996761853464100880) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 131405532717255) (lf 8265105217603160948794) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 115461539430482) (lf 2023543) (lf 2023543))) (node (node (lf 828750302635278472) (lf 107212853215260) (lf 6789203553321033809962) (lf 828750302635278472)) (node (lf 100617327796375) (lf 7600977376260437671960) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 666607518017028104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 6936804508817045258248) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 7453331359479384997900) (lf 10000375941)) (node (lf 6509830169) (lf 1116999922186387510) (lf 7305793462074738245692) (lf 6509830169)) (node (lf 8389107741) (lf 1008908577555300392) (lf 8389107741) (lf 8389107741)) (node (lf 7852630117) (lf 1004396186398179364) (lf 7852630117) (lf 7852630117))) (node (node (lf 86321394720901) (lf 3473751) (lf 846758099175309332) (lf 86321394720901)) (node (lf 129205167022219) (lf 1080987066810892384) (lf 129205167022219) (lf 129205167022219)) (node (lf 1477229061658427400) (lf 963869282075672628) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 1974385) (lf 101162318291000) (lf 1974385) (lf 1974385))) (node (node (lf 10268876947) (lf 918823943845543952) (lf 882795692824231972) (lf 10268876947)) (node (lf 33538930286613) (lf 9298086833846011674640) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843434513) (lf 1008923970718318656) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528305946681) (lf 6272523563778688778248) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111115) (lf 95668450738216) (lf 882798992701292586) (lf 14698111115)) (node (lf 66524279136297) (lf 9298167903037351002136) (lf 66524279136297) (lf 66524279136297)) (node (lf 14698569931) (lf 891787499385962504) (lf 14698569931) (lf 14698569931)) (node (lf 2056415) (lf 882780299661443080) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355835527) (lf 3277107) (lf 891789699281633292) (lf 13355835527)) (node (lf 1368227) (lf 1135014320964337722) (lf 103361341489212) (lf 1368227)) (node (lf 1564859) (lf 1008919572671741992) (lf 1564859) (lf 1564859)) (node (lf 2023655) (lf 1004418176631062564) (lf 2023655) (lf 2023655))) (node (node (lf 5301723143) (lf 3162467) (lf 6272640672762163413028) (lf 5301723143)) (node (lf 1351112876378849292) (lf 6641530507245635469328) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 129207314800843) (lf 9150512901047276126260) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 1004413780731969604) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838921751) (lf 810737553325326360) (lf 1098968476817162276) (lf 5838921751)) (node (lf 134702859460787) (lf 83567179005976) (lf 134702859460787) (lf 134702859460787)) (node (lf 12470404365078690807826) (lf 8265123241897275113548) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255332411) (lf 666607517547266056) (lf 8255332411) (lf 8255332411))) (node (node (lf 103914386186381) (lf 123156241842216) (lf 828760195219259442) (lf 103914386186381)) (node (lf 136901614280857) (lf 7600878299267658596380) (lf 136901614280857) (lf 136901614280857)) (node (lf 14698520733) (lf 860278797688422412) (lf 14698520733) (lf 14698520733)) (node (lf 8657969249) (lf 7231790286609372577804) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 684626317392527492) (lf 3408193) (lf 6567779561946705330196) (lf 684626317392527492)) (node (lf 30239724216359) (lf 138549404860480) (lf 909835983628353606) (lf 30239724216359)) (node (lf 1728707) (lf 6862999539014284247086) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 1098983323579875366) (lf 1925227) (lf 1925227))) (node (node (lf 10035389081661512728588) (lf 3424633) (lf 7748398213060121411620) (lf 10035389081661512728588)) (node (lf 16107552912) (lf 6715398548333900709904) (lf 16107552912) (lf 16107552912)) (node (lf 44535388872717) (lf 963870381587300406) (lf 44535388872717) (lf 44535388872717)) (node (lf 13724936103172250566708) (lf 122608834773062) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 48932092846089) (lf 1008913529116033048) (lf 828753596807315494) (lf 48932092846089)) (node (lf 9002839869819446395028) (lf 9297969744653746339864) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443285653) (lf 8855419057754612645974) (lf 16443285653) (lf 16443285653)) (node (lf 68727329366077) (lf 6567806576947399835656) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270351) (lf 1008901984982138926) (lf 945853783786258482) (lf 270351)) (node (lf 103916399583387) (lf 9150503880653881835548) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 76972190007308) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 7748371178268217606156) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p33027 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ed637d93b3911e23da9d8c5e319dd4ebe176809d05894eb640988f6a757019433684a4a753098c3b58765064903ae07780eb00454e9e007862504ed4e96316801726594e8e230872f02ca0e9a9d0c5fb0fc618429cfc25d0cc64afc003829ea73b08dc20e939b834a074a0dfc1bf01c608ba9ccc23911ba074c414c88910514dfe122937ea72f092c0cb53958ed6103a9c9c2bd081d18562fd8614a723198c33c46af8d5e1ab431d538f88c205941d1538d91aa23fe48088fea7174e2c9c68b5f07762d729c6c3d3078230ba9c5c3d5077e0f445c05389807201f29c3c2eb05854e1617986cb05f94d463299350986f0c3c42d888a971330dc5c4537188fe11e42c04be9a6e22fc420d8be8a707181c95693770e6a16729c0cd41083a34829bac7e725ea4dd431d537f8bf61f8c3089317254d4df623e86910c754dee01f92d08823117c2084c37a6f60f3c1dc8c36a6f7313c1de8d0297132e245b583b717354de61928023057606f4209537780b20a7a9bac66b0cce1f32187c25b061d4dce1238196a6e3109c2198d18a6df1dac20852f58fce4bd23ffc8cf0ffd4db6125819ea6d70ea40b2816d01054da612f866305354d9e06b82e88827117c209536588be1dac20953638d22029416353618fa21bdc3c252318d761adc31d46178fda185a7eed23102fe05ec7ee5231a06a05e47f450959f0242540bd91aa995348c49b0936319360f4c654536387720f046625361a4622df45b883bb16e54d7e0b3859aa6bb00bc242535b842608740cc44858c821212447c8cf111d4d66109821d033d09e6329804904f1204e4678812a6af1b3436587cc84e70104139535587aa1bea9a9c891102b21ec40a5351809209da9a7c6290c561dda956c66d25594d36487891111d111ae3ea8457048a10d4235534b8fae11a28bdc5fb0fbe154c309437784ba0ddc8bd53498daa045409a830f268f216c406534581a21f943e653438e9e1d543e6534182f604d242dc90910b54cfe34c869b1ad545ee0228278a28703a408850e7a2860a9c15290e6a28745ec151911a83430684323864324f906868a0863f228506760ce821503414cf6095856c871f116c1c7531188ae4c4299dc47b00be03cc252429d84be0194179829ca67349cc281906ca66f026c273533590fa214648d8850a6670864115811083a317ec30981d12663234c410c91110414cbe0b3819e81a31d9c3b2863a819b033400480d0a65b097c14e532b813613a2956c25f255949ae9949275264249aa994d32909f213dc8375329a51a140c831532785464572992c20701fd4c8e0d385bca64313ec27b904e8a4f18240798526a63f026c275531d9f7a3f3c2818f4ca6371a3431d53198bf609149888613262f221446cc8db11b14c563279313808209da988c24508d94c3e01f811b00454c063b181af07e54bf622f877325eb1ab43e652f38c0a117c3ba87cca5e3011c24652ed8dda04ac19052eb8676045409b52c5879e0ef467d47f98c9e448491c87f905b2485497a92f1206a189c31286211d763af416792eb258a4c048d5917f058a0ffc15182ed1f4a00dc97c92fd021608bc959807c8ff31934911923925e620e43fc888f0c9a488c3278471224200d497652f58c9a488c3279121006a0954325923b247218f4313862104e20b3c97592f4a58b189c31082cf25d64b148d5530d8ed61f32985c1f7019d4c063138621059e4c02984c2db20694c1e01b810b01954c162388484a607091c0cd5301858e46aa97fc0c703b6079411752fd80ae015400392f925f70ffc11748e591f6239297cc1eb0212031a97ac2d906724bd48d552f78efe1bf297ac2c7242a0fe48ee52f389fa48ca978c2db22414bbe39c8171074d4bb631e8484a5d70b3c16d91ab013240d2974c18f031208ba973c64500661212972c117026d4b8e39c81710b354b8611c82110c2220ac48d88d0a5bf11dc36981170ac54b7641b881191ce204296dc74d0ea21f3296cc04309194b5e0ac8721030a4b563a4881b9036236c48252d38c9e09d2968c099018d021e12e82611ec90216043800701094b3e3018616a59711f496552cd8cc60e64030829ea5971a4405284e8a5931dcc20752c781324b1617582c4823b054c00c811b021a031a08dc11d023608ba293c6bd0a4d48761318365243920fe30485268ffb1ff441f489992122262961c65104f5227e476889e916b059c11747f58fea22d242fc7f510bd4b0612e836d04e54afe3278276a57b0974139427784ba09da41ec909107909ee12e827aa577040c95cc8d7100f23b440352b782d605bc01152b582da05a401152b382c6058401152b181ae0402957c69f01661422956c065053d4aae30284d70a4d4aa6438891b12194a9e22b846aa54b0d5c08f8320876b0ed41e383af078630da1dac3b51a060ec462743b5876a0f2c6175231a4624a941e683b517014a969188d0307662e6a918c3c7075e0f145c4521d823e1b8c19051e1975235a42d28d5aa3a7091c0b2819ea20b06cc0db84eaa093412491885032439412627d84f924490ca6194910523a540868108ff506724122882d1e1226a0cac8f44329a20a0d04194833d222d47861978345220d474e8e99105a3c20cd41a59104a3c3449419891e0a3a744648e9833924314a8e2a685371aa14a862a085450a5a2ce294fc24508d1) (ReplayFast.packedGroup 6 0x16f2a14c829122d406616d9018a84f06bc3b183f4a84b406c16d91d0a7a34f4407f54238a82334aa10c1af0b79507e29a8cdea83b085c1128198a83705941d454198cc6016499654178faa1a7c9e3d3c70c254c9699281d4a82b07ec1fa54138cc64cb2a08d3f7254d503e0ac8184a81b1f5c953540b80e60402a04c66d0945501e10f8110a80b1d6c2de5403912e2452a00c20727eb0b341fa46c98fa64fd48bd46c38d921e7c36153ff846e4fea9fec24527dd4fd646988d711ea23ac9fa53fb8fc24a9a9fac7870f4a1b12673c24f259d2df65be8ce727ea17d466953f985620b9a9fbc80911094fd65be8ce7198a105c2f693f519dd0b7e12287e3254e21fc42582df05c214049f753f5848a15049f753f38fc64a9a9f8c03b04f54cc699881d499cf2df42f78bd919ce33bc11c841719a6150466293ef8fc64a9c9f6d3170c254fae4038100a55703a495553e98c9619e29f3c8eb0d8d4f960d281d4a7bf1f8c9ef53e38136033a9f0c1d52662184a9eec88711e1339e2f28b7d88a633d420b8b7d048e33143eb844b08be06d49ee8cef048a11ac9bf88850b4223646738613028e181c0b3854f033208bc0838b0c985720c40404b7d96fa33d4615841727ba33bc3ea823f0b5e184446e8887198a4f7e1e78888a7bb179c22953db8c264f6646c88eea7af1aac17453d58cc64dda9e9c64d0cc219e29e8c80710494f3e3fa888ca79b1d6c2dd53cb807601140ce53c9844a067a9e3c787278b23d446953c3a2f64ae408053bd849a4b3a9bac6b125564dd441f53b7808a4af295dc2430a9202cc95d86129063015402b822e8fef1fdc41853938422238a405c0ff0d8a202c478538b8d6214a29c3c037018e4e0e008807ca6f3091c9de537599d6130c9b5c75b12014d9e06c8100a6bb00ec95e534b8faa18429a4c87107e54d0615783f4a64704ac3768322a64323d43c553198f0a18fc3c352ff84be4dd297cc26326f1047601f811ca5eb00fc97f52e18bf64b82975c25f276d4b5e230936aa58f096c9a441d18472074294fc5ab25ad2e2612f93829243009c9a0491f88ae4c620dfc605037d247623193929237140c9ae49198ece4bd2488c25f270d243e22e936692174e2c5c4490988ae4d2a242c471090924062fe932291f713cc99048ed806e4be246dc03325d5233e13092c688db115c23642e788ba0b9a26ac47509a9232e12092b08c2717ec309439188b60e42148c25705210a3e12b828e8527095c14942e988ba0ba2172c45d05c9134623a84d0871b116c1c6427184aa09c2188c25b0621222622b929e88d3115c234446788ae119a232c45708c9158623b85608abb11dc2ae455f88ee157a2dcc5fd0b7116f62fe85bc8a37180428d482d911220b2443c889110d213e444884e90932224424481d91122072405c8891015084646d8210904f236c41348a991b622a244bc8db1195202646d880890f7236c44b400590f6001241dc87b1075218e43d88628fef233c3fb48af919e22ba45bc8cf116d23ae47688ea914f23b4453485791da215a426c8ed10992116476884490cb240443248bd920222f244ac901112923d6488890e918f2444463489d92222272439c91110e5212e488884a91bf246c46f47fb92361fea462c91b118922ee48d88ba9143246c4504871923621c2433c91b10cd239e47388f4913723ec44d486f921621ba30ec9090c391fc648487f09163242445847af923a1eba471c9210f5d238648f87ae91bf24643d7461d91be1872419c8e30c3920c6470861c842320c4108482f905e0842416c833042120ae41682108ff720ac10840058ff600123fbc7f700091fce3f980048fe31fc400243f788b20fda1f9c45907e50fd622c83f48b7717f42dd458d8bfe16322c7c5ff0b1d146630085188a3b180428e52a38a864a8a267c475099d134e23a84d2899b11d4266456388ee158a308c5fb0c2118362fd860c8c1f17ec30753af84c24eba9d0c24527414e5622f93948c2f180c30b537784be4dda9afc60726bd4df6130937ca6df117c9b7427384ba09ca8bdc24322f54c463f19310a66f11f499b533d8dda4cf298fc47d263d4b9e23892e6a603116498052d384ba4b4a995c47d26554bc623c92f0a5b311e496c52c988be4b22960c04525810bde23182f684eb097413a452b8c1214aa160c26105810b1613082c485870984161448d88f21232276c47d09d9139e23e84e689cb11f427252a584c64a92292c6090a49148e30485228a53182429443a588c20e921d4c46107510eae23083aa882b117c20a440f88be103a206c45f08190a7e12f829e8537097c14d42c784c20b1a18ec26306390c8613183208adb11fc2b6429984be0a62251c47b0945167e303859e8b3b181c2ce459b8c0e166a1d1c46107450e9e23083a6864b098c192431f84c60c7a191c26306450b2613082c8894b11ec25244a188f6128224ec47b0939127e23d849e89d311f427444eb88fa13aa2cbc6070b2d16663038598a5571ac495545cf8c0a173a882c47d22094eae23d93aaa7470f749d1536384c24d8a1bbc65106ed09e612e8278a5c7181c97152ed84c64bb2977c46125dd4b3612f92cca783192c38e53bf91aa20664808818a77b051c0cc429d8cda0a729ddc6991f4d4ee6315871c9087240442153b782ce4e0c0cc48c191b62302435c90110d5)) (q (ReplayFast.packedGroup 6 0x4bc113821908c205ec0cc8b5d04de2dc2a79c63d27e238e43218e7ca9e338e413c8e76a9df53cca7a8e3929f253c432394eea9e31184a7c83e129f6064c70694fd29ea38e4018817529e61cf4a788135102623dca7f8e712a0239fca81c6d50df55406a7c875329e553fe22f8461063e1b3c37186fb1cfd53f622f84610226045418e8e70a9f71184a7c83e129ea38e4113845f0432066473e82d91cea051c22454f9a9e61ee43e387570afa53c473994f7044e08640cd54f7a9ee0edc1de8b72a9ef2d6c1dc8c1ca9eb4edca7a846107c2089c10c864f27e20662a7ad4f1276e383411382191ce6193c13d803b1b4e065c0bc8b5b076e2dcaa79d4f108c22c341f18e7307760efc60e54f1a9da39c4a798e3929e239fc19d832f1c1a4b0473954f3a9da39c4230832b067239cc73f875307c553c6a768e71044e086423083770ca2383413d832d007639cc0cc83e0a58700ec96154ed88be1184a7654ef8ea639faa76c31f063a508c31186e30016383413d8e7f069e38e2a75c3df29d305340cd54e788622422a72c4590eba237aa15c7e1048250aa373c6eb0dcd538e3ae8786a46f42cc91b834f223d5386058823503a91d0639085a70e81537e10e85cea8df0384a3754dd82ce0662a66c8d9112e184c0fd85bc917f027c04a85128f3f036445f88bb114e234428e879f2999536e3f2870f0ead4ec63ea93b0a9b31fac3ab54d781c6039401141b1836606c4a6ac07b00f2008a9fbd3f708d9534e0d2875d07e5534639b83aaa99f1fac9675481848614f4a4054cd8486153c30a54cb8e4e057c1c854c9887e0ac4a2d54c790d621d2a62c6f10701530e5b6869916d153060928022a97f4ad40118315074d4c3e04c8261261d42de7d3817b216d30162a6853518094cc69988610a67f4cfc6c9869f1acd528647e81a508561d74a504bb3a97a2ef42d38bb2a97b16a42d98d84976b16bc5da54bb82e2167a9dfc23f277d4dd63ad9374976b16b42d08bb4a97318a416354b7836207e2094c5b123c104960948125045d52d60a781f89a471d743ad8d22a96706d422081f8a96308f421887d7078a11a2a2ac7d70eb65152a57c45f036a08baa3dc07128f552b635e80f30a5133d60af8cf4a957106c1589426a9530c9ca118328a94f0fd4a5392a6a7e70914158841b0ec606bc9f983f5294f21cc43f54a5a66a0b9a9b2c44526c9528e12293f2a94321c41fa54218ec65082a4fcb3d169a14e46bb4b3d8a9e14d459e5463836a4dba33ec2350fa602c4a31467b8cf6187c33e5325846a20244139324a93b517495c80fe827f04fc0a58022a93700dc06354998aca166aa49c0710309524634782c6a8db04c411981d2a8c31d6c3c34ceb99d6074aa23c8a711ad4c061829300a847047c18e541f90e24c029e3c1710b394f160b3859ca76318449e28784a6eb1f549e34cf58e4e0e3a679c01302a5202e057880a914b511c45248ab905a22aa0ddc1bb045d33bea1481d499d7209c43c46c98d32154c3644cd3807e031a662c56525c52c365868cc519e6334a662cb0d198a334e2f98cf4998b3314586937519a61f5c34f93b119de0914a2a875b0bb633aa9d8c5e716194dd62f88b0c99e710d46624cdf88be51b265bc0391062008a5bec80701f12c365868b7d29212f66219948696fb4ec4a1185ef161b2f64662823716fa33d421b87d7281a2214413937519a6507c67994930152521ca3081a3034e32dc675877508262c342e88cee961b026458693b10a5e337c17c81050d620b14348883ea92f19a4251549397b2331421b9492a92b093c30b549396fa1a7ca4a541fa6ea334c5ec8cc5046e33d43eb84372762151c34b8cef28aa1d6ca4b537597b2331411b8cf5281a221444b8b0d2762178c677949319e6507c0749374a92715349d84b0da9322c349d8949319a61524a4854938bd2524c677549999ea2c34a498cef17b2331411b940d110a209c21b85e319a602c40ea81a7292f17446755495816e411aa49c54f2763524c9d88cf5292a179c6775495998a519e1229466a92717cc9d853ef82ca066a9d8d3b117b24fbca48c5e519dd4fbe11c93ef1989523e3288274a7632f6467a93b119a633d45be843f0d3e496a9d8cbd9291e08e49d8548f97b2523ca2e93b0a91f2374443940d1989523616791b2a91750ac1039486a913231c4695487a54e52160ea9483904e2212a40c0d901fd518e34b9462a7df10cc9f7547f8c9e19e2a2cc1a528b151f60d881b3004551662159458a8f7055c0c25479845e0e7c17b5477918e228a9b2c1b526c951d6123814726b607e2a26c7d7086a5132a39c7310f9951c6262946f8d56146aa36c76f08221b9e37387cca8d71aac1735469808a09eaa33c43527dd519644288d90c29518e06b86a7101551860d2841d03a9503621b940ca8bf035c07f545d8faa184aa1cc4372871516e0d294598eba0fd245ac6071169515e3eb9455a54e514e3c3945191ea21faa27c8970b75513612080b32855512e0a1813b0045512615883f4a88f22f42c75445848601c42d793bf8c2a4efc0c2544390762242a20d2b90c2950fe4288800a87b1d8c26285bca8774ad41d45439846e50c2a1bc7750b9d50d62d0943389221c9c0af858ea863154c9f7542f82ca0e9aa16c03f019150ae95393f701fd500e34b87d3034e1d6c26287872806) (ReplayFast.packedGroup 6 0xc3c18888db026a1bf437d838707160fbc11985b30fa207543a488ff104537ee19c83371c650a26324803508e2095c13f828923c1320608c86db0ac50a2e0cb825708be118c145467f832e095c22f8463061a1074640828b85160a2441987f10cfe02241644df585b2380a6edc2cb04de3a0a6e4c46304e236a66d482fa9b3b221c4834c1b87da31fc60d8c989b2f31fc60dc27f18352f3e2878e7490c70c44431883290371f742364113822639323ffc45f08c2326464d841d179d044e72c84b31cc101de03b87ff1b2e376c6ce81131cd60d7c724826f1c7a0b4c733411380ee365c73380771ce2365c72e86d30ffe376c6ce83271c9a372440d8e0908be1184192800b022600646fd86fd0ef2369c6fa4dfb806623dc409888f026e4b9c0e284ef019d372673386311e3238f46e48e411bf537263188f191c7a37246fdce0906ba0b4c7244dc98c6239c472e86d3064e372447b86fd0ef237ea6e4c6d31b9137ee22f877f1beb39bc7244d9d9ce2117c230831d28460c7c08986e31b3a374e22f81f7089137264478dc909de4b9a6e4c8b7111e158c97385b509ee4c7c72a4d9d9cd639747268e091c9237246ce8e669b931f043dc87989b2f117c2308d9729e13676019845f069a1dfc6d38cb9198e23dc20e95049b2f36741ad8dc91b721ffc7388d971ba64c546ec4dd3864e374c98a8de91b4e23dc44792e709fa37d26e9d3151bf536766ce845f08c21b8c1b1831e9b934c547014db988be11841b094228fff01dc3ff86451c9a365e98a8dea8fff01dc3ff8d971cd6367698a8e049b2f190422f84610dc60c7c1b18e668fff0c0c7268e9d06c63bc203bc0770c92190c776407780ee53f2368c00b0032032a367c011019505de0058019019101de6cb86cf00ee36746ec4077832e36e415080f71b2e00d41a18271107220dc40987ff11ce01dc7598177032e00d407b82a1068609c441c87ff00ee223c409930509de0d0c01a810b1ce2117c2308dc91ba6045c3718137064a07140058019019d05de738845f08c2042c6e481170da64b9409a86fb0dfa05dc1e083d30da210ac67b46d18606117c23083c107a633dc0d281d5103e21c41f994d30da21bf2759c197006a0a841a182711072204c7388dfb022e3a2609a817d1bf936e66cb86cf1b72387675c84b31d7536e67388db90b0136760858d9d096a388a6dcc45f08c21b8c1ac831e9b5309bc0cb82a3021636a26cbc6cf1ce20c0c0cb8d971bd63b9470e80311d1253f47598ec525ee09c41518db8a5ef1b4c08b8477032e095c22a8835107220dc458881311ce15842b192e5026a1bec37e85ab0e4205643ad81a704661f443a4929f120a013c44b82110fe202442de4ec581ee00c46f58ec5032d3ace07b83031d1200c40cb8e9d1de20d647598ec5854209c441c87ff00ee36e60858db880ef013c0bc80769d130c9c1a78e9c9b4f1b4c97b46cf88be118440d94230c620d743678deb1d8a3c641658e888d9f118422f942306ae0c9c0cb8463006a1b3c47c883b04e20a84a888da71bcd1b3e40d86230c561b3c39e8678a43b188c31586789e33117c23195088d9f118490e845f28460c9c40d86cf0df63cb42598f18aa23065c15082a31b593cce74a82cf1e65374643588049b5336a41678dd0aa1f3a241678eecaa1b1afc17e4df39bc239f46f9550b83e2033a720c115022e39047388e5ca9fb118c17d481b88be118408f83248303206c0c054f7a9ee306274ec45f08c23bc4a7e8e9caa1302641644e7d88be118c460c691014a0b222c1c8c111c504a62c18d5902522e820cbce7d032d541e003848caa0b204c09b55018d0e13428f0c7f1106a09c22c1c58323c2168c2d58ba49cff180407082109cfb118423193689cf700440644e77a906074a73ac5bf263d39ce02d84a29cdf07dc2274e3983ee117c3cb844e9bbf07146ef4197832e38e47398e6f059e39f2739c1971c7209bc73d4e7188be1184376c12b0dda0c92706c03d0919377e3bc844e832f4c540cb4da782160bea137c45f08c653d20cbd5011bbe09bc73a83731c1a00ac1ba8e7f06b639c4a828e73064e089c10c9351257e39dc01d86451b4e065c9aa817916bd54066ef826f1cea0dcc706802b06ea39fc1ad8e712a0a39cc193950104de0dd473f86452a0d39d66ef8e7505ba39f2a82c26f06ce0dbc1aa836d1cea39fc7388e0d262a377ca829507a6a239daa82c1cd08e2236c408888d123639f2a80c6d5022a5404187886110b6204c479813507a61beaa80c3bb077253fa9aac6d5022a5404187886110b6204c4799355026954061de83bf29ff04d49d686faa9fb1b8c18f54fb883a32e2a7ccbd317a2107c5ed54f581320b0296ec031026a4b7413854f38cc2128aa76c6db0232158263ec17d026909be1378e7129da31f2a77c6fb11ce20da137c26f1c72117c230846318fa0cdc19583311c1a39cc73a83e1032611240f8933305f531f6230846329de31f422f8c9904de38e41588e6f0582026473dce7d05b6377a137d48f29e639c413c8e7704de53bc2308e7f276e3834a7e80331cf6326c36a830f10c2216c40988f3026a1bec0ba83d307c239caa79c45f08c253c618f831d0c46002c13d4e7ba9da0cec738426f84de39fc323864529e109be73d8e390c9209bc73b857f1c1939ee31e827484df53cc6d394ef1cf6))) (q (q (ReplayFast.packedGroup 6 0x934997491d8ee6247248dc471123522263f18888aa9f00ec95f554d81d24e2aaa5ca170a6a2872aa4ca650a5a2982aa3c41f086e2662aa2c26304c2112c2299543836a1052aa0c0430a1a4f8aa9fc5bf09d54f1e39c93c6aa7b197432f87cc9927198c649553b8c9a3832a23c64d25b14a86391838ea4cf184ca23851c9f8f18b431286729697018c24f4b3b967612d4257926696773f1c2538fbe96732cec59c85390aa235d259ccb3b167214dc5a54b3b8a9e153429a8b3a9aa319942504b3180be08ba596d2a1165a2cc429c8d50965b153c29a8b2caa7354e42a7854d0a822ccaa9cd5391696150c59855398aa215146b355378a7234da685c5391a1554d612480e5045d54cea998337069e4812a99d0d906724292868d53306720cdc8685533a1460d3c8fd55318dce0c8a4bbc60901d208ba4bac97512ee18ea569c237048208f45694ab195621694561552f992e035c5a6552d8d6a18eaa95c7bd107d2f6611c87e317b1247e3f1891eaa531a643e986c4aa4f028c2e384eaaa4b026416341bb849606fca6a86050375548e12480c3228554860d3951aaa3f08e40e9551d848614f4a2e551b84720752a8cc8dd2a2f221c98855158daa0c3aa89c34f0676390aa88c58529d91ea62dd87a90ff5543e371871caa1307c49bd55058ca20dd413a54f1868609c2a5ed4bd1c860d2474d54bd866e0ccc72554bb8032002c063548b8a62317aa43c65128113b9630386091dc951ae1c983e2a8b70164a03544183e2334aa04c03b04ed31f608b8c7ca5870dbc9615407806e042c04053e78ada16029c6c03102694e0601b8082a68f02641624df3a68e37cc5bc53478b4616c45bb533d87260c7a986c1190db6218a97bc6d30df54b96193827aa53f064c0a951e1823e054a799ce991ca53c662bd8e50975b145c2c28bac9de301141b992bc8c37186c37d4ee59c764eac72948ab848a1f8c23693172741156e28985f68a3722ac28d44978ab6125c3f84ed78a7a0364121944102013a0630386091d024eac7824ec5823e0c8a1b2c6e3023e0d9419148e191fe238275cc50f266d3ace3698e2325c93abe3fa87f29d574e343a4405180a21fc2754c3d5253d000627b868311661fd444d888d09a600042424e9d83ee1e6274cc6070c12378a74ac4f926093a2607b82fa9d0718c42b64287850e224273ac6050c1239ae052869109d9399e37183229cbb00440634e598a5e14ec5d34e55973e151c5d84e41a8a21e0a71cc3f9089538ce1fc84489c6304d4711d3ad0df93876070946a9c3338443094e1381c21aaca524e11a7b21b1a704d3e71105381612287e30eb610c4a738e03a8a21e126fdc5a70b5a31926fac73d0c06181c2d894bc9be716ac6724deb88fe4cf26f3c34f04e1378e02d849e9bc3152c05882350fa610dca454b8b886e10ac5c54ddf8b621d149c686109bb70194a044dd988864dba6e9c7e72619372608a86d5067604d49a383109b53084ca034d9b849e533a45bc813116e04d42d585609b2f014c1484cb98cee19e435893429957198c1c44c9385d64cb261bc87307e5306e1668f8e90674d0c33c47ff8cc212823fec631058d1c6645b88608cff0fe416344d188860b1a1f2c69109d50a26047868305110e2e1a68da7039a23dc40992e487130e4c14f428b8ffa20ca144c4fb09a10a1e40a813483971c643cc41c98e7252ea06dc02d00523d1a03bc11300ee377c14380db186e072c0e48331066e38620e4c1c91d9e12cc76541c98396192401a819708c2372441c8813051207241c3828b022a04d40ba8e1d0ea60f92145c19708be118c1378e1107da365a144c0350c92372441c8813106a20ec0e582891c5612cc711428988e2045409b81350e361c5c42d82270f8e118c2b8859b05123c7c36d8311061e0fb4215841d1d220a2c649428988be16cc2d493808393117c23081c881b70e046fd8c3701b6072e6ed8e9883931ffc64c8c9b0be6107c65540db8c9200d4238819708be1154231838b1c663b5c6cd81151b9220d441c883b1026223c09b9305038a072c0e487ff071219fc6568c7f086e0a2465c80db0bca20b465a88dd0a821f8c309467f838a1ffc1f6867f1d290e2e0cb845f08c2118c1c58e1904de306c708438b8daa192401a819708c204541c58dc9106a20e441b885b1026239c18781350df60e1c0ba873d07ca3aba1c5c1150daa192401a838b1b9130de6fa8de8871720d441c883710b6204c473831111b610ac37e42879bbe044c03b8287186e36a46f18dd9071638126d4cc3706fe374a61bc649006a38e40cb8de31bb2379c08a8337054209c441c88131d110a1e0898ddf00ee0a1c6f18dd9071637ac702438b866e045420b8649006a11c40cb845f08c61b54701838b04e20b3c6f08df3058213dc3418089260a0a1461b4287822601dc13782871c220b3c71842879bd637ec1378e131e66045436a84631b520a1a1c5c115106a20e441b885b1026239c46d81351c120e2a709ce83059e3aa26fdcdfb1c260d3c7554deb86d6117c230844b0e1e0f8a6efc113057337ac137950e856f0ae415b8284850f00c43238ddf04e10a1612b8285050e1fda71ec237290d377e22f8839106e204c47381371bbe1bf21c5c6d5061e0c4437e86fb070e0e2ca2d877d0b661d2447f88749c131b5408a8835107220dc42d881311ce) (ReplayFast.packedGroup 6 0x5a2c593568d83d60942b45c54716415a267d484ab244d4dce0a29372ad0f05141c156858e460eecad4558d8aa61524698407f806e01fa755c2431d5551163ee958c9d571f6c2a78eaa961f2c3c218843715bd2c3e576842f161d019e24d806681f71f6c038854f288a082c07d56838a6a2cfa9f3c5d727cd54dea9b8b24ad033dc4257914aacff003400d80c89cf7001c73d56639f9a598c91955fd8f7a1f0cafe567dac7e0eec4b2567b8fa23522b3cca7d077228fab3bc54d0a6e2ebab3acac30b5e2612b39c7dd08d159c65f78d1708563522b37c4f9219959b63718320acd703a429255a98fba56a2ad5c7dd2b5559a62b4859aaccf091411c823f16a55706ae08fd4accb17dc2b785cea5072cec7e6927309564a0ab31c17921a959869e38bb2abff006419146658cca12725dad5ff17492ece5da8bb2ac0f5844b03565f883210bc2188beaacbb2e5c1198beeacb75884b2d8ac4ac4316b4b10565b8b422acab10c5a7155934e669c96211a6e14c469756218a76151c69441cf846e10bcb109483039d521611b842f290a5882949c6972525596604b8095045d4bee3e587c92c86580497d4af795f214d457b565780be1282b2ac68b0589594e63985a118d15656ab49594aca30284117529da53a0d148b2564f83b6033ab26c0070022033ab25c47f2b69592653a8a630a5e299ab23d2a929c5591600884a0abf704c411987d10dee57eaa14c75b034e50a2970c1a725c1590e34582c2830306043a456418a621314946563f92da0f04514563d8e361e62b1dc27f299558e632e8676ac6f005425048a581c214d44525621846e10bc23447638c0250f43b19620a853074ca149360abf7055c39195faac6b0f1458652ff8f961ef43e487c30d5e4bfc13082632c5558ce1d383a502da4cb2b18c1bd058958aeb1583aaac5f159c2cd562d8ade4d7a986c25b261958ae10e8414ac5300fc0a95627836a11041898410ac4b097c13183a4ac471ef43da84470f31588646387ae99d7534c21581a519d5587e32e8672aa5b1ae4a96561d910221941a8561bac2218eab0cc00f003a033ab0bc36f0f311bbe3de87c30ace1c2c37756158ace584e2cd859702de1282b08c47f08f6165ab07c1e1019d58361dd9578ac1705941ee936cac13018c1d55607a56e16723a5c56726bd1d1e3a5879d0e8d58161268616ac0708e45715601813a0b126aac5410a6a3552affc5b31ad151dea1e947728e157f62e7821d0b3d22960af88a4a7631d6c0d387852852074a824c7d1086a08f4824843507a62422452c4910e4e22926efc7d10b6208fc9d887a31bbd4fb63f1823d27da52c2afdc1810e8957e61fc82c2abef1f6c30a55f586264bbaaf9c171075557c60af858ca7334e6430955ef8fb631daaf6d53322be421c19d910eabd7169463448a5914a14729d0c437274157a61898dd8abcf08741d555e586064a829f2c239084e4f92af1c7e327da2222af0c7210b1d577e3ef8614ab6f1f7c30650d1a1a256daaeec0352609573eae78fceabb714dc69b55d98e460f043a45321824e08ba824d32110fd40c68249037205a13dc81855d789ee1212aeac1710751574e01a8270aba3113c7da55cfa4ea12ac94240fb848616b430a92b901f5365e32d8d96ab9b085496755cba43e3e8c2559228ab9346e48e084ab1f15568e09395a2ab8f08dc21b8908ab8b231c43f55c3834e33bca3055c1ab8249a4258927aab8312ac25b9288ab7f14bc62c41d98a76311a0ebc3f906fd072e0eb81fb03b1061e3de87b50395060e0c381fd030556f61fc844eab7707dc22955b980c20a7a61acb69189a0ee461a55b7a29e421419d910aab33025cacc5157a282400c27c9156aae755cc8a084ff200556d62b48022ab6356c4ad9d5b3097212cc7b555b3a27612dc7b755b19ee2456c25a913e9a7334c46a2852f1a7156be032932cab5b34e429a8d44a8f71a6434d8c5ca5ab1c8c96a947aab5708f4ad4d5a708d156467b795912275569e6ce8748ab4b07040db8450ab470fec19155a190ca208aacfc5710b2d5676162959b8012004404153938e46055c9c94e5d800e397288ed11b223a3d9aaccc1df018d55f601f957cab2f12a48a35593ab26565c7b584a91ed9565e25884b7226d56560c6859caaff0914abf538380124e0aac9cf71227e12ac8a555918956451a449c8bb11254476255911cab1f0ffc163558d848a3aaaac5c7272b1312442c75587823e0c82ac2c1f70199560e08d8152ab0317bc2f980cca7434e8498b8888aaff1f8ca328888aafb07c40a98019018d55ee0a683829d5716b47558614aaf31c8c3a4557780b61ffa995c50f265523864708748aaeb55d489c84fb1fed55d628184f71ff555ce27e85011fed55c604c80caa52749f494984f920f555be12481f8aadb316434f8c78aad731442148c3aaad3016c250556798f210d462655658daa0454188556398a210fc5e15561822a5452aafc0110589557605082c4a61b11dc9865355868e4d5274ac0331d29369e1a68da6871718fc1c5479f8a721e7aa3dc23b28f519f62a5867ca88b153ca2252c786764b1aaadc2390c215566085949aa9e300c4a785557805e3a526e9c45f1ba539fe22e8e7ea8e30384a38543d835e50f2a18c2432861555621993fe81b700d406d54d38856534aa06c2372819554e11c945caaa3)) (q (ReplayFast.packedGroup 6 0x380ca58562f8d1a1392a53c88110fa21ac438969b071d51963ee8245262216b4a3253fb8ce219bc0684e13802213aa454c16507d10b9e20d82b10fc21a9c45482e703fe081ca5348a990a62144439887d07ea07ec9fd48599c3a51bc45488588273384ca514133849a533a001c139000604caaeac6610ced2f0620f8bc098772f0c628842b18752f9e5f396709a971f7c3ea8d4a9b4f18fc6d3438b80560e2aad7c7db2cf551e6398962e8e971cc43a554638e72575265cc66d2b5d111622294628a37180428d449788e6125a431c25b10c522de08b88b68f97182465c47c988c651e20ecc1d90f961ef43e487c32d824d5c33d55df8d7a1ac417e4d09adc23424aef8d329a130edc1e88d08abbf0efc67d4e119c22577a935cab111f749ac278c4f109fa23ea558d6d12dce2ac469956e787a20f545c956dfadbe5b9c27e850120595b9e8198503243d5b7e91a922509fe40dab66c2db21e95b163ed861095630f3c5d44aab8016004c04141d98f961ef43e481d90f864d5a4c2caab15622612555d6c512fa16ac55556c58b62168c4ba56b59aea5ad20ecd6cd03b1585e32e93e38c9a19da0ecc7b503b25b7c085961719ce17bc951cd5324df1b04b73906f059a4572809c50f27c523ee47d850120993fde7fb82db05aa43e27fbd013059e3fda7fac2ab108622026bacfef1ae913c627884f509fe49ba278d05509e241a27f7c2dd05a60b647f74d759ace3fd416790109acf0b6cb624d539ace4a8c6ba85351aa55bbe00680150105354602d8d50addb063411756eb98e631942d58b66adb741b494584f924e5359e9518d751acd5b662a18c709aeb4a8c2a0852d1ae956fe02c86668527014c149548bab7e5b6c2a3948aa64f4c9cb6c5019a0325b72b74c24b0331076636581d8977b0f445de56e78d82472ab6bd6d7076e0f4468956c7847e4f6ab56d6ad2c7d58f68c58fb3054644c29edc7df27b61b12af5d5eb16d6168c5b255eb8b6257aa0ecc1d90cba45fe3278676a03343d416a8ff283b30764b60867a83b345fc0ec96df2d864c9c25c86c18d820b3c80c46c19ffa0b5487e423185ae40720ecd17f0f7a1ed4b6382fd2dbe1af407381110462093cb1e873d0e221e641a983690d821ef43da87110f32105c0ec56e596c231141dc8c30adc705340ce56e198b631141dd8c30adbf0bbc17e5181a302448cb6f8f72a3034604b6f82a11ef946067d382a323015b7e15382a521dd5b768919037059a46b2a12c2db2849585e3de87b506ce585ab62c2d505ba43dab61d6dd2d89509615196c2a64f509488082d520011b063bc83270d825b7a8cbd197264e3f3a360cc1b2dc65b84845911522d2045436a86c0adc740341519002adc30a8c1669172adbf3f548cd82a322c956fe63095bf18e15b7616a82db1ec95b6e62b853b18a507661d686a303b231346308c710bde5adc62c41d9ad52076462556d9a3a241dc1669164a0cf14042799066ac7b45fcb6387c32c7a5a9c1a982fd0756039cb6c83e6ad5b4f74b5656d984960442b6bcd47077e3402b6acc4b18660eec639550180ea06129d6c5370a9a317a477c0932a011b0649093ad0df107663ef86c111de23c446c88870c2658fc0ec56d3a24e13e489547f780a61fdab68cb6118b60f4c62256cf87060e4c1c046678cce4cb2b66c6bd05f95b2e8c082cf22d55ae636a86fcac471b4c37e517f8bde588a384cfa522420a8c8bf41878f7a1ed43cc81870e121abab11d6230f7a1f0c3e587c926ad58f63de963caca71074b5c4abf957e15042a68a90957f2a342a18abeac471ef43da87c305fa0bbc35e867b0e221d5cb11879906ce5934a238d512506594cac84e198fbe38628cacfcd22b60a8c8ca5653897212cc2568fb89bf737ecb294fa39ef23e8a8becc7126fe31327bcd17d1ef23dba8bec2a5054e43aa7d1d17d223e0a8c7d14f7985423de2b64d6c90b5a16bc5b556c996ce16cc63956c785e60bf2b62cf3f059e3ceab61c2cf2009306e7a88c1b1ee550961679424ad831ed43e196aaad7f42240bc9120ad7b45048df82cb248d5aee959819ead5f0b2c92f565d8c8609c2ae7c641034157267c082cf1ecd349e693965c9c231f7c70853ffad5e150c2a68d2e9c131f8470493feab235724ae782cf2b215ae60d28e3cad6f14bc9fe565dacce5972b5ad047236e0b3489956b3a0820b6c89656b18f6a339a68ac4271a2959f6006801b019d58f63da963cacf3091411e897cab6f56dcb3c55db834e547aad6d5ad0a9a576a3b1ca3b153e2a3c52b8ab90e461d8ab1fc7e108d956deb3e83d32c7d0e36391838ca7b356dc9ec86c2a36746c47c184b523655abe69885411a894c5e12286158fc6185498b94a2ad5b1f8436056ab8e221d5ab54c7e10d824f749fd5631a72a58c49b756a7842a08940884d27acce08f411b8b5697cf349c20f843717cd349e693841d181d5a9609585808b771d6c0d385baad4752642fb5679acf2261ab50c24d0f6a4b3ab0dc74b2c355a7e5708b2aad3b087411280a725655a6e10283f2a7c3090c9f04b098a6a2c229f0c0b127c15a66595843d16092b865708ae308562c6a61bcc3710d1591eb239458ad2f1c241c04423884610945f9567b8fba59eab4ac037019150a621e9428ad27069ca424ae1883e10dc570569186924362b47c2450c295a2e47a8780964f) (q (ReplayFast.packedGroup 6 0x159e3588676899f17ec27185fd096612e410785ff1afa1cb49af859b02de16042678dba8113138c2fe85fb041e17fc6be872d26be166c0b78ab70c0235c455c8dff0db63c84716855d1166226c0448ee9096a3734267c0390105022630085fd25e2122427792b70112136c2678f0a89c717942ce85ff0bfa360427185671a791cc6a2984688b3b1cc42f1820f0b36085496787ed0f6a533c112859c8e631cd43968dff0cf106062d981808acf17fc2fe85e7180e10dc3f68d7f0f4e080c2f18d570d2e515a271c5ff0bfa34f467385e71682301c21b84e3104221fca0644e38bfa17fc10494e10bc6355a107c20f0bc6083c27185670f6a1fac3f6859d9bfe18042fe86730cc214a46a785431ae5159e10784e308fe37fc2fe85f90bfe339c967856704321674358970d107e14a441285451aae2a2439848258bf25c3423f85fd0bfe25245a087318b22126498d87cc8b3b18042fe8d4f0a8a2cda2b3c5671692150c59745678a8a15446b044e3842e4b3c3f685e309c618042fe85430aa2353c0748b2e89c718042fe8d731ac203a42a28b48841f11fc6ff86010bfa17e41048203041e17fc2fd8d7d1ae22adc2ce849b093216442718217045603a40768521168e15142a88d5f1b16159c39897290c7624642f885131b1e302c054803f006e5374b828bb9104a01c45be47318bf617f455b85ff2c9635f22b3c5fb0bfa2adc2ff8d7d08fe1224ada44e38e6217f42fd85ff1afa16742c886011ae2126424d8ab708fe37fc2fc883f0ace357c2a185451b162d1cb94863b0d1a138c2b480231de637b496c8e0d26664d5a779c4b31de537b67748eef097214046dd80371bd9159e30085fd0bf635c4398883f0bfe35f42ce8499156e11fc6ff84d90ace18eab94c5fd0bf617fc2b38d7c8e6317f42fd85ff1afa2adc3008d7108fe37fc398459d8bf617f455b86011ae217fc6be847f1bfe167429487318ace54b22cec5fb0bfa2adc3008d710bfe35f46ff822501d25c4c2ce8b470f861cc42a285230c7613646af57278a4614943e182250b3d5c9610f85ceac3f148cb3586b1168615446c15437838250da6b7c5ff0bf618046b785fd1afa1ac46c185432bfb175c6ac54c1abfa148a3b6c76d0ee218ea106c6b1107d06063d68203041a1e840c053cf81d214a279ac6010bfe17ec6ac8d6f0a8615146c1954d16853cbe358961e8d0f197c398863a8a1b0bac65c44d58a1a1232049c6010bfa024c34384d49bff19346ff4f2383ee5502768c05b01053a2e01e969a9cc71484b2b4dff9bfe1b6a727c03b0105157636985fd0bfe15726ffcdff1c9e3b6c2568ee88213026c011407f812e5964974810900fd393e6ff864f1c9e3bbc77484b91b76016c16d8e631bda002c085969a9cc7189c31282db1bda0b3c01b8e8b0132008a6ffc64f0c7a12d425984a71de63ca46e68efd1cc655dc01a8f031e424c1402d888b1132133416c8f0b1da214846cc86270c4a17e416d8dff006e026c47694c09e0717f42ff86d3090a4f3c2ae4ef389fa3ca236dc6db1e06193436d84ef2e4a3bcc70697269e073cd47794e35812a026c41f44cd8c0217f434184cc915b00f404046db8db65c9477946dbae4e1b6c71a8f23115a3cbc01e86010bf612b4781864d2e513c8e3fa8dd50ade3c8a6eac5fd0bfe045c2af46dbae4a3bcc797864d008e1b6c2568dd51e0615d4b9641218242008ab96c6611ce6016c33c80832e571cb49af5729ae52155407b969aae531afcaea57278db6375279ac4fd1e695c962598f2e8db712e4797430f8db60c3ab91c07926d9578e12295e2ae431c04386952cae3f118439787cca5ab16cc96a4ea9847601bc75455d98b6657621f2c0a507c95c762c98976ae2f0194b8b571b8ce219bc31d5719801a006c06557178cda1282b8ac07500e62b5ab89c7350b3952462009490ae2318a43108678ae1f1b9c18f4f959f363e5c2548f94ae1b1ba437287ccae170d9c96957098cc60a7a954d2a907e95c1e36f86dd0f995c1611a843f015e0752b81c76b08295c0612096ff886a4a9a405c2351015502e120853928154f5e07093d69d7b10dcaed4ebb9d7a3aec11756fd904221fc232472b8e561ca431d56fb88da082c44088192209578612095e0adf30f7c33d56f787ba506ab78c24100de57869fb8100860f0c1c1c7556f82b216acaf054938d7a5bc429351058476524a3cec79d08d93a4e270852a9cfb0f4c9884113aa9e044203bc5f501d25bdcaa68e9d00b611ec358883f0c121f9c3308e7300ee39f4089864b0cf21cb496d8919268a1da400d84ea9cfb00e404192e9036218d488241138492044cab787990ece4412089c79103c61f342ca822e80ef553ca9d87c11cfa044cb7c879903ea01dcb7d82db1d255bee1668076adf3192c3878678adef042c74ec0e90d6220fcaa682490222548c05f8e9d257e182435896f9288e5bda74ec6691d3a178498f4e9d8f761f9c31086790e9a3a72b7cc7e712321f343b4931eadef02a40f98076adeb164c03184a2ad131cb42ce544b8c8a236c36a8e22a45f5a2491741b3828604ec23180eb045e06cca2556f384be0bdab78d36305ed5b9e12092a6adc31f6436356378c5e58daa08d41102055b46040805500b614a2b60c49d0946017c41f569b80b60202ad3d5a708d959ee11a843f015e570ab38c4310fae) (ReplayFast.packedGroup 6 0x1884339482584c25bca3fbd3c71972518a3d6c3c708621bdc1a847a788c205a499087138e5e0e9a329c31507450ae6a3e81f884573fdc8df9141059a4152024c0490ca61232089c1131c9a0ae40898e4d05b63bb2089c22b0432118c98a811305f51c2e22f846106ae0c72383d2c702ea02122b3c7110acd1b7602292be84b3096404687f08db7095c3fb46bb8c0e182408445f98cc619da271c035006641fa270ccb901e65c5a267c72d0b2d083e38987030c75080e23186bb0f990426330849c81a300dc084408981a215e404440d181a21b6cabb8948830333bc3c240d19ae606043d985f92c22138c27084cf0f6a083c36e87070e1606043d985f92c22138410784e3099e1ed43d882030bf61fa42b285db198a5264068935f043a137c9be863b04c62b0c538897d0b6628e420a95472d091c2e0c087b30bf25844270820f09c6133c3da87b10bf61c2c3f38ac70aca18ec26f80d08e171b740c087b30bf25844270820f09c6133c3da8707957e18ec26f883f01d254e236ec5d709c117e604485791511138e2e884e18302138439e84e30fda19ea271c5fb0bfa060427084e31ae62adc2ff8d7d0e7a1ecc2fc8bb9278a1264b88961a8bf317ec2fe83d518d5138e2fc84e10bfa17ec2718d428bf313842fe85ff0bf2138c69e45f983021fb4270873d011235cc2bc8949093219ca271c0890de21eb410187a11a0d138627081810f721ed43d880890bfa17e42fd92db1b1913860c085fd0fd61fb46c885430bc6358a26bc78528a259ca267c181099e1fb43f5862b0c4619ca267c4cf01121b840c087b30bfa17fc2fd8d7d09ae4b8c9af8d1117721c2c38387030be233a46c78d8d18160f342d995fa89af17ec26785fd0302357c2a186cd1b15133e0c087b10f6a022437080d109ae138431c86370bf61e4c2e8857d0af2176c3858703099e1d2ca3c92b709c62fec5d28ccf176a04c471644cf8f4e082410185ff0bf6361c6ac8c0919ca361421e9361122a209c05b81d481a3148c068883e830302246b88d6f151a1b8436e8181104a133c2cd48258112188c2fc8703104a2d220c0c089151a1b846b785f91692147c0c04a8d9ae635bc6bf8c07011217e4546800d0aca15e40c0972d0db5301e23f847d08f65302546d52d041e2a343b6863b09be20fc1158c070f9935fe6b78d71011217f42fc85fb15722adc2b88181093235cca96863b1afe1cb4b884d7f8b360894113883f0d1a1f326b9c64b011135be6b885fb0bfe17f46be85d90bb6361c604843f011235c42fd85ff0bfa35f42ec85db1812175c6ac8d870af21bc43d3820904061e843c28915104e35bc0ea4d71811215e49678ce7049a021436d4d6f8a0213fc7774d6b83821dd42084d579c0611a2544ca891291353e3308e729a0f11b46ce8742980f1eec2c880d096fb143c98f4b49ae0e1b8436e82270b35083e315862f09322a32044c20f0ba202225a0c3df0339159e3f283df0ead083e0448dff041e25242b38b41095a12e46df4b419dfa12bc6e6420f8cc2083a2b3c5d71c19083e10780891bfe1284ab480070db6175c246420f8112083c2b28566951b54b4291852909be0894b89863a9293252477484a71df9252625684b31db5246635896388acf022448c84d71292159c544c6611ce61b6a4a4c5ff0bf6587a2b3c56f041f0224107856709ae246679a86611bfe128c7398007091a1b6e36d8ee9096a373236dc4b9096636ea2b3c20f0112159c2e7821f1ade20fa2b3c0890bfe17ec10787bd107e03a45a185452bf9133e10e82252a56173a107c0890302083c3e187bd0a3e537c2cd420f8112083c112883f0b8a060410785950bf2089c3e68089044a20fc27084d702ce05ac24d849908f64b8c26780231bfe059c2fc82270f9a159c96c8e0d2d4e1b34a9c4567899e37fc2fc85fb0ace4d143f4875527fe138c6838ba5267e0ee475f45679bfe1b6c10185fb0ce61f9c2718d6b1a5e2ed46838f290efe5a146b444e39de637b2267cdff0bf6003455f8a8d12fa12343f48ac31de616cc774420f830212646ff84ce81a3087c29085ce811302242fd84e30bfa083c2ff8d7d0c0235c40c084991bfe159a044c5fb09c617f410785ff1afa18046b88181093202246ff80d1099f166c396867881a317f42fd8ab9156e17fc6be86011ae2126406885f9044e16549a287cd0fce19ca0c0c5990b2e08943e1852881131b6c6ff820f09c617f42fd8d8f0bfe35f49718d110c0235c40448d8d0dee33a40c08581099e383401e850b2e4e209441f80e92d3520962fe85fb0c023cbc6b844cf8db637fc10784e30bfa17ec6c785ff1afa4b8c68880891b1a1bdc67481810b0218046b884cf1abe17dc96c8545168e09248a144cf841e160428584ce830317f42fd812f029a2ee41e08180899f138c2fe85fb0112363410785ff1afa4b8c68886011ae21e84267859b0f8620fc10b80e903322d1c5dc859d87824b52267c0890bf6138c2fe86011ae237fc1128f2f107d02262fd84e30bfa17fc6be820f1bfe1cb42cd8089025e1604267850b0b39133e2fd85fd1abe4b6470685452d4e2d1a044c20f0bfa17ec2ff84e31afa1cb42cd8ab70c0235c455c8dff011212e4267859d104a367c2858e0c904b4bc402384db256d16762fe85fb0bfe138c6be86011ae2083c39685970932166c1128dff107e))))) (q (q (q (ReplayFast.packedGroup 6 0x5922284ca63051229e410089f30f02227c054858314ce51c426288a3113a142244fc60114ea11e423e904d2db51e060af899f0bb629ba362c15f20a90a263008a75113e0a2410089f30d4e1b14b63896c8d8b180453a889f051208044f986a70faa057c4cf89150d8a23a447a8781028e1bc49b8428988f611f429d8288913f08044f986a7127a090c2a993da8c03227c0afc60102be178c53a491588fa11fc3ae8ff682bf28a40af8a7d0fa2274410089f308ba11f423f85fb0472245430888d111b2238ca728ff6945308044f9847b08fa1a8c355852314cd24562d185b114d640744b6415fa0fe245453a87d520f629bc8268ffb14d608044f9845d25c205640af896d14521cbc9d296f6a0ff08044f9847b08fa035c0708289127941ee2eb8600922b178c300ca63038a11e423e961911f5160e23d847d1e590a26b358a66840341ec2c18a81040241fc1448a791e5e299c23d847d089e1a6492992570a2e496a100d07f20f6160c540828914f21f4c7978a670d4a18044cf8021002e007423c800f08fa11fca1b8a6f034e1d6ca018ac30d32518448a890d104e144c054951b2b8629d4100823311be25b44e8813314f941fe2c1907b150210fc4cf428985f20a2283dc583003a11e4007847d0bde298c06788fa8b070a2417c8583150229e47978a6708fa11fc83d943714de17c4531869908fa590283dca8114f21f4c3528a47085217c453185312a5223a447a90388b070a2423e85e114de3cbc53382f914f217d4531869b2c8114562c18514a0d31bdc89a506788f611fc2ff860112e6400c54d50638b4a4efa2adc47908fa156a81cc69929c5405e80b8ac50fbe2b2a80bc7d90fb62b02509c5a512b113463ec8ea885133cbc53390390512291c531847f08fa50dc53784c5127a14cc0599063003a003c065428989a229d449e903914c617945408289046a227e2f3899e85133cbc533853301b2227c4cf80b127a20a2244fcf2f14ce14cc2ea8a6f098a50f4464889f255d0a26058828893a311ec23f87230e4228a40e48a6a89a3134453789d10faa176454049d1927a3cbc533903914c614cc12189d120ce184a4e8c93d207202cc53144d19e5e299c81c8a63098a24f400e863308f2003c23e80cb13a24e9c0598f0920d2099c16c82cf0d3e284c81f901709a22a02833c8d7100e520282ac5f1133d40e62f89038a09b11fc2d685af0b4229f44b6972b14d540e600e8479001e11f40638512a03b11ec23f900382ce16627fdc72d2c213cbe35e8f2e9fef291c3ad8f35a86e29ba3cfc491286a16843cf4f2f88f611f4079852a9e5b1ac42914f29883e4ff2793d481287e3872790c3130e25271e4e3842d13a13c7e1ee93ee83af075c1c14f0b848e52ba784d57522ad108e21b84229dfb108cb2f94fa9df70f6cafa4ef38b5e2e72777ceef06961452777ceef211a0cd483f4eef86660d3488b4eed984e16bc5ad4ee98b6616b45bc4edb86260fa2767c6690e7239ca75fc41f29c53a967528ffb005e44e2752c02d006a4132748c6690e5a39ca730c53519d939661e283b3185d0f361e68c1c9cab43748448339215139361a2833d24c138b639794da9c5704ac971470d8e5a59a2380c7010e1a18ea0d9c2470366066a6ffd5eb2dd537f60b5859a9bdb07c4b144dcd8bee372e2df858095e32bcc1dd8af09b7f03a41064dbb8e5a166a6dcc2390c25367e1df8c9a9b3b090cafb4d9982ca56e26c8c7392be52ee691e8bb92071109621283052602531c67a4d8d8afa42822dbc5030a0216dc8f64d818d1a17142754d7f8ce21caa6b9c0a50d220b12460c5c52c5d22461f5844e8cb3001445c85608b6f1404277804905b6443a2c1c33906960d3c84f45158a2a0cdc1a491e88a2b431c19890ac89a71cbcb7b4497848210cc05794108513069421581d483533c9c0d482891cc1108ea7c965f08462f8a0d4c1a926a2044a22ac57907010a2616d82cf1bfa09bc74841a99e4e0a240d493151cc106a60d482cf1d210a260d48d731d2106a60d48ecf04de0b746fe41a983523cb422f826f1bfa1e5c16d844b06ea39820d4c64108e2117c23084631afe3a444608f090d0613dc1378dfd005e246c047888b1122223444c881511ce134c1448515035238ac22a832706760d347528ecf063e18c4afc445591621a0c0cb82571b3211541468ea51ce23c7c36981170ac2588c2db84970c3a1bec09a87212ade1df432b8582851b216c12b86d5022a18743f8828d2a2906a60cb82571b32115416d8e61008a36e475286d50c3a196c32c86571df655dc6e5804f000a04640d48d810df61bf43e8877b289e238a6c0c64f25c935fe1678e61262a35ce16a8dfc9ae3417425390529adf181ca394d5f8dce0c92654cb0d1952539a69ed53f0b0107fe369811729fd04861fd8324820700e409040fd81fa07fc0814baf9a7a2eec5d28531175d34f672c8e549a23086411381989a0f08742084cef8fae069c71e4c0b8c2652242de4c098f460fca603c54927c10a6614d82990c52557a5dcc2d5235d2d26160809d2ca12ade55b907b20ae13f48384ac394c62984011497192e225bc011430f82320c3a55bcab709fe140c94d4ab7a4fa140493b4a8da0060b2c80e4a8989fe140c8ae4949a672140427e905289eb13d4833928b09f641b227ad29720ee13d494846738c52) (ReplayFast.packedGroup 6 0x145c1d68351025e07d40a9815f135a0f744dc8889110a209c9ce81d314b650dc55d48899112571c56285e515a126b619381f502be04bc1d68417135a26a411b96fd1cef11f423f939d03a628de5289437155126b60af841708fa11fc4d68cf5132e08dc2328885104e4e740e98a25286e28da4d6c15f082e21b4433882710fa22242ff89ad03a626f4434c7d708cd17fe20b85e50bb226c455c81d3846e069c0e943518a2e0eb427183270c6e18949b886f10f2e1c742ff835110d226b620b815f1b1a2aa455e8a3719ea219c43e88892b8e2ae42f389ac90d3138c28b93710de21e5c19386370c4a1c742ff8351075a105c0af8e7712262ad44348cf49227381453a8913122e21ac4438cf52b8e2ab474ac5e7135139de5218e0514ea28ec48b85e7110e571c4cb486990d2219c47a887d111229d456485e7137a08dc2324a758eb61f5c3c24351875a0c9c20b93a302be363450d83510bce39dc53a898b0b4a2b2273bc97b0b4a2ae26c6c47d08fe50dc2ed844c94eb16d4702875b06a259c42f3897e8bff0c9c9b886370c4a1e5c38e86f1075a105c010847d08fe0c8419183dd286e057c50d835103de17c42f38e950b4a2ae42ff8ac886a329d44de898b157a04c40d383512b4251b253aca750eb626b44bd81312c3a571a53ac7d72ce21e144ac8917110e571a50dc6370c4a18cc316897515522ad42ffc75b2ce1145e27183270c6e008477e85ff0642145c5598e2d08a5145e31b832700420c8c1fc847b0a2e15f450d8a751b1a0b3481783431fc136368d38343212d286e23c847f0b0a286c6c684a92279363623f83431fce0b3484d45178c6e0c9c010832307f211fc28b8d8d0b0a41d48b182cd239d363623d9061229e0b348e3451788f6145c53a8345205e0b348d34a7588f623be87d8ff905aa453228bc47908fa11fc2c28a1b068a44f48a98fff21fe191427c955711162264477851722b1286e23c847f095248822ffc4e308f611fc2ff8e771aae15f44fb83451b1927de23d847f240e16148fd45ff89c63bf455986330c5a29d4312863712ea27dc2be85ff1436407c1a28ff0943726a423c847d016e286a2ffc5ff205127de4fb8133155927de9b88797156a1bc44d48327082e08e43ea89f70bae2aa43ad81a70bfe06024fbc60b0f2e27da77eca7509c60c9c31b86250c6618b40fa81ef0be2179c2ed85f326e21c743788e951cee2ad44ba8aad15523c7c519815f075e381274ac4170c6e008400b801d08f2003c23e83211e3e25ec4c5897112fe057c3ad824509e2505a73bc47b08fe31f46ab83431b1b475c2c291da9aaf11ec23f91110b0a442a53ac4e3064e18dc312817514f24dc437887970e3a16a453a4c7d88f611fc8538585214529e6010800f14f129d627183270c6e008423e847f14ea0c841918e2d286e2ad4554875b2ce2057a53ac4e308f229d488491d523ea0d0c6c64a7589c6105c53a89a90bce07d42f885db155a2a1c554823f0be62ad463e901f1fb60d0c7f84c7d89fe140c9ba4a7582ea0c9c010800f038a04c40a9909d0792276a2ffc47908fa17fc2db8a1b8a262a1a2ffd1df241644541a1857d2155138e50d84e303ea17fc3d4835d08f229d425484ad23d929d623d814d002e11e400791eb096e020c7cb47a98042003c0a9901d143117fe31b8021001e29d41ae91e10642169c2d08b0d143e0f7439794d88b1323142ff85850b121ea253aca7508f611f423f85a7095247dc88591f9204a47ec32486d3276a555a53ac47908f611fc8f7858523d5286e2719370926b02bc71e44e3882e18dc010862508fa11fc37887970afa31f438e8a2109c60c84191943707f2286c3ad8935075a0f744b0815f0fae08f46ab493594ea3fec50c8585002e003c23d8935205e3f840be8961033a3c7c1258080926b3fec50c89350b52258249acf1f0496091c49a80af132529d623f847914ea46ec82882cd227929d623d847f095212cc94044e394ea138a63ec36b06be138a53ac6370c4a0dac53a44e388f2138c884902305b647ca271ce77095211e423d847d23ee47ac88590a3204a475c27186491d2a4d4c63e4e7788f211ec23f91ef095247e224bc9b1092e253a683c47908fe26945458a970b0208dc0d3940d025e39da561c2f901012a0611187cc94fb0b6c8984a7983ea054a53ac7530e3929be32495d294d71cbc1d24a67829a1602048c1b508190146048805087af116c22b83d694c70be49d24a47a456129c9194a2986960d2486e442388463bf24fbc47d08fe17dca1b845093e7477419c923a93a310dc0af499f8faa4cc24b6c47908f64a0a49ec313074a0e8c3dd8d06922b11e423e8512913f1e5c2c048598c4a003c13d46a78d4e1a944fb8f2f150918063dd87b10ead14263f296aa85131eec3cc415f8512057c5408021002e007400787810c0214223c0c47b08fa59aa300c15f150218042ec8a6e8c031804277964914ce29d40af8a81040227cc262947128ee228c4508a47118e2344362899f26ca0abc42c46c592021e6c6dc428984020bfc0af8a81002e003c010801d051214262f78ac285130a243008a75127a1424121820113e611f423f80b328be3c9c40082b11142291ca388f348c03057c2f28a808a13154c29e8a790513160c533415f8512057c4cf85f10d3e298a144c6c5051229e430085090b06)) (q (ReplayFast.packedGroup 6 0x28cc9d18975026252c4a418e768b131f5c21b847d08fe0c141d78a512b8e50dc442887f1552209c47a875b03a60cec3c244e3886e11e423f87170b020dec09783ad1cee520cae3445d82a617cc2f385f10bb62ad45568a871552596c6038a1902be11f421888c7153614bc26295e3065644aa0a9c4e308ba054c4d485e72cb617c454385e7155a17cc55a86370c4a18cc23c862d08fe301c50c85890b02051c4ba815f0862231c9f6852f153516266038a190bb62ad437885891436057a2c4c57d0de2301c50c85db1552091c78f815f146610c4489415388ba16240a989970be217cc54b4997934a17bc4de415388ba054c4fd8589142627dc4cb89b113da168c4dc499782a611744fd8589142627dc3bc81750be2051c55e9371152a1c5c4cb8a149427008400b801d001e284c2f88a8f0b4a25c2509ca13136127de4fb85a1136127de12385f10bb6051c5478a8b26e207e43ea875b0de206d43c28a4b283e24322c4c15308ba27ec2c48a3f14ce2af460585a513ee261c5688147048e07e40da8a7914b527de533815308ba27ec2c48a3f180e265c4b08a21028e091c0fc815f036a107c5074997980e18dc01089970642057c218898b028e091c78f49979aae265c1a5857d13ed302e5628ac9180e10ec50f4c07829e1c5c9b84abd8b56168c4bf8ac9028e091c0fc81b514ae29e620f815e94cf054c22e89fb0b1217cc51fc47908fe26c42d185a5137225644f6815f137a1c3c2c0814d085a264a515c47b08fa11fc51549fb8bc6179c4fd4a2ba51e161493f49fb8bfe26924f6c47908fe057c218899313a31c5c53345ff88f211f447d445d88ba169c4e845898bfe162427c858693a3117427188892c4126d648a8a8683a3176455481a708f211f460380b10a92074409793710e3628641a48f08911311e423e85e311f62a1a22ec4e302a611f422e888915661fac2f185e50ba22a1c55a8aa913a226b454d84c5280640fc55780b1292a251a4d6cf2f19ce160c4fd89470cfa2aba4cbcc7d0692355a444c99708ba054c2f2815f0b5222224cbc45d09c6054c0108017003a003c2ff85890b0e13e42f185e50ba22a5454b8a8b132e1bc42be8717142a1ea40988971049a057c78f8a2b12270ebc48947a988f611fc3d449978ba217942f1815f038a341a3d4d0bd0b0a430222ec4e308fa11fc22e87a9155a2aa411c94370bb2294455a875d29a61f542158ceb10e204bc48693710de21e123d4c45d02a616843d44937a4da1614931458788f211ec23f85868f5311e423d847d08fe2ae4a1b85d70bb2295c5478ac9085617fc2c484f90b0f490c2c2923e88bb138c0a9847b08fa069c3d48937155a2a7c7978a0108ba057c11b84330b062b043f092a70b0e034c29249378f52138c0af85a1153610cc463c47b08fa231cb358946918f50c42c18aae8b1311ec23f903d0b0a410a2c3c5fd08f611fc442887d042216242c3924e8f5324543d448a3886e1f8c11c81a72732184c09788d326e223d43788a74911310dc2178ad11316288438b814d07be0e0a3d4c5b5038a138c0a985f70a322ab4547815f098a10cc2ffc47b08fa11fc925858524a914660d382390bfe222428c85a1150d14660af852f098a08e40d387e30c26234446287a9114214623d4c7e30472071423c847f15661c3c2c0812f029a4e6421787a88a3316f42dc87a50b0a1462444c6370042005c312801d0c6618b4007897512e21314297888912ba08043f18613181623443d288a1118a14642c285b89113131422e94710d560384451851b118e161c2dc45ff88f211fc2d28ab3150e1c3c2c0812f02be14bc11c81a70fc610cc9cc44e388f611f423f81c92c2216647fd901d0e3e1eec3e18155043a08942e7852b2b6e145c1c7886d10ce21f42ff898715762a9444489b90466069c73f8a050402571c56885ef0bca2a5456284c50a5e138a444cffb08f611fc2cc822508fa58443e1852b154a40744c3871f02aa145c1c7886d11b208543d98865259e2b12432c23f0be217cc54a8ad10a5e51722ffc15308f611fc0e48ffb203a58442cc82152b6e089423e87c30a5608743dd85cf0c6e008400b801d001e22242d8897b12e617fc4ac85f103f252d44b8857d064221944b045ffa03a16c423d847f0b32089423e96110f8614ac4b9821d0f76173c4bd871f02aa145c1c7886710fa21b411c81a71cfe17fc4ae488982a61b14b08871f08f611fc0e48ffb203a166410a95b702aa145c1c7886710fa21b4112847d0f8614ac10e87bb0b9e25fc55c8a9f111226c411981a70bfe39fc50048898c6e008423e85f103f252d4547857d0642287c432c4c523fa478c1a5910c8f5b178c2f389a48d8b58443d9847b08fe57342cc45ff9036080228bc47b08fe166410a96110f6640747fd81c912ca28fc2d88a3b0c2e339c2f385e30bca28f449b89971456290c6f0867d040227b2271c8d9112e1b120a9c47908fe138c19381531ff6407453c889f0c6e18941a8c47908fe1c742c0415389c60c9c31b862506a21cf40a993710f2e1c720a9c35109c60c9c0108479001e11f42be81f502a6145c4d485a31362178c2f2824d0c2e26944de89b50dee4a4a28bc4e306a20c9c0fa812f082e057c1e387dd046e11a4440888510ca209c3d681d31cee168c2ff8d8d15790d462718327082e0084007847d08fe) (q (ReplayFast.packedGroup 6 0x4b3c2c4402182be001401080b101ba07cc0c08c070bb64dc450c86f1143506062f980dd81ba2ad400285ef2c310376319862d0c4a18dc010897501ba16bc55640dd935210dc3eb86330c5a189431b802112ea08f400289a90152007400785e30ba22a1c0648aa9292a1174ae140b18c6618b43128637004225d455985b1155a17942f380b11569008600280a9030228641828aad0fc6008455983c706a226a40e8948501ba2ad21a8c6370c4a07cc2f9835080430c1455681811432001431b802109ae138c1908a3308de10642178a51088a26a2271c3dd1c59135e5568a190c6e008423e847f156a10c44638a9b08de28cc9d18323286e2aa426289a90a6a228a262c1f303da3c7a237c8c715360ebc29a95e2860b060450c8133000a02a455987dd078e0c142f685d313525a4c5544305956600140548ab51d2a074621886f7078e1f7423e847f046e521426b81a3034e1d642e78aa88303001405481d1029a037c2f285d126e2179c5598ab515521bc44d487dd034e1d6c11b84370301074655687e3048a11f423f814d01be4dc455986f10e362ad44ed83d103a226a421b84d70eba1d6c51b41d187a21f8c12285db15521d6c21a84d68393091c0fc8153843a066a002d3a7000903760d385d9155102c631b86250c6618b44ba89a90a322aca002c00501ba02c208cc7d72bc1037e23c847f13a102c648a80b1000a168454740dd88f211ec23f80dd01be046427d815320a1037623d847f01ba28ac27c90730b0a417a058c005016217fc2d385e302662a520a9c5852095046623c847b08fa11fc49b40df8a0613dc08c40dd88f211ec23f92790b0a49a2058c47b08fa03742c194950bce178c2e881530b5225644bd8973125a124426280b120b1037606f80dd0fd6179c2f285e30ba2054c2d4898312b2262c4bd8697145613144b98f2f19ce257433e892c82a7008400b801d001e16a44b8411988f611f423f90590b0a419206fc021002e007423c800f08fa16ac2f188fb12e103762f185ff152900160e88ffb203a001406f87ad0042005c00e800f023203744b841198232054c2f8895882a716c42f889b0823317c44dc40df88f6584423e847f0b3208743dd85cf038a037c2ad901d0042005c00e800f0232178c4b841198a2e178c119847b2c221f0c23e847f0b320894295821d0f76173c22d82150f663fec54a8a8b150a2a5c2fe81a70fa21d6c30b8ce71526250435380d92725037e2f2901d0042005c00e800f01be17bc4b840df9ff617bc06eca8f0b622a52002c47b03a258443e1847d08fe1664112852b043a1eec2e7851708b6055480e8ffb0392054c237847909de037406f9017060a1fec0e282330bee04645628abb154a2b2c2a38db9098a234475288c50009046611984ef08fa11fc2e7830308de11e42d88ab9153e2b040d384c50a621a9475280050ec623342088dd91052105ca368a1e81bf1b140e840dd88f60744b08847f0b3208543d992cf02a60744271847b2c221f0c23e847f0b320894295821d0f76173c28b845b02aa40747fd846f08f21fec11980dd158a2aec552852f098a3a9400288c9118a229c468946f0c2628143f1820081bb055423c847d0b622ae454f84c51d4a13c40d385fd0466116c237800511922334453882d28de036450082f9129d00160d3825b120216e43d2811929da146c45c80dd01be00123fdc25b08de11e423e897f130e25ec4b990670fb608e40d3852f098a36e475288d1118a1fec2dc80dd01be046475794ec89c7138c182c47b2c221f0c23e847f0b320894295821d0f76173c28b845b0e3e40747fd830512fe25644c3897b12e6419c3ed85f30a5e13144c5875b299a221447186ab12ba080412283bb08d90c1623d847f0b320874b0887bb0a2e3fec18186370c4a11e443285b1136217cc56488890e3a287c2c0830503ea104452b4889829e4dc40af86f10d3e4122432c47b2c221f0c23e847f0b320894295821d0f76173c80e8ffb03922b144dc8abb154a08fc2f988650a5e131456888d111ba2284462888728de50f45028a5b040210442208ca88b133fec2c485af0b662b122c4d01d1ff625fc2d6898689c711ec23f8599042a185a0e8c1d11112596a22ec697155d07460e8845d156a105c2718aad0bce1fac2f185d113522a1c55489ad034e2a6c262940326d62abc4669495105253844a344e382a6074422e84170c6e189431984790c5a11fc0af84e30e2e301c2c089a9025e053473b8975104221fc9ef89da89c7057c1228ab5082e0c0c23c847f1432363455484e30de20cbc19d858129ce07d444289a9104e576a271caa9156a286c70293a3075e28ca22ec41708f211f423f87970be617942ec85ef0b0226a45568aa9150e04bc11c81a709e24e643f1815e83a3057c4da845d1352074455984e3156a10dc0a985891552174455688c72d6e2a6a2c4c437046e1f7418185892b8e0eb439f83c72762286409783788b13069c21b823708f211f4442887f104e23d40ea946105b65b4a28cc437046e1f742d883d3155a571c2f185d1110a21fc5438aa9104e225c47a81a703aa4dac27d946089c707442f2965a83a311744d4815308f611f439e815f09c62ad42f285d90bde2ab45548a870a321f8c54d81d1118e251c21780e91432076429544e3860618dc31286330c5a10dc2718a190b12) (ReplayFast.packedGroup 6 0x213e05a853109e6153c29c8a9c904b5c0c224480b8fae5c023fdca7112d6169453447bf81b257823d6d10f223e0cb484347a984c60984aa1478b8c4e18bc33b4789883610cc4cc478584ba09842624763848258fa36dca7f08522912298c5e30a6114fe1318261081a103c10f87bd104914c605a825f04c214fc36d85308a97401c7f982a31e8514c63b184f30a6114ce15096dc8a635c6412e82610bca14cc93785310a96250a299c951154229dc56680d90a66513229fc0b50a7e1d8e07396b1104914fe49f80b504be09842f3967f0a7e2a4436dc6b305ee085c30b453f8a7e1f84530453f934202d42798a830a7e1a9406c825d04c202bc4058fef28562982316c3cf2de113ce07986bd104902d617e80b50c5a189205ac0b509e607dcb3e462d8c5a27fca4a82fa8c5b02d42a089f4816b17bc05a462584ba098493741d184ba098499340b58be202d42f189fe816b264450384f3089e02c44fe83eb08a627c4312876304c60974130940d0db651549bf8881110a21fc44382d505b602d4421882711ea18b487981d114ea0eb46e489bf02f60ab23c1c0c305f51e062a794648ec727c4122823713fe17ac4c846c58a9e4ff2279c2fb0ec6189412e86c522660984b5a86350216030c89689f50d361a7c2798a03140e44ac74e932a8ec71894130825d2d6a59f4006801b018e02a44c886db140e17a44ff82630c6a58c44f786c502163da44f8823704be43944df82a508ca221441393e48db718944f887d719de27f4058965313dd1b1617d825f0c4a1b6c167918d04c20974b5a810b0d8a3ed236dc2610c4a0974b5a82fb0c4a098412f916d02163e0c362c2a3137d18964f8841b086a10b44f78a070c4a27aa0c1c13100de060a35bc7d30d321e0a353cc09071d1a5e3e990388cfb098c12e8637829a0dfa319d18f226a0a8c7db462d8faa245c131825d086e5034442882703a204bc1bf86f114ea1e144fe875d13de02c60e080b083a310dc11c81d11d7a547c4f789fd034602c2312c26304c2110c9ca460d8d6e0bda2ffc7dd2bc116e601c969a8b3f1e2c3cd87888b0700149fd93568a3b124445088bb0a3a1eacac4455b8fb655e226bc0330c8a4d5223fc7bf295d11f6208840d0d1e4d1a23dc2eb05f911e65bd869916fd1176767941a88571f5c701846683034a0c0afc18102be12cc2548fc488331f8caf040c9819250b401b94dc860b10c46004201800a1dbc3b9971a830b196c36d418182be3ee42568fbc82bf12c425c84b724c9055611c8237046a2c92058c26304c21dd420a401781e603a417d400f95a61192002c419000a25b400786bf08f211f400b8f2f04020c04087810b299e13d42898a8f150a14ec2dc4017aa1a003e26b842b0162005c182800f02be117423d954d05f252540aa8a3b030228ba0aac18504fe05520c2ca0113f2060629a85b882ab06040aa8a008303060400288aa82ab060420c800508f611fc54f93d710aa206443594cb155a5cac396859f12fe055411e818489af156c4a9858302be106426b81331581135e23d847d09ae16e22c1c55b12a60c1451e80b103021064002898302ae057c11e81851ff61e0440b8aaf154622ecac5455b801e005c07b845d81021172215c30513ca272c2ad8933085614e42c189d6885710ac4f085b902bd156e17c89c1000a005c007855b08f655344eb86ab0832001423f972b292a276c45289e08ba71aac45245b98302001424b44e3ad96438a182c00f060a001400b855a892f1f8c2714351ab923e9a182c419000a005c00784d30ba625b4531808083030d442dc83050ba6057c1d68419002e003c21589e103020f0c1db8a1f1476134c0b293a51e5e0be454f8081129e4dcc0398539092d16e618285d302be0eb420c842b13c20edc7168a3a8ab7020c4b6442b800a005c00794950b710c16182815f000a4dfa182c42b274e057c18283ad0832105c219842d0836156c1db895b138e263c38896868ab710ac9d383050bfe1dac2ad895912c2589c4b2455b88564e9c1d684190c1a282c4c984d30ab64d92306c7112af517fe20c8969141e28944cd871109a60514b67442b82be091418283ad083200142ff89e9131610ac1e183b70c2a2884521841b02ca3c8452f45ff82be001421a937e8ba71894316867689af59ac26b4589848a16222e7c84f11b916e6040896c860b0c1422e45898a9a1852182c17506090bfe3f482fe8b0f1cbc1d4455b85d64e922a3c58d040a4f32297c7db0c19146e0fd92a88a3308f4b1f4517877e3aaa271d5192d1d135e29a854d1545132e4799622898b5b0c60d442b88561534567446f87920f54586445d800a25b2215c5350b062a9a20cc6250c5a19e21a8c00512da0c1600b800f01050746215939a81bf132c3f840b1800a01a44b64021ad16234a00ec3b12c75001605880210b42001400e80b1004216a44bf400581620074b10965b0042001423d81d101be287c0af830503ee07cc26285f30bb64dc451d8ac918162ae437889130b0e1ea442c84a9066e44a2182c005003a02c4b2d815f03a2037c50f89b1085e26c405496190bde175c5648cef1571074605885a1004106063f187d7159100760028181292a007400785e303a106060c08fc683a3179c06441818bce178c002801d001e366c06440dd886e33ba058c47b08fe166410a96110f66)))) (q (q (ReplayFast.packedGroup 6 0x1f74b06451b84ba09842de80c30a3516f600f801504ba189c00d8261001a12342a095b112e216bc03a8fd50b3f0b3c7c6451ba64e12e43c244458bbe13b20e5c5e705ce092403b8091016a098c12f8ac714e2072c440887d108621442228a9d1c3a4f5c158827f14aa28e43d484410f7628741d583c304ce5a9c03482ac888b02d400a862704be18bc006914300d2020c33c84d3147209fc1db82aa85cf07dc04841cb8122105c3eb884e827302440fb862481c345bc1518f8a80ef02d409c82b1118e01dc2f68263088a024420b80b504be291452a8a4d048a1aac07082e704fe288c6c88a4f039618542d285a312ce134c52c41cb84c6111403b8a4d0bda14d452a4139816a0b8c17d809104c611142f68077088e04e428d80b504ba097c130826721be09fc0e5451b8122105c05a8a5514e22a741e18e1d10a62144439887d109e11943cd9414839701dc131801504ba097c31782610396289c5328d91094a29a424890fa8397024420b80b529460b7c43e88511c3a17d454141398122105c05a8a1d142204e450b4091839617cc048445581d220fa0e5c1cb0bca0242174c0891d450b9ea51933505d108c638783e88397072c131826101224e5405a82b114aa08c4131826101224e5405a82b113322154054967d05ce528c52242e784c609840489395110a209ca9085dd14a508c6131826101224e5405a82b1133210cc52241cb84c609840489395046229143c481cb04c2098c048939508aa2732118c2e7084e08c405a82e304c20bf422a89cf13be528c9f9887d13ba214470e89d5255659f44e980b720211156130825d12590b9e4d7826304c202449ca80b504ba189c12f862f133a1e24a5193f31d0e45b487b887d135621443b4898d1c3a0a844d387cb234508c6130825d003600340638d7510aa097413082312205072e006801b018e098c1308091272a09743c496b481231b6c48980b505c6097413081cb05ce02446ba869f0f062922048c6db05ce072c048826304ba006c130851b2d6a44cc8f381f3260e43147da833724b612d45068455248d146e36d82e7148a072c04889130bd6177c52a8a53048a5152173c1cb012202d413082b1236e02d417182fb04c2097404880b50562244c34f8d750216030c42c888913a5072e36d8091122602d412e801b04c200340e5899d13320ac41738d75018e042c42c888913190b9e3ae87d71d7e146ca2b41cb8db6024448980b50396291415881a5299221e443b8871104e215c48697050d2e24ec53b85bd1145072e173825d04c2072c6ba85d72cf9072e05a8913281a21f443f8871299223d444288270db60244131825d003600342cf86f11142031c43281cb20422832450c6db012222922dec09104ba09840068dbf20265ad2173c91301221b6c45080b5133a26ac4cc875b056252ac0d782e710f221dc43889b3112e215c43e85bd1c3a24042618dbf134d228636d8091122602d412e8261114229b452987d70562591cb2982db21ed228636d8091122602d43ad81a71142291415894c910f221dc4388827112e215c48697050b7a1a5c49d84c314ee36fc451ce1d14c922860d380911226097413087d7046e229c71e46db8122244c131825d04c202c420688a3036a1b6c4508a35132a08dc67788a79ace5152450c26304c210340da88a1015202d436d89130fae068c20787590122097412f8e3d122a263413f88a6922b1f5ca2b8787048a08f448b89af12ae221c0998467077626da450c6db12261f5c1318261081a103c3ac81b5012209746ba94570f0e08dc48b898d110e0edc43446db84c2228c513809104ba097c45080b504fe273a048c91304c6098421a843f0db602444ce491384c6098453f8913083610cc52e80911375244e4898955016a097413089e7122a09fc52088a314ba0ac4496c8891f06042cb5a491584ba097c13088a0922702d41718e8892031f5cb73940d125d072e131825d0396167c09794c491c7022476648c9acf229c411f896a918f02d417182fa909f098c12f92a708ce528c11e83ad13be213c4be48a7a2da0b3c87248a5816a097412f82612d6a463489991b702160ac47da82a31399228e131825f04c2103c20687bb2bcd22868b690e5059e4632444c25d04be09848b682a321ed21964cc80af1271216605a826108520ac47c1485584ba0984b5a484f876e4e3c51c480b854a43b229fc63904c6189c31a825f0c5e364429883d907b62612298c26304be364431c86270c6a18bc9c78a6b130913ce0b39688816b02d440585310a7e13cc427853d126113ce27982f913aa14ec4f1453f8a62202c05a89cf0a7e273420d93fc8a7f14fc20b93fc909f13cc4ea4531901614c44ef480b8a6202d4131825f04c21e2c35982f701a6087c112884f10aa2164538824110ca201c441880b158e5c0c52a841b08ca0eb41db83a31471219612e826101fe02a4937485990aa213c12f8261016a1e2c35982f701a6097412188590fc6247c3098f7911ae01a49f54859816a1e2c17c8261109e2154279825d00360034532926f01525c640639481100e235ca8e85f514fd2156427825f04c202d43c586b305ee089410f82f90a6213cc131894b1276091442a89552e0624e420d86150c4e18bcb1b86790b425a244a2485585f2519c49d484f816a1e2c17c853109e6213c4a585351285) (ReplayFast.packedGroup 6 0x98c12f938f0036024405a825305620b3451182b3088202c42aa4253918e097c130825322d60a9c464810b0345094e463826105460a847c0810b0a660b6c80741a384ba097c13081a304be098429982cf05b6401200dc0b505c60bec006826304be006c9c78091016a0b8c130825304ce0a0414182b10552288c17e801d08a64d64b8142a9816a097412f827f0762438a140c25304ce0034131825f00364e3c085892f07860ec45134253801a098c12f801b271e28242718a1083473fb40d190ee803709841318091016a0b8c17d82fd003a1124229970304461dac22f86270c5e1b2c419400d918e006c129893b016a0b8c131862f001a042c08782812c6614c43d992ce850302d412f8261127e24bc13396cb04fe2822006c8c704a624ec00682808507097412f8261010e437a140c25d04be46044a082610f0a24bc15281d19fda068e16a90de80370744006c0a904a624ec05a82e30122098c00d8261001a0bf400e844908a6033c31a97030bd211fc0d184e3132a2f6451c4253816a0b8c12e82610c720bf417d82a904fe0a040e8825322010a0615a949512c616bc51c4253816a0ac4154828104fe0a0c31282e305fa0bec00e86390c4e18bc12982b307b619e215ad4950a7d0ace0488a2308862902129c0b505c60bec08580a9056602441b5836905fa0c9c3bc844f01620c4412982b5292a14fc2aaca27132a037451a425384c60974129911522d2422c08a951510be3dcc01387f2856b02d415882b501220da4193825d0d3a1a842aa90888d4302441b5825d22cd1556131825d2226045436a88628623248c49480dd12550aa6048862506d60da41d680b505c60bec07b82fd003a1afc31c832704c6097400d825f04c2003415490df21c243bc875907d21e2211c42082b505620b5408a86d50c7e23644288fed06224f5c08580cf10c221747b184ef102622bc47289210aaa1a84b33934a8c4b18e405a825d04be098431290e321be0ac4499847f09c60f3c4b14625816a0b8c17d82fd003a18e4048827f0c4a110c058863508fe258c4ca8a41146a0f3c06e80a9125d18d605a82e304c6097c31782610f51189605a827f05c60bf417d801d0c72024420b82630036097c317800d089e1fec6c88a6b074658cc38f86352d4e033c2f4853f010e0ac44b38a450c4a2962043c25d04c243d415280868c6b02d417182fb05fa042ca4a86348ff702d412e826108fe288c4b182b1079e43d231cc0b505c60bec1358327016a0b8c04882630036097c130800d0ff6042c4a0836906d60bf400e80cf1272249c7ce8fd91efa3e3c7b086390daa0a0c13f82b5056204546c8892510c5249e27780b504c6097c13082cf1eea3dfc7ab8f9104fe0454a8a8861111e4b9c2888f848c7302d431c8263003e097c1308f9d1fb23df47c78f610daa0a0c15a82b1022a218c98689271fa602c42b6493981220da405a825f0546250c15882cf1272424c0bd919a9287097c130916f097245c24a0c25d04be09848c082cf11920a8c15396ca9193097c1308f8105423dd23fdc015001a232404187848a670974130853304be09843fd48c984be098415194250ff745cc166900c8c6b024420b80b5002a0974317826111924c9c29f87fb0c6a09fc1db8465110221f443588510946532c9eb954d153124ee05a82e312760bea49fc93f12c60f24504493f877a0ec44af493b816a0b8c49d801d05f918d631a87fa9277001405a82e301220bf431c82630c4e097c1f083e90892114c39792ff075608a46e949398122105c4b3895712d6110c0588237131251544bc4937846e037416a9454926702d4171826304be18bc1308a6b074658cc10e87bb082a29641ea8966925f097413090188f530e8cb19821d0f76105231ac091082e28e451889630b4a4dfa271c0b504ba097c130827f076e138a23fc0b504ba097c1308a2712d609fc1de84e2827304e4086810f04ba09843c2926f088b12e499341398ade04e2215d71d0ffd04e600e8091089e02c431c801f0ada15cc09c94dd0216097413082e7925e49ba0e5c4b3045504e600a8635001a020c09c9143179e36fa09cd637030101de2228512803b0b9cb778931292a0b9c03b8139003a099c2158249012206341ef844b2a96117c0da8976803b24c4a4a826327460b9c034824900ee04e40488417016a18bc0e5842b075a06341ef874f055a112c420884508be06d4433888312ee528caa59595144e0074534442b85ce041c1248077012210ac3d4844b08fe24023d4c145033510ae0e58931292a0b9c03b81390122098c12e862f02ce0624739954d0856112c38b837e8857024420b84410f52552c3ac86010de217c4aa48d55078610aa498c6270c5e19e2497c22b09664c9a28dc22115010b9e173851b125b5a9c9bc451b8272146c0e549178472267a434c43510d1145e3918516922b105c777430782b60c1a489c0d928151a5e17786968ba716842e946158e521852480d5450121229e1ed8f208243049c09048a582c65c8a329c1690ca5228e3f18d4a91430264a48470b823e1c2a044c0891c4922260448ee090cb02246e2485981123a3a42ac0891cb5214e0448df6909f022478a479b81123c1a3c4c0891e191e0e0448f1a8db7022477b46ab81123c42075c00505c602d407546978d164bea312c3d32b55185631596148b7b)) (q (ReplayFast.packedGroup 6 0xd3c70d86510af63b1a328c331096e36da198c32f06960cc47288e650c1212dc4c48da486630d2c1a6857b1c150cb62ab85710ae62502111c32d064e088c76183311d620d2c1a68e47276e385a198c32d1d820cb41978e4706620b3c7424331865a088c761832f1c8e0d3c70b827b1d2e0c9c11487c507f2508c76283a90c622442116c019058d088e1968223045a08a410d8ebb0c1215e475a83312aee12a475b4331896e36ba13dc32d064e09ec19a8333066219444a88e368ca34b4c4c5427b86060c9c3db827b25a652f213dc7b7066e0cec196822d0452086c111892b1d86391c75d832d064e4d746d7827b09623ada13dc3270ca225ec003827a92571edcb85812f06060c9c49f47b786060cb419387b71256385cb85893f927e1e5c4aac7530c96252e90e871c92570cb4495894b1de2391a4a5c92b03ea0c9c9608e6512aa15ec728894b12d3001c6794955a582064c6d2857b096e39424a8cec3258239b2495c1f50afa0c0c19383391e6224ac2bd8ef512aa2544b14801312f612a478249558afa0b6c79b492b867215f41968ec31e620c0c0c989730afa15ec25b8ef48f6f0cb47588e1b0f6e25a49608e4a8f6f15f470d432d865a0cbe19392d2865b25544ba87b70afa1edc2b88983065a261449583430c0e182419793ab1c52161471049858c120a941508e5f1b4a1614abb8e5293070cb41e183c9075a08a4303821b12aa066c5ca49558afa1ede1d6832d07860f2c3e287b70eae260c30186071a8216846a3492b9cbe1614772432d92aa24ac4c28e6d065a3b942b98e5f075a1edc30387c513061d5c2c2873f18d126164aa892b065a0d1474089830af612a477a4955865a15c41d682290c0e086c4aa812f0686066c7328e5f1dca05f44c2498b8afa382a4aac6070c120eb43e2822912aa0ea49d5857d0af2261e7178e210952387a4aac32d0ae20eb41148607043618242be819b065e4eac9ea89551c5e38a47108da10b0a05fc5b24955865a15f419793d5075a086c114819b0ae2181c1a18e651cbe3b944aa89858b0a2d92197ce0f068638ea196c3ad064e08a43e2827d07520cbc495832d06860cac7178e150dc60c842bc80131c3e25ec2548e20865b0eb43e2822904fa0ea4197892b064e3994705832d1c861b8c19080130af239444a5c97b130d24ae4958e6d068e382a495c343068a38da197c57d13060eb43e2822904fa0ea42be8985065e262c78c432f8afa0cbc7218e6d0682392c193942307f238fc495894b1bb9262e114821b0c12067c4c4d577130f12a47294985868a25862bd8ef5095225824c1cf31068a39924bfc35d125525ee3038609093d0cbe197832b1cd925e62568e2692db25b472949759cca0d0c717496992d23b641988eac92cb259425884af1e2525ce6eb83391b55258e258896292e312c46d2496d895239424b5cedd095a3b8a4b3c9671dc612ac6e3496986720d2c74d4967894e12bc6de49418c0a181c49f8deb128238a24b2cdcf12c712b46e349618d763c124afc64706725ae24aecedf1cea3a324adcdf50df5256619d944a850f4b9c019828692af29bc32494432bb925560bd817d1b5d254e32293b52bb9254670383391bc9253e2d48d5892970b5473446cf806e1b3c0404947802202024a2c3d11789250e2d085ad1ab52506792834f1cbd24fe49f8e371c160ce470a493faa263ab419b8e6c92770ea41d583d9064524e63828756926f1224b16808292672e2c5a8841f16a51c5639395f080fb002400880a100fa0654b7647058e2a1c140d1493183d64b42497c0ed01e204fa495c11f1bd924a632587532a1d249e2879584924b02bca4e48a991520eaa491c72d0ead245e3f5883f042e4b3a472c8212e09232695f837e915f0a040cc486380c62cc242ec323065120ce89a833b220d1fee07880228fe710cc9fe47a9848e08740fc80b9017e0a023c5ccb90a4e5c5a3c2c55304864f0a26ac64d008613523b6cfd524f612d494b472b8ce2080435081c28e031da43cc41b3812e593a002c00503651abe00287008d4f00146bf4103800a040a107c005041d034600280d08d4300143b64687800a1a1a15cc00505711a76002947c8c7700149fd4639800a1caa31ac0052875189600297208bd30014b8d45c1800a5aea0c3c005030d159e002969c8aab0014a9641bb800a06ea29fc00529a906c600281b08a670014a6b4531800a52fa09fc005027d138e002930e88ff00149184311800a32da15ac0050d5d0ace00292f8855300149a24283800a4ad2140c0052565094e00292b68047001401141a3800a18ea09cc88110fa21ac43886a68163099c6f98b0c810f05643f19062803b1ba42e0856c8037001496d868f041d0036006801b003a0f7c498401d816a021c13f81a3010e02d413f825d04be094c87183b702720ac43c5801d0162291200ec25d04a6097c05a808704fe231c0858f631f4602a487183b7077e04e4158801b001a024420b801d14da29ec522899d034e04cc2218a7114fe12e448b4253918e094c085894084a702d4043827f034504e605a808704fe097412f826104a6437a043c00d04c6097c9c788c700360974313862f04c20a0414190df010e43f433c8677026628e429a8a2d2a9a39cc748972b0ace04e2141c091082e02d41588a23056611040588995146a24dc5134281801a) (q (ReplayFast.packedGroup 6 0x198c315824b0c9a109433d96f929d6536c0b0954f12f20dfc22783f912d60bf2212c8ad007a020c21282bf031a54ec33785f10cfa26340dd49018efe41e416d91668377197c317824b020e1b9c11181bb269e21de0de81b9004519f6aa794950352042c4c6845f089e26545f385ad17d11096456803d057e020c0a6865f0cc618ac12592d70336089c0b092bf0dce0dfc1c183fd06490afe32686770d9654ec285803d010625c43268677115a092c3f4953b05f2506426992bf021655dc27985e3090201a42bc898d0af6175c2f88425044e06340b086010eae1ca443b837f0cfa250431c8281057e159a43bc161043a114c48083210822159c19482af084621dc4c994271906328c66c8ce30ba633a24c9cc99196a31fc65885d3196521de43b88571326336c70e8c84932721c443e8875117a528c65f8cbd286a326a212c7e909e653ac0cd8453075a1d3c04884250dce08044ae895108a6108cb5a44bda1a212b4af64423922a108c4cb8c9b197a12f465f442588a6117c0d48425132618c418f8999932a265e48a8be70846168465f4993832e117c22982c3132a2f9c2d08992932b37a476a82db1c91264e4c9827f192a14d49374993994233fc21696b4884b10942d08c1518c630f49f98c48884b31946138c3318ea31ac2128c3e9127193448c803d0ee112f62489433112612f24c8d7132d1225c24c7caf70a72153c62f498d8bde54ea2cac595292d262e2d789898a9e125a4c3c5330221261623081650445260e124860892f7092c073822290671454419908292f3053438b8b4112eb553c1c14771a79e5b42295c52b0a9a14dc57c93cf18bd14ae6388afb0a6a4f3c63044df89be1dc4b92852a92e74df428949718c9a19e24b6c167033525ae23f896781d60bda02ec06100ba088a4b2c33b2ac1258e0ed822292b700e44ad48f98142088a41dc647066e00c4a81935511f220eca78496192c2258c0bf817b2101258e7b3817d1ea92586b5f8f7090c70ed460c8b0d07763072029c05310c501f6029807c8037014c00d458380a6160a4aec0532e1d256e029958292ab014c785400580a600124a8c053169125060298d5e8407014c101407f80a601fa3d3c0530f4d24fe02995309257014cb2c492980a65c3245cc0532e0d20c60298c2a902b014cb8f47cd80a64ba23e4c0532a691f16029953c8dcf014c9ab46bb80a6374a328c0530dcd182602994ae89c7014c271412580a60492188c0530621181e02987c88c0b014c66f460380a620c22afc05325e90cc602993428553014c154427b80a64b6a117c05325f9046e029811a823b014c08e422980a61f32111c053045d086e31c875681bf014c43184a08163014c345801a80a7014c058827b0c0e182425384b31bc63bfa058cf13044612a4029c0b101be1444029860526a23992029c27b0162037c02985112a9e12b413d8e991e0237c416d8f3280a702c406f80531e3a3c5c789863f043615bc787421b80a602c478e86d30a2237e413d8e991df216142bd8e27022e00ac40a856081bf02c4a9d827a81633bac304860704f6378c4b5408d8c56188c33b405380a6180c114821b0afa066a029c57904f63bac30181931c3e4b0c72880b102ea15c47738117271a2034458803104aa02346f783311dbe11dc30386092aee3b742c295110abe3a7c1ac8cd700a6037a301c6070c0615e47758bb30ea619442bc8eb50afa387c0be8579011a37bc1988edf0ae23b9c13d86070c1255dc76e8bad1dc502362b885791dce09ec05886070c1215f43288e1f011a1aec38b95770ea63b7475a858502fa2dda35dc6070c0619445d9808d8ae215e4773857d1c3e045c015808d08ee09ec0588229043605d40cd81352586203472888b104aa1fc4029c04d0ca215c42bc8ee704f61824abb8edd2a22014c3e2408d811e02344ae46059e560b6c70043318c0a182475c427b84f61aec4b28efe84f709ec1984815822e1b4c05888b911622054479895b02690cc635d89631b8107fe0bd81fe865f1444a23432d8a224b6213dc4b10972088e35d8ef882530d5413940b1844602c4b85833102521aec729412984f60cc435d81291c420d3c782427b84f60cb4198857b065d0cc6198832d04f6259c258857b0252375c1a78da08f8b3a7c6558e7886630cb413d8970865f1aec6e084b71db90cb613d83311c5e0cb435d8efe865b15ec4b3427b8162088c13d8327065a0cbc7538e2f023e07d401c929e865f0cb419786092aee25e4710432f8162088c13d83270c0e18240fa8039032647842bd8e9f0952378c750432d865a04a4097858101620c9ca9d85ef065d0cc60948f31069e3992197c5f108a504a6058879704460c9c4aa40b1865e02c44958e6481630cc419781290af21824058957712da0d243e28ec882530cc42bc857d0c1202c4abb898681630cc4197822304f60c9c11486030c0e086c30286090ea602c472189290bde15f42bc8e691cca0664728812909ee140c72b93371bb902c619882230ea60c9c11486030c0e086c495893f0afa0664058493f866215f4495822306621d4c11486030c0e086c0cc8dfe92570cc42be8ed3069238ba328c5791dd50cc6198832f1cda3b641a48f3112c238da198c3311da60cc41978e4b069e386c30486512aee3b242bd87c589523b1a3dbc05919551946198832f1c96) (ReplayFast.packedGroup 6 0x5e47b0817d1fa9282e7ee8f3902fa3d3a504c5bf1cd51e563ca8228940f3f747a14a05acde434a501cfdf1fd613dc7f14a0187fe077c22749ff8e6e1ccc0d149fd85c602d423182bb07fe0a0411149fb8d1a08a24fcc6212a4927de32892a493eb0ffc22449f187fe088a4f7c6eb0eed26e64dc89ef1f5a129c7d549ef895e12d491f49ed88c60a044bd49eba44a12d491a49e99e8640b4255902e8b2b018c2ca49e7848e07e24f2ce23026d278e58d84291655278696588fa93bb026423e82c093b7025c063417982fe05e486d49d79f6605e486149d3812e583a4e8c711139f1f943cc49cdaa6e14d459149cb83da078411149c7884a421a4e0d563086610d45e6417382e6088a4dfc247116926ee90c834f215d0136026925c937349347d884ab248126d631c82a8936706540c6892a934f06540c68222932f153c6604995868e44d24c8c11f004526360868105044524063e086928fdf02c410747b98d42266233ec45f063224ac011465985024c0a317c4532b7a0dfa2c2c45f088610043f787c48a173ba4586449186860d1c8b3442586860d1c8af44238c8e00c46f344038da653ba1c5c7c70f721d5a19bc42316190956051809f0f9906ee0dd8c650b5e2d920ddc5a10922317a047cb09161501361a790be802b55dc0dd804d00b215e44c6856f0af654ec28885e30a1600542eb8013002217c40e1954f066e0e2c2018255011e417c256906e84ab4a34256927e811f023c942914d05ae26cc1ff88ee811f023c23b84ad0b0a26d486b929b04aa00b408b86d30cb1100eabb9295095a4a1a1c5c425080618bc1c59159095a45221c5c995229e3fe41c5912907fe19f2212c42505b612b447782d907fe269a212d26f05b20b6c1ff9040866f10944c8833712020b6c8364991a112452c8aa899522c10cde514833707f6430c1a7926092034c9c20283ff07022404670853519e1109683b916505ae4c9c1ff925e802b26b4abb81bb00ae2644a9d85f10bc614442bd898d0af219344cf805900aa004c301810f010a06544d780152a9e0c0417d86cd05ee26e422989bd0652109448e8451120248e48cd82a122c924064808a7d208924768368877a52e0b6c8ad40158c9a06ec02c89ad0c06043c04281952aee015c4c8953b0a1617c42f1857b131a15e402a8013002a02144d7899f2a9e0c0417d86cd05ee26e422989bd065221dc2128b0d0c0210444cb9211230e0a8489540158c9a06ec02c89ad0c06043c0428195135e55dc02b89912a7617c42f185110af615bc4c68579133e015400980152a9e0c0417d86cd05ee26e448e89bb137b194419049bb88a626bc1948877161a18042088997134e26cc16d912f0806265489449b3895a494a4d3c9a72079247622989b1136621dc58687570e5218e4190891d132e5acc92d49b98c6e0e0c32889b787f20c9243bc73d084619e490e88770c6d26d68ae8403132a451a4d9c327246e0d141a08453225926c6838915f05b64a6a4d7d41b09a6197c33c49adaaee06ec02b89912a7617c42f18511131a53f40d4801100f2117c231954f0582113cb5a8be70b5e16844998bb68e57004c00a80110cde1caa29bc5370a6a364a4d5c537180526a64d485371cc126a666e854d19b5269e256904491df23bc4d3905f059a47124d3c2cf05b640524d2c5a91b0d267e365963893331a3427648ad88160b1a43bc321064a05341c1845f07fa1f12341d4fd106119560a6837c88eb09fc3eb83b71fea11b2228c4511af214e45a744518a9e5a0a212cc2318423064613879f15dd0b2620582c8857f117c1008228837706ec01e953b01060afc2f88579084a4d74331865502ea55dc4c6856f0af6144428584030c5e11d443b914f11de3fe48a6914921d21b4c31f802b07161a0c08b82570c3a44a44068451026a0fe48684877915a21dc4cac11708ea1a0c4cc84ad22be3ff44ca90ea93331a0c08b847521da40048b38995811e00ac369863f030922b68ac84ad22c121de8b284ad22b918be8aa9151095a4512201d087211212b484241bbaa760afc2f884250cbe06ec201866f161a263428885e3126e108c229851524be0b6c822451585b212f616b9076884716b42d38ce4880700f404182bf0cc619ec26981bb2a7622b42f88579084a4d7432e862b049655dc2408069131a15ec28885e30bae108c0c684bd089a117c2018330897b020c33d818d0cc6134cabb84f30c56092c25e8321063e06e422f89a4897b4d743178107097a117c43b8222897b19749a78331133206a2211c4f30e7a092c07b819b0c0208740b0832108a6104428a8423132e4794909925d107642fa211c4230979145628a89950846485228ad20121aa4a6441d9232897b2654256920e837700f4a9d88ad01060afc2f88579084a4d7432f86630c56092cabb898d0af6175c0dd92d70336058419084bc8377020c28a867b010606340dd83e28a2b063432f86630cba18ac2698755133e08a422f831f089a14524cfc62b04961f049a7899f0642049c4d2c1070445267e3e085150807041c2018222897b12f419bce55069e0cdc90441bb88c206ea4cec4490d76114a4cdc99b06860cac852499ba1660cdc8ec49958a5656b41db8ca70a6e327a4c9d0d522b60cdc900496ba0120a84819467d85aa43ea212c579115a00f4a9d82bf0c5e020c0a685f10cbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1143e08ac70dd1044e25a8112958f0b3c6b9810b09aa2b1656284b5097246f2562cf8509663e32374c2f90f8235cc02284d5059e4c548dc810b0dd11f0616181bb05f219bc3f480451b7e1274b1b86cb14ce2b143e086930c2a17a2562c7e90d96299c086866f093a1cb43ff80072aee0b64167867100a61b9c39580c303be12348d942c3808a0b0c197818095833eb42568fb2957b5abc8e84abba3960b2c92d4ab9a1fa0b4c8964a4b9496068a55ad0f505a64462556d0df05a643922e4d1ad0596485a0ddc045262a06ec16185c927a62ab451e8aa7059e2ad425784b923852ad67c384ad1f192ab65568ab39f9e4a142589296955b26b45568aafa28e12c48ad4aad859e470425891c8953b0b3c8d445c9808a06ec1618a9d0b922a7402281bb05861db425984b5262a167cad84aa986a6568a54ec1bb008a4c5454e804503760b0c3b693150dd12a966e4910e8b931db498a85c9097256c416791bc954313bc4ab4a9da37244ec1679274935b3e2c1678f6e8dd356c41678f8b096e47222e4cf85059e3daa161c10b008906eeb88804505f24d1a022c2c326665a9c02281bb04ba4d4495f80070ce219bc36686cb03021ffc2518dbf0e5a36ec1148a110b061ba42e4868d8d1a1dda0ddc2c3037613d249bc2810046046c0cd42c383760114338940924de19bc1618e911ce6016c99384b3045624dc70642c383760114338940924de55344778015094e08aa0ddc0450d9a1b2c17c8d731b7e299c0dd81cba6a2553c0c041bb85f21b2c36680451ae636fc53382610ce219bc0dd874f14220b0c3478229266626b40d48113039612cc55041bb85f21b2c36680451ae636fc5338a9d2d4e52549b69689154a06ec51eca3d251212e47e44a3d895a28f20ddd23522ba4a147e79297054e06ea552caa5154e0b6c554905d09723d22554c4ad095e29e2553d681097212b47b64aa5923a2a942588f6f05b63d32552d14705b6416a533c2610cde299c24e872d057d2a7600a8a9d0cde55a45508aa3954649a4256927a954712cc2539288954349d494284a912392a7633795690397072c537c9f105b635c425684b3209527c64f884ad096644da0e5c91d03960b6c82783798952416a0e5d5972275011617c81cb25a6553c32792bf2d4e001c0229413153a0de4537835529a219e2537d54f2d4e193c1d487370cf129a65348a6f17c610a45f94a9daa9e2a4eb5396e886f3072caa7935106f2242c1f38a93153a12d454fd225205a0b548d24a9da35240cc16a923495273e047d382d51e852886520867883970de40e584f5a4de111426241d194ee131415382a503a246020e5c37924de4c9c0e5801527a6224a1bcc2f906f24afc004971105890de654983790496044407296a7013a0984510418588e606121bcc2f91ae636fc1bc8a9309e92a6e7a682a320112a663478228952f3f541539164897b497c25e9164952b2ef45cb44f5ad4e35cc130971105860b14b0080110222324c3ff824f2cc25c4427a83e906260eac4ff864d030113d627a8a7507522ac44ff864d0a252a4e1bc82f9021e041c54989852e225572549c2f92e225672545ca8b1fe60b7488c4a919e863d9c16d8fa6951f0b5c81b4a8b85b20b6c81549eb85b648924f4d11f20661c7616d923486f30be46b98dbf2e220b14b0080110ffe0de4b538111049e092c48583e70e3a193433c8a41176629d238ec9eb13d20b6c88e437985f25c4416182c5037a117cb00921d1ae636fc36686cb021e0054acd82230a2623ec45a87cd031a3424a4a8a7514e208a435d8a2f080e0de438e8329066d2a1e63a931718a12a1622f83f904f60cc41bf440b88c205c439c8223081608a2541d717093a2d2ca684a819b225c5c9e34a7f97665984b8b8d9094f72d6c5af83c716d529e67b882db1e9d218e4318b0d07a2367a53bd6dd14ee0b54b664a779fe60b3c8074a75a4724c2489043a786b60d9c1d3401d803a1602538c65f0e7529be20d843517d529b64998b5894d310cc21f84271a35299e16182c10c525912532c7e70f31298e45c86510701271e216843908762fca212c9c7084a0d1486c4a0b844a085c0cd4a079416281a530c5ef08a503be10b822501de067c0cd80390101297e050958e94bb2d9c2d08b6494b70fe418f86312a49296634981a2946f114c51b844e94af1f1433b4a5581420b1a529d39129a1294661f875d18e9293e01f819c949b1f643a446498c8a1924ae791688ee710543b787728e3b192c45c871c949722e44948580836700fc0d94a498626113a522c7c30f6a1d5a4f5c9eb1f4d290e71592ee94831984b894a1188be08a41178a10947f05040114a3d895e3f523b6c76d147a3f042598fce947b12dc25c9274947712dc25c921e947348947d384ab245927c689f84a7229525464f88950946f0d4c20a4a358b52360a517c68f145d28ce09189bc946324ac0674a2f88020b0a516c415089d28ae26d883e8b2b165429082228bbf177c3bb4a2980a6128a513c7bb07fa0eaa3cac7910f2928963dd83fd074d288e22781d90891288609f8198943f0ea41d5835307d128761ff81e3089d27b617180b503be02fc4f64a1b8fca205250cc6b305c602d423187e90c7208a250bc3d9285d28561dc8c3894270e6c1144a118ede068a507cd6f0e6a068a506c59304451dce3b981a282f3) (ReplayFast.packedGroup 6 0x44b230acd750c2933ae31493770c1933a61338c4a906749dc19c91ec860b0c1465d8bd5086e335229dc04505f90fee1ca83fb0445021e29d80868567291c159443d922a20ca182c3051a6a10f45f64305885e0c12544d5731511338e1f2852699c307bc0f1822299bf1504b6c4ad38b022b4c2fb85658aca05ca66ec50f0a49272661a869913911a76131869c99b307ac0ef822299af187c9dc4a478246291a65fc78d0f8932f65ae83af16bd28161fd81e30899280e1e48e5893f7280c50284fb0a064322371c9fb0dc5218e60e8497184d1b8e5ba83cf19750c7e2c08d3d0b7e3a0a093d66d0dc6049c0918863063d32de34484ea996b0f241e183b117012a2689d8a891ff91c6638c8cc093f70f241e18b928d131a244fd4cb398b2153462b4bb1acee2ec429a8bba94f715549e7453b9992334429d8cce879b2bdc44943cb879629ec1e683d32c690f361e68c4e9963286c1f04cab902a5c22654c43f0866331a653c11f2d4932166428d72994718e42844ca1a95a252264fcd6b07c932666f58580939327244ea45318e5e14c264ac6290c4218c44b94ba18c52188433b494f9742253c5d24baf975e34e41e7948a990b52b49654a49870629241bf4c498d1e524462482c699071ef40ec8a36980b11041284c03a1aa41b40e69258941328242894b1b803a0cc24d5cc0513563032519c9df2dc927b62aa8528927727fc31a44738b0217442b6446f880211ba043ccbb1996333c0438b74857f1fa415f409582ca24ea028c47300a101fe04a807e8573024415c497b885a2c6a3d4c22714651dbe05c89ec8dd702443d4431b8ede0c6a35ac6eb1805137e35a84de9127224c00a470d88c625ea0b5c16b0e1927861ad83f90c461884aff82c680ff004403f4935886624d2298d6250a61061e048818686930d241a590b8929313bc4f044ff929249ec83b84ff252d3206404884698ff13b431893e694b301144638a5898fb0dfc376858080fb027403e4c6b813a02843e64c6987b2506a61dc5810bb615b2212c425246d06ee0dd851289db144c2eb84ec928f00244a349dfa58a277a5ebcc3b18d210c421b8bd6952b0f0c1e48b9c8e331c641e283c316cd1c665bc83cf184d0c3e6408719061d0f561ea8c6a94a7294c33c43d5952a0f3c1ea8d4698d7312c63983d316cd31a6660843d17dd30ee6078d49085e33c22e1c5f70b86160231ad6250c692f36494859a92fb59d42d985ad12f92f064da86af07152e6e62b957f18892c262d68d32948f049c11145d3949e4cbc2e980b4881f16bc03a8fa486370c6c2074a15948e488a49cc66f0fd21a9c49c49df97260edc5c149d99736487c254922888d3529423446ef97821bba4eacb091739272650a8b6c8ba7277c4e489d50ba627625e0cc3b086e107462146ef979a2f045e142b58dde0ad2398c7d70e6124263eb8e411211318e3e886f70e8531465cb85a91a7d3126203838084a7094c2cd4a59856a296261ec23f172530e631d8a6489f313e47a584f71ea113e628184f91f9530ae648827f1a052e862d085af17413086a0c94631a9d283e5078228983718ec1984bf388862fca60acd99049601744bd932c9817462489682a31f61302601f950a980f0dfc221832498070ff418f40bf817202fc011498388a6260c2254bf38ed61c6c532497987be25e25a0c14516812fae3b58a6497d30924061811097b72f6c15382a521c92f6e7b482a11eed27c65e889f10542462c8c284a9230505263ee8466827b052409e802293a7010c28889d2837306e429f4bd397a62b0656084b9095e49425e9cfb124b212c492641139b66044c7654bd1a4b249342549240976f2614ad1938e904b20942294197832e2edc15282a11b452ef67d29233096a488a5dbc1971b5a0a8c7224bada1ce3e825cdc4b3095a486a5c5c2a705423dea5b5ccb90cc258242514b598fd21b2c3a782be8d1b08a449485c50d192d4e127811096a327fc56340a7843a029c1414b4b938e2f4c21a8bda9693109c5e94b31883610cc5f244a59c6a129258dc41b08662f42585c38129660c92584cc51077a34121dccb6718960ee46194ad38b02078c2e185f682e7180c0b94a178626285a2efd32f1bf511be2ef844e879711bc56983c307962e6a569cad316192bde01e8ed095a70f541e88b7295a3029c34e81bd089d2b3e35995be959b18e415f486388be088a1dac3b510c51ba60f886e908a52ab655682cf05b245b2480c9011f1d2b2e08d81250b012b26227845306261052563c3a91db60eaa559cab31eca0b4c7b44ab3859e0b647c14aa783be0fec2274a8d85060a041f34a3d85b21f02516c36907d11ba61ae8a2c8c2b5ad454682d105ae440a2e3d06f22ba0b5c92d4515a002145482242f99ffa0b0e16c90408377171c27640458d96011408586e9262a06ec26a95b0837701140dd87e9021a0b0c17c866f1b7e1ffc24e9637147a004400980630e5a0afc30a804502161ba4533d3152b61293e52785c08f832a9c8a3915b09623dba374c04502161f0426a86e90ed924061658fb48f8306ec17c87c11b7e28f437480450d9619bc6df849d0e5a1ffc0318013002258dc3f482bf021a299c30ad4470186526430a81c30bd2240406f4a67aaee1db251ec7ff00221fa4b2a8a668f831f043748045021628f23e0c6e9008a042c55946e985f2)) (q (ReplayFast.packedGroup 6 0xf0c9698b9917022e5450d9463278e05c454a84e108761a644c19132875f2d9c1d98b5e8163192c05883af1dda309c5ad8c7f03522bbc0229639185209ec2a693d90f1a1a6461643af81620c841d7857f14210ece216937e875f192c3a68751075e231c1d98b670b422d942b88dbb099e087410a8225044e198406f8677041e1ac43d240b18c961d343a8948f064202c438c8197118e103c153826708f219bc68386df0f1a08040d186890d1e15e40af878b1565103ea4785792b610cae2cb8dda8643103c3fc82750cd60cac1908c2711563072190c7f904ea448419085c313e61f94add844b07f229da335d1210ff23e9438482670cc65c54022867686431fe413a91210352267c3878601247627cc40a834f0ca20c8408f90b4881f103c776832b0c0229141c592d3170a19ac5b385a116ca1cb411487e916be24245b4466b8b5e16a4632872d0452536c3f48c7519d231c421d823d0cd5103e1958601148a0e2c969880b170a099c5bc8b770e5a08a43f48b73081e24262a6891e90174b4c2d780750b523d9c1338ce50e5a536c3738b628f4b1a2441f466b8d321666b5687a50e61165e97192ad0b2e166433595b88d6f1adc890459f85c60bea207cced081e2dea195d48f0e1e0cac2cf948f170e11e2387c64b035244844cf827b0d6f48e416d82cf05b240d48d588a124290cae195859f808a231c337948f170a1b2c18f801b06a212e454e923486573bb4325867706561d642cf86f10d6d167e37885af189631c4387842d047a31d434c890886571d343a8820305f502c6a4787191a0a1fa446381970c961d343378d070dbe068c0588689152e0cacb8a859f1ee10cae133832b1a36202a51bc72d146d2dde2d085af16ed2ace8c0844b1565341e3a681970dcd11e6a4784791a0d346e3c587c08e33523c02287191a0b346c6828b8a9a373dc415290ed1a0b192c2fc4719808a341423c87190b5e2dec5b9870f0a9a1b0c5bf88f11a13221c2354d078c9633c633b8663230111e623c8ced0d321c3c67844798b5e1c3c23c4d05a91e099c022864b0cee19843e04b5d98fe2bba508cb5d16ce2b542a78a10998f1a643614b5da91e0cac5ae807115f10cae3a8864b03523dc44cf833d06860cac13d88b91f663d7c7cd83fd1d892d761e28c7f15e52846508843b262e2d7a2bfc04503521bc432587510e9a58e411487590afe1ade5b38b690a9a1adc508c70f16d91ade21d86990d6e4d34361457f808a192cb1c86770cc203dc29581810afe598a1d9c74d0ea2192c2d485af07663194619870302d61fdc9779463052e11fc7338a110ced0ebe0228eed0c9619dc3308cc316ce2d7c2d083af16ca4f1c5ae4cc3878a16bc6254cc18ff209d49c8870881f75b2491d92392d921fe413a912105b640d45e9957d216a0d3c5868c2716b603ec5774bd3808a19ea56bcad72e2a2f4a63fc54f00e23f325e9c54f1f990d1e7eb8345068e3dc49db8f5e970f099c5c2cf670972447a4ddc9bb0ead2d8e2d7807519da4eec6784af78c9a575251bc3c907622e142d08b868b1301149698417146e162454b8479079e331c34c8cc28b13309c6148589183928de9698a3725392b4e4058f70946f0114229844b146e0f241e18a950d322e6251bc045082e14540619523264e28dc1fc847b14d6280a555c5af079e330251ec5150ed928de5b68b6916ce2d8c5af8699048a1a94b544a1d9ece3e7c16c8fa6941b28f45e949bb8fd20c024c9ce4d22620d048b3495b937644622e3c4b905f1170e8909215069648ea2b2ca47064514ee815911905b6485a28ad47b2ad9139e2aa852288c731cc2a98afc810f553c043831f88c60bee29d82fa810f021402280870cf505ce9b18526810f021402282fd021e041c555959b2dde05cc1ed80870e1e2e8404685d9063e05c49e38dbb00b62bdcabb81030bde34f4293431f9a9e15b444985810be6256a043c17307b602146cd804505fa043c083810b1556566cb7783ad00d20c7c2298983043a05c41cc839505060c442f885db007a021c29386bd07ca0bda043c4e711f6021c6a9894f13250c7e0b983db010a011417e810f020e042c68285c3063e05c46dd82230b8e11ec6c8840526450c7e6a78d0483b34f9c18f4173810a043c0838aab2b360f8428a85f303b2341c22185d9038605cc39687948a2b0f8438b8085008a0bf408781071556341c1b4851515ee4ab42e1858105ee2874506451587c2341c1b48717010a366c02282fd021e041c0858aab2b365bbca568ad30e5a5a242cb9607043a00f42b285151332282451b4ad3810a011417e94ad112602140838d07021e2aac1f083690e2e366c085959b0aca31fc5694d0787c21c5c042804505fa043c0838aab1a0a016c57b92ad0b86020c17b8039070216043768405141b28340b94d059126021402282fd1b36042cacd94ad05f218546a98c9509d9266628985c51331171e1f082f70732260c30a45c3abbe35422b2c36907b6021402282fd021e041c08594b30b864ab4a49959b2ad252e42b245c3810a011417e959b295a1594a4882ef06611596042810702160114acd8ceb00ee4a8a28ac5810bee170c2b24131976204c44d544bd897a171c28a4d0386965a42026c04d225933fe61d844e99e733842274cef81d6183253ecacb27cd171e16e8a7c85f3171c17c82db05ba) (q (ReplayFast.packedGroup 6 0x1cbc50d83a709220874564417d85fa0ee49a8864d0bf20742067c0b1019e0d6c1dc84e108f629ac15792bf0012193c132825d082e01740d2817d058e328c22088a313be349c16f89d527fe1a7c30985cf05c105f605880cf06b60ee4270847b14d60abc1b9935104ca105c02e81a50d2211e44ef82df0d3627ec0be8b9888f302c4067835b0772138423d8a6b055e0dcc9a88265082e01740d2847905c22134425888311d2528c4ef8b9909e21b0a270c4e10162033c1ba8a450a170bec18080e705ed138605880cf273e1cbc1d396a70601033e05883b9019e0bf423d83b900ba46040f595b285fb08ac25b84c483d70a8415382db1e79033e3268ba10cee4bc438b848d0cc60dfc004867f03a1017633d805d0e2e02c202ec05d019e02c41c19351262a07ac32782650a1606941dc867b0cee19ac33082fd2622220442184b705590bf67798b990d3228e20f5d02d241a0b74912405d834a02c4193805d26a24afc98a864f06ea0d6c00481eb05fa19cc270867485fb02c4193805d26a24c541ba835b257e009439e81a50a16033c0f580090c9e2e8433b82c70cc20fac05883270afe48bc25b82fd1f2915fe91390b11b9247520f5ca9f177207ac2d682fd8c8a540c47b84b7111e3e9c48d8f4283d7477c8cf82d5203d017606780b10c3201740f586732a4a16140eb41eb81320e2c18f88a1150a09eca9294f50c620bb40efc57f1cdd017633d86190162017438b8a45017f0bec180810505ed017605887170cc61b241dc800d0c32033c18f80b106fe1804522812100ba023436f801300ca0184b26968927cd017617e81eb03be0c041788a4700ba02fa36fca492e1104862848a1b06021ca4adc812113191b2633d86190c9a0ee400680b10af207dc28889d31e461804b328a450c02111c65195410d251726345868f04f5065e55682a31569033e1dc80cf0dba14ec50e85c91742233c8c08b850546065a2e4c6dd0b922e1416782d9234517262e491228a772a2c29d8a8f224519ae4e887bb0a11033e36e850b077219ac3648ba103e200fc968934701ce297c04c80cf063e11ec0868fa309c62ec40298cdc8d9315ec36e8a3b06a119ae36e8619877229dc23d91810a960b6c5c245c382220c022cbc21f05ed161632585850ce9162652383248aff0dfc50d8c070602043452345758132033a285c5af034b069433d44e18b0a0b1a1dec2eb0779133ea9282f688f305e485b41a5834a11e45df8bbb0d320ee43b693510c9a33c2248c30105f6039c5f441a58162142423c8bbb0f76274420b844708862d5c5c78b97034a1f8471e80b70bde2e92242c00b180d11e61dc80b1092211e41e78d450e2e11e41e78d4902fa05fc39e84e109de1a647b08151257e133c1938fd923023dcc7e089530daa12a47ce8fc906ba1434480447989c211e46c980751f4e35142f885d710d230346c5888101ba210c16d82ac88f31cf438b84e109de0c9c23c850b216e1a6403a8fa91f423d6423580330909142e5d093510c9a258433b866323020b6c167854b212a075ca9244798e7a1c5c27084ef064e054495f84cf08f21a6403a8b851f523e84134846b090b4ecc24244cf8c9a15d433b86630cc2460426786991349138699f847902f2054495f91810cc619dc326876c8923142439685ef129e28d434d8479079e314223cc0751f4d11ae37f86190df110b69f3800b194e23221dcd6c9016210b41dc846b0b4211e45b2854d0e5a14245b68cc711e234245af44798b5e0ee2235cb690b4a319c396850918f230d462695671df63314977846b1882348c636830310fa06bc9a443b9885a2d9c0be817f18e202c42d48c650e5a142463a86991ec20ee4625814f1df610d4ae8443b8d321f4cb3d442d816210b42d085af16d22d942a6872d0a122db466388f12a2e2d7a216c0b116ce31c42d48c650e5a142463a8c4b0d323e9c11e963f0972103e44188eb198d0f0e0a88a3e877b1fdc9b443b3a8ba1e144688207118a4f3208ec10502390ec615e82fa875f280c65e438b85de59521a3ccb5068e2dcc1db8b70868f0f3c1de8c9a864344041699130847f2e2c569419785b245e207dc0e705f502c605883212d9203ec5868c2716b61f6c11f861111ba221c73e8c1c81f702c41e580b106425b240cb87f901f609d42e1432181620c842858346864302c4190834787963302190c26701620f2c9698b84832f02c40cb96c9079606a43fc867b243a4f0433c86cd197d065e05883cb291e065c0588cc1176625f433d9711243a4f0432586cd0d961e3450740b1871602c47768c2716b60c84614804516b90c862a693d90d321a6c61685ef183d02c61c580b106420ec41d780b106420e2c1d8834700e20f149698993148a18045018af3143616221d8ccc316ce16845b2872d0eae536c3f48b6d16be2da421d854d27f90e2e05892d3148a1804190838b07620f0c5bc83b3008a2b5a1d9cb7b07661534153915a878701d41de83b3008a1fa440a8fcd1606153c65243b39ee22e2c5d08a9705b60b3c7a788cf1f190ec65558b7916ee1cb43ab94db16fe2dcc21a93fd0fd215345bd438b81624b4c1c58a450c020c8413383b109220d1c84482a50ae615ec876832b2b250ec61e483c307661fa45cb85a10fca2a5421d83c907862e641d886c915b10ece1148815146d0ec61e482670762) (ReplayFast.packedGroup 6 0x4c9a06dc05d016200940a882e1012e06a498a81e900c31c5c12f8601148a05f4030402585c2025c02e80b106a205040af80db04ba4afc36e864f06ea0d6c0128a6b174219dc65186612b82272418c82a51f7e3d7c7eb81791f350c668c99091233a45dc0bcc64126a9036e058805d012e0b841a8814102be08fc3b683272b62036c321965d05b620e4829888f06f64c120afc4bd0cd6057c36e831924be05e45b6843516bd0c6618c94c2828302c402e809705c20d441939315047e050453383871faa0e9c7df43878162025c170805d02820d4498a8a67174208fc19380290eda0b3cb2e83a9237a20d48c993472a4a20f402782e307f20a3c1c391f087530c9c98a823f074f255c1bdc4170d3645f20a0c351262a08fc3358a67147a4c540a08327154105060a0913e86a33e9491187f9095619dc330922a864302dc0598adc8633281c16e89d685c3025c33d415f82be0b8416e8fd5054a466a170cfb3054a462a0afcf4f054a402a0a0c15f24f5048e35e82e0812f050404b87e9008a231c02e81a9016219c449c86cb05320c649a89327097a1724347857b102a2a141bf894100160064091848d058217bc1768cf2853305449938299273e0dd430088148633025c0588045118e24e4338866f02821fa402e81a906324afc003818109461cb43ab85c906ea0a6218cc4ff0c6201145de9327123a08fc4b982fd98ae153c57a4141812e1fa402288c7016219bc33889390d964c5431887170c0220540a04097812e4d44327867905a319840c0429985320bf48e882d124bd0bf616e82d523690a6680d907705a6411204bc05d012e0544993809702a2011402e939103d219340c089270f15080e8ad9297059e47220f4c1e9157a0b6416791b483d30c848b2409780ba025c0f482fb008a231c3669711243a19349e9891d034652b432f82030d6e08fc4c741e980ba025c02281a92e222ef499384bd123a297c11f890b07aa2cecad8876d28c6153c33082db14522b5450381e904a1025e02e80b105f6025c14c42e181e60bda04bc0430d66011446386cd2e22487432681a30cbe080c35b890b0ca624ec1d483a501d6025c04c82150c0d0a6617d86b3008a01740d480b12e222ef448582e10302518c14c968d0cc20bdc52f8a2885c3242c0c0893d099e0a66a31822526761cdc1d4415f85b24912090c5810b225a8a02ec05d024251fc9a8815e80bb048402e8bb282a30bac17d40cf8a4e0bea02ec05d019e192c0908045118e5c4433c86870cc2567a067c0cf024205445d9971112164b8cb309463179e1e2a0a8c0cf02422ecc0a883bd28c6242a0a8c4c5097249ba067c0cf00ba048402280b102a20a6451d96c90c9a4e4425c8fa285330d4450e9525013251040eb40cf80ba27a429d8a770d961b3418f8121008a0544b6480cf04521004517949112224d8c29380110a9646043ff82db0f81033e5d996c914ee231c34387390c9a033c0ecc4b317590546b88812181621c5c02e87e901621d5c394872d02424d4495f93150dba0024005842d03b20b82090c05d0fd21d5c3948a450c0220540588045118e24e4338866f02420506022829907060dec0a0814f02a20c949bd89db08250a66022829906fe249c34983f9065e31f214cc045029e0544a2080cd25a2137452c412180ba1fa43ab872d05322914300881502420bf40f881a485fb01743f487570e5a0a643948a450c022054338866f016207c40e8937d05fa0dfc0eb832518fa002c24685ef05bd0bf62bd819705c323ec4a741f1a55a033c47784ad24dd048602e80b102421c5c9a887e901621d5c95f93150dba1ca43968009001610b40ec9031129d04860588717024106ce14f95b905360bc466c8e5c832f15ec289412180ba1fa43ab872d05321ca45228601102a02c402288c7127219bc09081f107060dec0a0814f02a20c940d98a1d230214ec9688196853329742d785a918c907c63f487570e5a1ca45228601102a02c402288c7127219bc14c837f008a0b84b8484a305f63e8ca568b2d085a12242f8844f063207c2170c007002607c4220832485331fa440a866f0282053c0a881f1889e06cc0f5c2fb03bf0af467741b3808a5c2414d8e5d057a29da090c7e90eae1cb43948a450c02205433880450cd617bc223894f019a5b7c2bd84850919033e175829880bb017433d40bf99260bacaaf405d81621c5c05880bf0cd6033c98a805d07720c7c52283830242142c0f9837b0706047c048803f0132008c5ed92d1021a29a4202857b03d5048605f82fb0cc602c4067931506f60e0c01f831f0602043409092ad0cee1934506876c82430a541cf892b0a6102fe06783b901621c5c18f8601148a06cc0309315063e02fc17d8a8505da549431881de80c34c541bf8a450c02198c09081f70dbe018472e8aa7131906ce006831f007e07c40a081b301324b446048023021a14442f78a0103d7014c0c041b3801a1804522850b02fb0504331847b27c600fc180817d0176008c032818082fb07c40d9964d0dd2286c14f40cf819e0ee402e817d0c2a11ec0d2d18117b607ac16e8f3b054a3fb2067c0cf02fb4d44327867702bf19840af40cf87720174067817d08f646040f595b301621c5c3268261016206941fc8ba119460b7e2f8844e834b02c42bd837e82fb033c058817d06ea1804522850b273e)))) (q (q (ReplayFast.packedGroup 6 0x46441518fbc88f3239c4af4409844610242b2428385060eaa239c0ef00ea1bba203c4072c7d10b6b9592e307c51036048831b081a11fc2cb44139f7e464c151913e880f4f7436143d58b024bb421e43bda95a4ab409143b987b2021a026c04d1a06457c1a69086875f0284456422d8d1e101c11689408753549c10643a7966234545f643a38746352421f8bee874710d42198c0e870f090c492437b9ad2169c6ac43758d3e1bf214bcbd70a9e0a5a04ec09d11f10d8e167909886b7031405e828086a324ac6694347823e24fa190c99716090c6641f84e701e2128a010c7d500424d2a173c40703a10b861908bc5015e2bd2168c7e9008a231c15f893e857b01c45af423f847e49ba15ac045118e0ad2152c1f328590a66579957f15f10a5e587969915c509be1378a992a490a562a2854115f108fe11584b50989029e11280a6844f278c21a8b2b08362c7a10ccc07070504862c08593024107c619286ed1bf9076652081a30d0e2f320d9cfb109fa3eaa0d2c4a30212017c26c883e82f30d1c1d794f681df24cc5368b9d083a2e42033d2ad052e05c4252828280bb4df43029362804b019c012813300ba4d4418f802500ce1fac6cd94cf0bce0bec1808215042e0cbc077866f0c9a267c30a853b05d6006c0d285870af60ebc1c194f680bb017417d82e3016a00940338d9b060206cc96995051de24afc49c94d9001618c40bc41b380ce00946cd94cf042e08542f3805d0fd603be2f283010cde1b2c17d82e3016a0c7c229844f1272229c15e860d036607c414c405d81de4afc00586dd25a60bec17180b5063e019c0128d9b299e0c0410a82170cde24e431881d905c602d402e83630e264e7a0ecd4d902f31cb423940ef804a019c10c82fb05c602d418f8d9b299e179c1808215019a1b2c30a853b05d605e42c3869111f628ca06dcd9b0601019e01280ef00ce036cb028b5306010746347877680cf009417d80ef00ce089c1804067804a0bec18f80670fda1b2c967821703a24afc3278009272219e417b94910f89074607784f504325c4401287ed259e085417d82e3016a03bc03382eb03a2242c5588a1f074627fc1fc864d26c623ea0e8c02505f60bac10c87ed259e08542f3804501de0c7c03389e914ea179422783f908020e8c3e286790c9a5b7c0ec8af5188a31746188c5b16c21f5c2ce40ef80ce009433d80450bc65612033c09101de0bec9ac81d1004a093406d822302c62614b8496a105ee019c30b85c2844f039c5a942198bc60092077cbd3004a179c01280ef0dba15ec2f185d1019a185429d83e524d503be18080ef004a178c066821925a60f2c29d4219804a1fb42e892cf042a0df41c193510c9e288464c40ef8c9600943f6831f0d9622e42bc80912e220b440d140b193fa1122033c0db033a07a404c824b149d009601280ef01620c049b681670496019c0e880db26b203dc0be85288163086401280db0496044410c8025114a4db40b3849f0496019cb0580b10ba602eca2381808037098400d421981de0c020e8c219044e067a077c045118e019c012819d0d9603bc26981d1052a0bea077c025033a02c406d8067047e1b2c02286dd054a03bc9568529131e49ba152c02500ce067405880db047e1b2c18f8045118e19bc07781d12b7200442af423f8d960c7c02288c70fd205e40f485c90d1e1a440cb857b1246205447d883f18aa30c457a8c570f3e314a0f4c261007e026413782810abd019e33d8025033a036c365806705f60bdc9c8864d03d20a5411f8ddb030108fe3318d99008a231c36586cd063e1b749778a430e724f1c3739717029a04fc49f8e35144a18520f4d3910c9a050e956818080cf054403340db842e4f22033c045004a067436e80b100ce474ca31938f26f637ec06d84bc80cf009402288c7033a1b740588067048e050c2ef85c1013207a2033c02505f65c449d78045118e067436e80b126f607a40a683b50a7627a42248453057604fc6fd81670bde019c59641e994ea2474b6a854f02832bc457e40b1804a067436e82fb001a02c418f93590282198c9c282eb182a3664180819f0ce2091c0e880651cba18540c092f1029a29820e8c7e92e1232ac9d1860104020d920a0c025033a051c0a041798fd219bc353801b0ead03be077804501ee142a077c2fb060203bc0d44141804a0c7c0ce86dd016205040d281d102f2092c17d82ed029a11240a589fc82f30bec1778025033a02c400683010ce219bc0a6817882830bec01f81e9008a229412580e701ee05020f4c2fb060203bc96881a98d960bda0d2c1a50a7505f63308a2881ef29143259638816300940ce86dd05f602c417593910c9a0b9c01280b10cc636649c8864d063e067433d82fb008a03bc2af809b0f160602058c67b008a00940ce86dd05f603bc36582f71f46460405889af23a64e3c326937b01ee069406dc35d1c6502c6012819d0af600940ce86dd1f46036c05883b503b105e62248453057a2f020a0c4e30a1503de5d6854b05b612d47b340b1adc6009204bd4ad05f5018629480f12825017638285c90c190096012935105c2025c02e81a9016203dc0a881e900c24c9a07bc0250c9a4d44170809700ba02c406d81410e2e291433b8661060203dc295891c82bf1f140d14141865e009206dc23f0e1100960128151012e017433180db22fe) (ReplayFast.packedGroup 6 0x1e1a24ed2b901f912360428024891708a41cb895c81d7098414082c7058a03ac4aa44858676559219ac36906691016005801301010a6e1cd829a87ab31344558c70823b007408e4047808e0b9a19ec68f05890c6e193895685cf193424642c997fa15345fd4131803a011409842238a66353421f8bf080f30e5403c82228573122c02542b38ca20b9c11442779b960f92125c5910cd21b9439d41dd83ba12120efd3fd1975028624e86650cd202820dfc4f90ad102d666f8cb28147028c05a851a8143028428d868f059106c66148543183d05ce0b983bc834319240d0414b84be01940114111a39a0b3c8af40e385ba3da205ac5cd09d501ee1798a1280f3028420287fd0ac90076071810b01c601e4125801d028e01ec15c85db016a25b40228107033617cc2f8814b04ba04420a5c045003a17c42f3814b04c206fa0a5c01d016a051c2ed85f10be6092c0cd80e3020e01e403d82b912da0114088c28102ca058417d84f10cf6165c2b5844b13fa077c2b340b581c6063400e824b020e0c7c11182fb016a06c2071c01d028e1ae4088401d803a042c071412da5920c6a071c0e3004904964e3860681c7038c0c5824b003a052c349812d05f605340c081250ae610b2092c10901cb143c29340e3825a092ca6e819902c602c6a798180803b04940588091003a089407180e5027e041c9cb401d8162049412588a50a7e01ec048801d08c224dc4c280a102ca066c0a692bd0c29007629f807b024a2294058812d04960cf49ae948704ee05341be85810c46066c6538e7102ce007415982fa867b14fc09288a501620244125804507aa18dc0b38b89033615dc9af87c30f8e0cf428546378162011431b89790cf518de09288a50a7e0bec125807b0162024418f893709e204b402282f90c2a14ec05283b50a26366c6a943d58a7e049445280b104960f540b3819b01220c7c31b43d5824a02c4abd8125114a14fc0588091063e0f5431bc33d0c290f5629f8125114a0bec125807b0162024418f893709e2378c0968acb008a066c1ea8581003a087497686870cf6366c4d48bd08c4f266c3d6422b91de4c9c254822a8373292422940b18a7e01ec03c81b9024a04b41258045020e0c7c3e6898504460584058867b0ad71c5c522954f011a5c2431b89b70a1513c627880a5077902c64c2845301624bb444f4421808a108229fc125004906fe55f926e837304940dc821d049653a20dccda908920bec0dc80b585c602d2092c31f0222189c048818d032604b4022867b0ea616040df874f07ba02341258107024a2b2c32e95df2b2a15b2092c12d0b0206fc1258045020e0494565822325d615ac29f4627822206340c9812d04960114b7c867b0892114c1ee874f08be227c3ca92ed0d2e58e44128627037110868a18d5286931d4c58d41bd88420d22096c045037a04b233acde32ad21cd49af412d825a0092299c43508663042058c2fb01622092096c6a700f601e40c6867d025a1a7433a412d8d4e01ec125867d028e06342f88e0d0c4e06c42b7812d0a661b2618f82228b3f167c05a46a78cfa1a9c0a386b984960664375876f05f51ade18f8cd88acf13942b346a7925a19f22cbc2811b3211ec31484e50b2d1a4e18f8a308cfb15ec33e467f866219ea18dc31b0345044612580fb81f6044233ec67d0122092c33f86a7008622bc05d94468d0f10f420883488cfb0114343824b0cfe06649ad86930d4e010c64186b7017619f414046b7808a4b6430f8d990a151a9e33f8a928d27092c1308a93008602644574687849619fca0e935b130a344402283e308a611243f2876b0c9a295a33fc045037b19340de467d84be142a092c07b00f2092c08382fb024a088c29f856d014218ac14f89668ceb1c3417d456b8142142a0dfc24b0ad606fc29f41bdabaa224a0dcc1bd037119ae0b281988ccf35cc30a4653a5e60e5c6b54619883610d46214613859e46c227ec4fd1ea118361698f848ad33f047dd84fb1e8d094e00c856904a5181e6548b4a8c0b3ff4838834f1fc9177e21a8730863b0c744de45d384824fdc07c44399976578c667433d98d604fa194c33d08720ca422f8650813f027c4f645958ce2165219ed4a90679034673d80d08b9f1f5cb7f42f58d160bd2131c2631321170e46380451301165e0088ad0851b0cec146442b885653ca2cac7e91599164e131867c8b0b5b5cb6a457f8f8e165221cc33d2b0e0ca2210c43912f610845f1455f871608a22a5d4bb2c5114c6a5b8b0a8a5708b411444ff99c6048a204d58d164d0d3635e80f308110d264bd8b4919590d060598ade85eb0bd4b00433f99aa32ec20f8cae867b0d2419e833f132a420a19fc341067e42321a4c95b069244941a690808687090cb01433d86860cf41a290c689eb0f441df8b12883b5a7c5708b1f083a2bb2278c83f0a4a1ae425140f18a4e32e4078402d805a00ac0188ffc805b421c0168fe489cf0e5c1fe822889c7127c29444e1906644ea18ec45f063913765da85ad0b5e2ea20bbc023093e28aa068c8c702ee0342267c687278912b6a2e8d8886670ccc85f925d0676479219ac3571ad503c6292852301e2199a199c333214a0d34902433386660cd486c44ab843e085c0fc44098812146c11144a58a9e153457d449989324f1a24fc0ed0ff5124645483e2890b062c111447fa276)) (q (ReplayFast.packedGroup 6 0xd3c36988b725ed131e38589f6822f087c08b42538016094a116c7b1045907a600e81e880ff0c7c03f44bb8f861a9a076c0ed1d25125607b8084892700fc063834383ca0c7c4b1411d863e047212fc2450c16349c00e834280cf097c03343198aaa0c62215c4011509032600e80c88793014c21541838792060a1a8c31f06a1120e33096c0845b1ef4116409f89d6027c272441d803a0f821ebc85105c90ec63338512826304c44d443838a6e35ec2a68d788223044494d4377805200c47ae4373883a153c5f3436186c21f843eb8d6c86c334c43e98d34827b0e0c09e938886230cc401242ff81ee19d2047c08f0a72153c66d42f785ee09cc1b0836d06e60ddc32a938700490bde0a7827284431fa43ab41a9860206a417d4137806604dc9a9930483bf091c0cd819d062207220ccd52514aa07e2093c1df199d03d6123801d08be06d40a38127033225540cd86030e9e157c46382bf0d621acc4a380f4824f051c00e88c7024e06745ac855e824f08840a38225024e091c78f81b5003a06349ea8601148a0ec420a82f705fe1ea21d8c127031a291400e88c706020ec42ca4221824e051c2208b4107be25d2093c147036a117c123801d0ea6067409382212965049e0a382470ea6066c78f8225024e06d400e88c707ae19bc18043d78c96117c3f7877286230074463803706b655c2110c0371061087617682fa8363007446383110b8106b629182f50a490576123850f2965045e10e822112a103fe18f892880db191437e4051a95a13b2010c2fb0d2e0aec18987c30f7a58aa001c6dd000617cc6164003983e06c4123801d15de15140a382430c1e235445e800300422c3446888c500a2308c390854700d9014660f8247003a2bbc0a387d50dbe5372010cf1f18321c5435c8c22800707140ba86d90006204c47b880d183e007457785450362090c30788d311ea051c2ab811700da0084586972b184615642f98c2d0faa1d6c2b186f10df6160431e931925b2383420b9474804306c460f801d15de151436c806d022e07140ba8003101a22c4121860f11aa23fc0a382470fb600842b086d30dad00860d88c1f003a2bbc36c806d138a270c028802080db176c612405182ba08143ed8117038a05d4001880d0a8a090c30788d1118a235447f805109061fc426494050b961d02028c58b0c1e235444a84ba80431c843ed86d9022e07140ba8003101e21bc4068c1f003a2bbc2a281b10486183c46b880711a6227446a88ff117a23742fd89c51386163c24a80210bc230940d680b32576141c07f806d00a100860e281750db2000c40688b107ae4b7c01043d7985a307c00e8aef0a8a06c4121860f11aa22f4390858f092612543ed86d9022e07140ba8003101e21bc40688d3113a23fc46e85fb138a270c2ac81ad00421bd430e84c70d2a14120d6c4830fe21d2406a81ad07ae20b236fc06925751b660a38c1f003a2bbc2a281b121a91b5e36b85590e8a308c1d6896c804307140ba8003101a045c60f81b1003a2bbc1218c2d0ac61b6401045639162158c3ad80218d3e00820d8c1b1161a16b436ec5e7184d06c660f81b1008a2bbc2a285e7184e16bc2d08b5b1846091c0a386b992da30741d9c3ad123d06c62f98c2d185206c42f38c270b5e16845ad8c23003a091c0a3872d02ce5cac57794dd2932155c12180690766309214dc66305351a9e3d9839706390f463ee83d12b4d1a7604887111871181e10b82250c0d1a5e00c80090576259a349c193010d1a1e07b969a8a9703dc180411d823a152a09dc01d027652ea041c6cb09c50206040801d010519f64d993828ceb3a2c4494669806e56644a388ed106110262048d2e85131ecc144466587d257a41f3415f8f261e3445c815e8c930114246463780e22bd2303c0390335173612192b08b9700cc3228eb28b2f03dc2b5c03b2d35069602288c70d9a1934330892903461a242c884a3034a541a2b4c045118e1d3c60d82bf0895159e33a90028abf0074180451d8daa04544f2446182b216a4a8043cd875a12321d2c23b00e216cc3ee83d32df6578219ec0d926ce147440041d780d200920bcc0a50c29043e08787df2bdd043e63887d918e5041e19e822881ef007404383a5003a03dcabb8d4f0936020c01c80450cf657543258e4f0cc20f3408781070216248c3f282fb255a0074091817303ae05e43fc84612dea1602253c4a7223511863048983024a0be4259920c874b007407b95771a9e126c0418039008a57543258e4f0cf62e84acd810f02161184610946302e2149c6498977074a4bbc49185f10fca29245028614874b13ac2e58dba81ef0e9400e83cd01ee146c4ec44a793d640b21d2c0f7003a0f340438a14862f129c91540f781ee00742af8ab1003a043c07b855f074a0c5ca67894e874b4f1c5194317875a159c5228601021e157c07b801d079a041c08580452a9e28cc29993c70f4e1cbc50d9327097a11ec1d283f906ba0c5c67f456781ee157c00e8ab101ee157c00e87170a65157e085801d079a03dc08782fb295a3284aa78bd3299e49bc00e8045175d14fea48855e8a671b8c6228b61078a307a07bc01d01ee0f3408585332b3613b2299c0451741146e00e808681ef007404381070a52011407b867a8a17142c697823d1749142e1228c3c89f320dc47386fb2a061b4c8ff44f18fae) (q (ReplayFast.packedGroup 6 0xc7c00d4595863e17222c5c31f196d160e18f8ce08aeb0c7c3444561863e306a2acc31f14c5155618f868c8a8f0c7c3ca4537863e26fa295c31f1369147618f898c81bf0c7c06f4053863e014a03ec31f00f913c618f858287930c7c1e444c7863e250225dc31f127d129618f892a88e30c7c45c445f863e22d221fc31f0f99109e18f87c888230c7c3e243f1863e1b9a1f7c31f0f950fb618f865087030c7c3014331863e0cc2154c31f055109ee18f827a82370c7c08d4229863e08a21b7c1a717b10d9e4e6854f2a6d0d9602d940686bf129457c855118e10d561af84d327460f7400e836706aa0d943a8819d063e1014191893f159e02321b3c4d30e5e00744639385057e0c021afc97927460d7c1aac72f07ba00744dd428b8d0a0a2a1a3d5d503010c4618f831083cf2e4c0378c4483bb354c0228b2c823f0c7c1b4821d023e0bd41f183e903ba27d44c2411f863e0da434982610e9e1d5419885690a7e100445083010012006422481e7130d03be53c8fd480f30c7c08f8357097601e43aa8355020e14ac198834701de0e54513435585de0bea077c31f0eaa0d5c19883470ed60c7c1ab811f0976131c1a38653056501e61ab811f09760bd403c835707c501e618f839500f202749d782ed01de1b3433942f583220fa2168c31f0d960b4211ac235046e0ad65c9801d16410a6e3528d28851b1af46a94279863e19a2137c03d0d0d096e015827884b30e04015837c842300ac9f841ada95a35cc0d640618d6252b403041d59bb605ac0a541cb83aa42ec0e582ff1eb5072e0e590be83ab42fc25990c2820f0c7c64982eb00220a6c08341cd8d7609ba0e5c4b92185071e35884831e5904d63ad887f11ea1a642784113805609ca077c31f05ea041a050c5372d7901b601592d280d701cc03a8ada80570284024802b2a9e1db2015c3270a8e072c09a863f00d61dfc9a8802b01de2562015c3270a8e072c03681350c7e01ac3bf8113262a18fc01590528367011400e8b6880571dfc0154137abbe115209ac137026a01ac050836f00924c5416e9056826f04d41b7935124f904d6036836f096e12d494c406b86de0d9c0359351249201b425b926080d70c9c1b38547039601b409a93510b16071c03581b3248101ae36a8027022a140c48d8559050e04dc445888d0efa216c4738965090a540c238806b2bb20964a5041c7a6a201b41b39247096a496a09ac367026a4c5482341bf896e496209ac3670a8e01b409a817b262a411209ac32706ce151c05081cb022a01b431f80272a9e06fc3308135102623dca81873d28fd06fe02489b8836701b4050836709720124922406d8a8e072c08a80a12a9e0d9c1aa836f064e0eb402481bf00da3edc6da8db10b163eac0d982af01163d142aa84111f5e071415a408b806611c436a81150a06156448d8287026e1df43bd888b111a08cc0e3885b11ce2594242950302ae5164391887510f221cc43582110f5e0e440458681051906ceaa780a100920d9c0368fab037e0dbc7db8547064e072c36a84710b1636c46da811504b60eb47c1868503664b9c143813711162234119885b0c3a239c4b284850dfa055c1f883ef0efa073416a81d4839b1c94411881f10d6237c32b8390836706fc1b3806d2a9e028402481b280db553c1b785470142072c0df81cd00d90ad627b813680db01b41698f9080db012419386d50c7e1dfc306803312b20b4c015806d038a3cfc47b8041111e575c8098f88839b06fc05080490a8e072c08a954f06de0c9c1f68fc30c824c547a981cd05690fb60df81cb064e1b5431f877f07da23cc37e43ed837e028402481cb2a9e151c42d848507d615841f682dd1e8d0fb63bf842712b106fe05080490396553c2a3836706de3f647da8fc107da3e3c22f88db101a204442d88b1111a121497383eb0ac206fc1f2812d0b6a4b7c7e943ed86de553c7ec8547014201247e081cb0daa0d9c7da832707da1214430885b102623cc46d843f00d9117e0e281cd1ea210460208574856b140c09b402b8056073428e41cbaa9e0d540e583671f264c542ca41cb81420d5402481cb096a12e48f841cb86aa02840249201096e47b2096c5bf07c9044e0bd8027099103be3bf86d50dfa23cc42d84270909028608983670b82193c0e586610cf21a743a787e907be0114aa7835504ba17c42f180ef08be080420882bf025a08bc50c87cb056a0282089d35102250db60b982fa82274c541b381cb0c9e198433c85c10e9e1fa4aa7836d04ba1b2c28981130d12292a2e0c1cb0cc245fa077c0ef08e62f9c1b985af1f99104610084108b2b3d0416e8f9c8b1718fc322924681d7015472e80eb0351146e28d83008ac7021c0ca92ce8ac327e4989454786da151c2b090cf21b64d4425490cc8ac30db42a390db0b2e3d8425c90d68ab318fc37e93b3123515563488c9f2a49151e1b683670a8e4d4485d954f1eb612d485f454786da0b749a88547262a3f7a2a3d31506da0b742a384b71fd1151e16e836d2a9e4c5479c45378a6e0b643094537a1f20b4c8934525957645721b1d0d706c6421a1bbc377210e009c7b740e39e76038c7b945079a3a05cc64545058a225612265c6430995139604c930a899722c434f84ca8993045436a8e308193059c49580c886eb0d3c31f86d325be22c44798374806320dc47388390062) (ReplayFast.packedGroup 6 0xc5e27b8a7503ae3e9491980370d0e0c5a27ac133167113ce009970889af125401244d5834e24d222cc417122a0964586445780d618dc5b04455a69e10421fec04515ed0f7635896d0879b08a41fe84ba878332c41f4425d864e21720a0c14109ea09720b5c4d50086193448c83a508aa20fc24193d3118e05aa1ddc6192ad505ae0b5849e876f197c1f843a59232148a1a3c45b08ae116467b433d867a0a84887913b22be135c843433da2ea464484784d72331097657e8b29076e2c620b4c51311f601ba005c3f92a4a026452d863104ba0c8cad18565001605a428e8930859309fc48787ab072109b63a685750111096e327825b068d08be01f811b0295076602283cc8207011404286cb0f760c4206dc045118e30e206ac159047601c4117406f81aa040c0ec804515ca09b45aa823b01b62fdc2d58bc500de503c40c888110362fb2136c1d901aa09b45e280db17ee1c840228ae507a22fb2136c1d901b62fdc06a85a30ab9040e5f6894501a9036e06a8bed01b60f4c0818b5481b7035406d8bfb0b5a2fb4a3289890592011457240db81aa2fb43ee80db17ba1ce40b8873d04da2d542d9823d07a611b4440887d1032210c43881d9008a1fb45728071074a441429c820517ea1ac41148759178a0aac13e8d91158e0c0c5f283a707e5076606a873d0cf5036e06a80db16aa007457281d9178a145c2ae41d981b62d5400e8ae501aa1c8c5fe855117da09b41dd944517f5036e06a87230b660f0406d8bfd149a241c443851917d9036e06a80db0fba2fb206dc0d5008a167457240d581aa036c30582c917da0cf40ec8b5501b6125c1e78bc4867b036c0ec85af16a907662af80d581aa07645fa86b117da011457280db17fe26842a78989262e0e9c15f8bc50e5e0edc5ee40d597da0cf406d8bff0b5e16845aa80d517ed0cf65f6804515ca036c1d6854f131615f45aa41d9808a2b9406d8bed178a036429e87e30c5a2d540398ed7083216840818bf681b72ffc5fd813316aa036c0228ae500e2179460081d917ea14e406c8bc517da1f5c1e795e083b304cc5aa87eb0c2e1ac410a821717da0834294848f134219c45e283cf0c262fdc396857503b108be29c833c81b72ffc06d8bfa82070eb400e8ae501aa2ffc13683bb078e2fec5ee8bd50a9e16b439c8a17074e4c5a06ac01d15ca231c39684f32e5603543f487570dc217a41178103074e09343628bfa84db58142af40d597fa04cc00e8ae5134609b41d683df07ba1d8c5e28bd501aa2f72136cbfb0b162374443801d15ca13cc247855317ea268439687e12dce0e9c2cb87e50ed609b449145978482173c600458b803a2b948bd8bfa8aa7154c12087e101b21a94933457dac0a247c5fd455dac0a2fea0a9c21302a513deaa780248527196c1494103803a231c0b3932f26be066c02d89470205139670893171a61133624e8d9c89973d4479d82d91e89124e9c18057271201542494471ac26166c112820c86f7250c1bd437d84521a842c54375ab5e1d221a5d26f0c5e0be21a1c09929350bde0a6819d0e360114202837d0512299463493a8846300741ac823085d334fc2d68d4085a70bfc01242c1882219e2152d53b0049097617682c08413042c01241ed85de590a000c00111c1022e000808a8257000441540d1800220ba02bc0572711026e21a83668113192c23881a280031aac0008865096e026a000c08906ca0002044c6db013612a43554001800203442be808881a3000406885710f110346429809b1baa1fd4446891b109d026e44485790001024e02b8055068500062cb8853109e1e0c00088890086144404d87890aba22cc458889b11e615ec0448da711c613940fb8859012655043cd409b800215bc44440018f06213c31f859710a617f410487a101a2215401a80010f12026c982888b1132133416c879b11c6143c2df81f717f238f42fd409b80021e2427784f70f3604b41678858800300d42fe855d1e060004277837509961e6c04483390696026c15282e911c600744bf40d181a2219425b86aa81a3165c429804104ba1e0c42782f7011218943c480d1038a07b40f081f70702238c3bf895905d204ac011809905a62162068c04101a24b9c4458899099a404c3cd40d189de13dc3cd810b01a1189601980410bfa157478188b1000213bc479879b1b4e026c98588e285ef165c429810b05ed165e3c1884f0d56189444482db10aa12dc25488650b2e1b6a312c6250ade1e22312c62511120b6c9a888548c4b00bc2818f028063191c01844cd89ee13322fdc5fd1a5a17ec2e88d2e85e751ac1798330871f128c290845e86131ef46c0883e860f00dc0f0868284db189411440d5910623ac440886b108601cc2a887e10d86578436382ad0556190c10580d50f561a04136838f060e0c2414243d184820f4230ec0530ffd184e11e815908c216a440b8819117622043ce858e89170fe4245409d813a524218fc71d223d032618f80c88c1b0c7c4d34589863e16220d8c31f0361180e18f8a7c8b970c7c33e4255863e09520d2c31f0349027618f809c82bf0c7c0af4569863e15a229fc31f0a7d122e18f848a87f70c7c1fd42b3863e0aca03dc31f00f5139e18f84e686930c7c1a445c9863e19fa1a6c31f0699076618f81d88b830c7c4e5422d863e08b22b2c31f0ac905f618f817c8037))))) (q (q (q (ReplayFast.packedGroup 6 0x34c15680fd0d920b340db94271af9082e2f3801d1b0a351c6898d250482106c2328881110a21f4435880910e217cca6581011b2a09f406982070eba4d040d441398b4216b41748d0f1a4207345a293110836106444282070416236409c8303017a12b2129c1470bce091c00e94dd1bf617c41bd82530b42247c1744253814201cc05980fd100a201c4358883048636146a38d13048221a467a84651b2a0c0c38d84588487169c69f8241103500561ef81470bce091c00e801529ba17c41bd85450a8202865a685a716850056259802b07be051c2f38247003a08d44a3824303ba0054b8882c700ee0bbc050424387b20db211ac3072965073612282431651024e359896680830104139802b008a024a020c041008a3974139802b05f62b0c012415d8fce073206ac5a901a905160a2815c814715d4051423380da13da109c2330469045e109811683ff042c2e5401f803e094a033c8c7003a170a031c06300cd00ce0198706804f009c0ff415f8c96057a177c10b04f10b4618e83a107990a562a78d9d257217320f5c29505f9076e7398024826b02bc59986991669043e05980b715d5040e09a810f18e6076c2f2810283b7043c2f38c72826b043c6398135179617b463d85eb18b6313c0228afd04821a7c21a94550baa31ba09acc4f026a31ec08785e518e504d60228afd021e31cc09a82410b9e221405784330a8a4c92087c1eb021e313c0ed810284730e1caa9820711ca234a0edc1eb021e31ec0ed8bca821f0b4463b81eb1796182c087846305dd043e30582d1021e31dc0f58bcb0472007419488dd2d921842194c8872aaa313a168c04515fa07ac5e582d118b61524177c7f3189d0b460228afd03d62f2c05785dd18de0dbc62741eb83d631dc0228afd0a9e313c2f9946718f507ae35f8301189e182c00e81eb0be631ec21a96c9262d09b61218549282d084617782c70ece08a20f5c0450a9a31da0edc04515fa10dc362410398f6313c5e58c770206076c2a181358bc6316a081cc771796313c63d8c7328722bf400e84372d924dfa007c10317562e4c21a8b93026a2e949fe8135174a003c2a68ba683b7103ca064135972604d40ddc5e700dd04d60078ba702062eaca068437026a17445d141038bca2e4c0078ba7174a15342f987f300dd003e0dd81eb0206003c1d685330e2e5362007c1bb03d6179c081806f008a0214337867116c22e4c56d896f004a076c1ed8b75085e003c4428809112e244c5cf86b1122e0fbc15f84c30b8a2e34a108ba283b706ec0f585e7020601bc337867117262e0c365804508ae1fb45b08adb048225bc154822917561a8423a940d03b62dba0ddcb93174a1b2c13681bb042109b65c98ba5008a2b6c5d48ab10f0106ee396872f0e9e253c0dd4211808a2b6c2a7866f0ce225bc15482bf17563ca45c641eb808a2b6c5c98ba90fba17445d185e709aa01ba0edc885101222044218b61008a2b6c22b891305562e7c13e84fe838707749e79538837728cc0eb41b187d20f8c126866a81c7132c07182db05ae3ed2049c025006e231c24680930d9d053e2928ab905b2523209dc6470c864a6a05ec71b029e111c12c4093817a196412381db027606c2011c03706865424049802283130f5c40041538ae64b8c058405d8d161a3c198401b831203dc0428947080a0bfc338866f118e006c1d682110e9e1d4c1ef899f16b20fc427882d10266017421e815313322cb40dd41538e9e03dc46384f116b21fa404b81531a9e1554b9541bb8f72266447d833f08710176337867101ee231c00d874f07e202141ef840509e22d644cf818d0312251c17f87e9089a01741be81532b2a0d220a9c017041901764cc80170b05006eaa780f7010a0624505835527aa06a407b808506aa19c44cf84050fd2017418e813303120bfc33788c70036154c10d89231d221a4464a83a511f6046c3138cc9199e332c583879f19390176338899f01ee02141aa805d0312282c202866f0fd2054c00d842b098e0dfa0a9c0f70376021202ec1c309ee03dc042818902a60bfc338866f0fd2267c17d805d0266149c2898b2d05f1070e07b80850312282c0ddc35527aa06a20c4c0f7010a063c0c494eb0d2609b433880f7118e1fa410d81bb010a00e40408059031e0e044a38405028e0ca409983410bb207ac0e14341ab4a17da194c0f7010a1a4c0dd826d0ce251a40a38039010201642698a450fd218041948799024a04cc07b969b06821dc40ee434181ee0e8c1a080b7024d09b601c808101ee02140c783810ce219bc3f4874d04da18c42ca857514b2051c395426d8cde1fa446386cb011106ee01c808101ee02140c78381128e0bfc33787e9118e15f42c5874d04da15d435881ba8b1703dc0428693007202042be805909a6015433887e9118e086c3488ceb05f515f617f85128acb062c0c886c880af062402b455d808a249a2a9c01b0ead098e62b8ba5079e34ba0f2c72f0c69046ea9c8f2d16590246008800711da042cacc8380804702449bd809903b60794131802313ba0bb408d44038806108a1d1d04505fe40ec25990408447088c2d683a28393067404881c9006e196229ec92f1415095612a813e8a470074463892f0419147609196568647006434b832286830d04037451984be05545f7431789fe0bac1de41d783ae3e9418b82ff2445) (ReplayFast.packedGroup 6 0xf4c11e87790292589c3ac85f10a2a177a0a4c1b307a630a437b84311bbe179c63841459b3606cc638815b028a075c2d28c670e5a536c0a4415b836600741d683c5186a30a43978509029331e411e85cf110a23646cd8c710b5e4d2a0a2cd9b036631c42d7801d010e0eb463887e32622125c44280b50a6a236463095232ab62f2209cc6cb04020c42094ccb900c1046602288c70e9e0afa080c1ff293503f61bd935f09b9034e34783ae818b0d7c1ee898e817b3d1c27e931c815b0e4c35a82f281575034ae2936a81431cbc38b83db29b101ce00e819103160d4202fc3330252013200ac98f04ce023a000c01507b20f7c1d685e7003a05d400080a100be2c945898b290e46156c48288fd11b2219cb62852f03fa0d9c2a08391056a02ac0a2852680bf02840a38247000252cc054801d088206d400a83d907be0eb42f388c7015a02f4680872300e60d9c2a285511a5e35140a2835b018a3cb4293820d00be164c23e4073989601cc1d680fd100a23fc526837517e6351205ec7db0a9e367426688d500e623fcabc8c2e815b040c6a38073039a153c24e860e8143051c1238001296602a40da801507b20f7c1d685e7003a22ac05080ad020601cc05e80d30ba61f5c6ca821d26c902f600e85e7075a0f7c1ec8015000206d40a3824711560284056810300e608d4a5988c70c120d6c6b485451f9902b61208147048e22aca5980a9036a179c40d8885101202b4619807307a203e439080d308be3432056c2411036220447f85bc81432d3458b87dd0b7a23f44838867110e21a42368b4f03fa57946ec4001802a0f641d685e7003a028400087dd015a040444088ff017a125c2de8b16817b1f74080888111fe16f405e4101a622119c20d8b1c817b1f7458b8b112622091429a841b10fa2c54ad4887102e61e8c3d58aff28920ac41038468815b0004050801507b20eb42f3801d1312090440d887d10a202b405e8cf91866342c1e881730f56322406b93f8817b1c8c1e8836d131d02b6120881b110223fc2f385bd0482206c43e8871110a20244408843131233e4619841b00e60f442ff82ad01fa1e8ca004001814200541ec83ad0bce00740568001017a30bc0398b12817b00742f380ad017a2c943ed8118817b1c8c2f380731d56312a056c36d06cd02ae579827f16010006050801507b200ac1d681470bce091c00e80bd18962c94680872300020aac4238841108a2024433890301fa0e343a3837501520c0c37884472d2e14c2000c0a10bce0f6405e8d010e46345c00e8b25002a0eb40a3824704fa00041858139029206a405580ac8003179c05e8c4b000209f400a83df00560074b8882c7128e4652056c015240102ae1a985890c620662000c5e7017a0f646808c4b04fe323c13e83ad003a2c9405080ad002a040468b8147024606a400080ab1a6d02b6056826901fa3204156414990da219c40488fd01fa0dd405484470955040613582ad108e211443d8903098219143a340ab81b20c343af80ab029203f408080a903fa12ac9508417186d05264028801108621c415683f305960fda055c20503f64a846e893668003179c05e827d07b23404625827f191e048c69b80a10e4629cc68b8347002a0eb405581ab035e0a146a187610d521784ad780008157179c05e8c4b07b2340468b801d04fa06a410f80a1002a1c8c592802b075a051c12380ab149a55e43a383751a8a1f3c37884470bea061c0fc855904b21b4419240ab920a241c47f887b1012212425f80fd055a02ac16b81850ec2056a05ec0a1002a0f641d6801d0fb602f45898119aaf2241446c852e817b1f6c14a8ed7017a145c643817319f902f66098173188d028600a83d907be179c00e81030142351c59481cd00e6153c05e880711ae183a05ec1031a8e2ca468c80bd039a4d9c0b98d3a817b324461585cd01ae0ac40c440a182060eb40508073169a046424b40a1875a028405e811986da2cf205ec103169a344c69285390482106c6bb846502e621f464b952f10a209fc15882e48143040c1d6849702922d3200ac3d907be00ac1d68147048e007400a825300d2063411a80a1023216b405e891f1a3102f600e83df048e051c11a840507b20ecc594874b064a02f46a684290eba09b42f88b088233051c1238069003a08d42f3811902062d346a381499a4a090420d8465110a202448988cb1aee05cc64b4119828e091c034801d046a028420285e70232312c68b8d010e960c9405e95af1a9205240d785db1a8505262f38a73003a2c940a482ad108e202407e80b30be234ba0a4c75d0852056c42181490555056e402887527ea03f20a4c26904d61d74214872310d623fc3a186f302720adc1fa887910e2202448680fd05b6538a09cc30b02b64a8208cc147048e01a400e823501424bac3ee801d048e051c11a840500d2179c3a58325017a04e41dd8c7515f2294461f814902321efc43e820701ae317c43883f5182e0abc0914139817a08d40348139129a2c5c1138b1d169e1c8c0a4875d110221f4a53884310e20c2c18682ad055609ac13482b7284e176c5a341398fba09042ff87bf1036034c10380d71102221443e86c91086202443881b7055a03f416682d70a0e0fd4a13875d1b1d02862f38247003a37ec09c80a10416169c1218d3f1a3e2204442887d0bfe106c421880910e2)) (q (ReplayFast.packedGroup 6 0x40c04f927702ba02a493a82332276041c16c9240820f05a48dc80f700fa0e2c93982332276027c93b8647023e021c10e94912196146c0ba860d08460d3c01892dd07e249c408a86e5155247b2054c23322763ef493a809f24ee05a48dc867b0d961b3408380a92322009402782fb05c60b64920811f2196108c41a883d10b60a3c1c283e307ce0d4c8f684850092000444840a982d202a2083cfbd02d246e4119913b054e11fc083921e82d349d411982cf2275057e1b4807282bb487c39f9272815305448dc409d857a2bca045c3ad013a553c9a8802b25823ef46e18fcf291e09d47ae864105ba0b547e88fb11f1627847cc833b01150276054926f05f204a428d82fb010e06540c6821d0d66183404e83ff14be18840ae8331058105760c687e70287160c22741299ede0b6c7e7412780ba0b1a07ec5d107c9032e00880090101010e02180ca812302449c0409f813e025426b409f812a027c9e592be813f00744638095024e027c0ce80370102251c32c8e5c813f00741808127003a231c36580fd2e22057c04f40fd828e007413d80fd280e015c0c780550e561b22093c0950c96049c3308679025206743a68751003a231c10787030aee15d4b958319021104a6330801b0ced049e04a8025024e006c2a54127812a192c4cf813f003a251c17f8127118e5c4433d84cf2c0a04a209fc01d2da2181c29441298c9619e432f83f12e22266427488fb06f62472093c01d012a192c07e82ff133e251c0948a0b0a52049c33c867b0cbe58141f8899903b904a600e84050c96267c463803909c6049c33d8049013d049e00e801b09e903f604a8024813f192c0a6894a812b027c2af80fd0ea602541b585d70c9619e432e86610af24e44b8881b5024e0d6404f801d05f61b34a5684550d2e10342768343030103f6093864b0ea615c404a837106d6027c00e86790af2197c33082fb019a0fc4a56960503ba23040b488fb01fa300a093c09f0002025208ec24b0451027e3a9864b0cf215e43308495030102563a9864b0cf2335c024c0490cc6025402288c703564fa4356809e812b02540248045118e18ec08e86cb06210476a2d801a812b01142f980950bde033206dc55d0a4d02562f78094814700444cc409581b60124365809501465c449c889110c9e185206dc6cb0a8e01249c8864d0d96025405197111222193c06d87391bb608aa06dd3910c9a4f540a140a38fce1dac35d819917d6054420a83a109e60b4204ac7e700924e4432686cb0c9e028c5f583ff0129028e3f3804927221934365864f2e22295404ac0950252018429383bd1bb61ce40514095ae2e08aa024c6cb01b6009409387e7027e08a43b486bb012a036c024921d2e22004c19785470302198408e8b7d2d8104769af81af0ae631a408e413f812a036c009804505120cbc0fb855d03020bec72e85270ffd049e04a80db00260124197802503021984093828907ce157439c96c0824f057408d411d83e2096208dc661008a0bec28e81a8812b012404a40db8026501c02a8045128e02144638037050217042f796948093004c022811b013e012413c80da823719c44cf4049808a231c31d83108027011446386cb002618ec00d831080271b2c0248013037a193432485ef0236011401289472e2206cc463811d0bb216042758547031e148c09f814d0ace01545db8a708237004c0de86492c0a1b2c02288c7023a01240d997110c9e19342f78025080a251c3f385d909d615b447d94630f2215b420b82290b2215cc08d8219084a049a0dec0490fce1e4416041b38fce192c04f878f0581012602288c70d9601240d9809f808a231c31d827a812b011446381b2809317bc06d971117d60a243f387010026011446386cb023a0a940128233128e1014042825d09d6506cb0282f711f6307c64e8b07199e145c5864013808a231c365811d0fce1584b8885ef036a06f438080130c9a01249e985e5013e046c17c4013836a06f45f582890fce1e6438085ef0d9601144638561023a073400981eb080a02149af8095035e4ea412c41eb808a231c3658561037a0604330947f097a171c07141cd8d96011446385612e221a4c9608573030219840e696c11c2602c20e6c1810cc211c41f2823e837b17643658045118e15843f385ef036a1e44160864d0a8e197ca3f9711023a06f4009873907ce0f8cb02819905f6160427f859103ba06044a382c724dd004e02285810ada004c20280b0837b1b2c02288c70ac21f9c3c882c10c9a151c32f97110d260da42b98181078210b417a96c12a4e05f20dac6cb008a231c2b081b3ae22057a0d7d323092106ae35793e88333110c5f5411d8c5618c4311852b2439032612680c880e707cc039811c83232d441f3418bab5a26ac21b8382831306f43b58124816b07ac02280b4830f12ec99e8019292206a20c2c01b00490226044875127d102ce05980b715c6578c574415b80a60e3a0a4c2551b99051681385b7240503761808c4d028a2f240d9823d01ba31c40c3843326fd03762f185e50ba2316463c8c6d015710dc05580dd09f651520a2c01d0be6051461a85e718e2061c1ea4145829231040d9823d18f21d7420f8185028a06cc2d985e302b506160c28c78830f06cc2d88144830b1454a2b4149829205160a2810282b74dfc6384149829217cc63c41498366) (q (ReplayFast.packedGroup 6 0x26402288c7043a07a401280370cb20d0a008c09100010016249814700ae01fca4d40038082000617d823324de00040018031090201340168671008a231c33786b300361fa418886a10c761eec01381390e7a027c02e93630566049c2f48527136257b400880ff0ffe01e43e040038002006c35983110f76027c11040018006000401240038052040c0009711006601140098947010a001462282e124de0c7c1e382470006051ca5982c6800b012417f8045128e5c440288045010a000404f88c70cc2076cb4d805b02ce00e4002834a805301140148085128e009c24080012e22027c009926f05f20c7c0b482eb05da0b1c21f83f9067900a60008fa305d649ba000d711008a0004013848100ce01ac289802907ce0fa493782f902d21b341769363014a14fc602839d0d9100a60098175005201a404540298d9a0004013848100d6144c0098027005e027c359804524de0be404589b105d60bb49b1811f020e00a48cb83eb05b62a92035c001004e027c01986b3008a004c366926f05f2022c4d882eb05da047c083806900d600a48cb95ed02ea0b6c1438115221d019e01980450fda158c2f1960508ae02b2000c001008a004c2f385e305c10006081809f0d66011400986cd24de0be404582ed023e041c20b95ed00ce0eb402280490b5a5194543829910c6027411c80011785019e57c8c2700e202bc5b38001178d00ce27780330c9a0bfc17380090d9a009493782f90a7e52443a782c0806723ec27780312e22549c04f8ab70d9a004c0058503151223ec01984ef008a49bc17c82d71292328409683e526c64a542da819907f215fc0a281ef06720c3c08782e1077e02ca019c4ef002600cc47d80fd24dd00ce0228481004e179c1704031808a231c00d82fb0d6604e4188863b004a00cc1ed803080670114009817300620f7c045926f26c6252428984568063112c17c40138026027c838401382fe41bc1198ffd058606cc0da90330062409c3db8013036a08cc054906e806306cc018823309021afc83686f1036a40cc04381930c0a006c7f2960502fa019c0228033022a0e142548049050e0f8c82d84ef2652000402d8148836b06d47f2803920da00c43438378836b41b439f82331ffa0d141d681b31076409c00d8103161a25aca0c93d5159e0e84178839f0626151c0a141b38366152c01241b3a0da06cc28d8f4c82ff3d3401884b720d905f6836817502fa40cc0bf84951e9905f60ba817c836712dc018417d8062021c0be4031809a3f9404f9071004e06cc7fe842320da00c4835856f209d06ce9a8904e82fb12dc7a640a99ffa0bec36082f920660544804864302fa0c9c1b483531fca00b48138115036606d415180a9010e05d4264869f050d06d62118957106e1a7c23c41b3822a0b8c8278027084620d441c883d1026365c82d826f1e9a2484836417d8896114c71c83eb038a07d48138fe5090a218442f8813106e236c013842280c3376c030409b8136114209bc2470a6e05f207dc01d084e25a2078c8fb008a152c078867b1b3604dc1d6801d001e002c05484b700ea2e6a078c0450a9606cc07895cb0cc245fc4f440f191f606cc07d80450a965a9c00e850b001e01141318a33156216bc2728587262e03c414d8d30836706cc07dc24f008a152c07d41b3808a152c47d81dd01d220fc32e917f03662a4425a84a6836701149ff801d001e0f3c05a4137826e07720d7cb571c122e5a0c4c4170312273a03dc4490f2206641fd807b2c5506ae1fd9322833b2ecc0eb4199857614fa0c6c69918e9061e3bb82b3080209620b6c4430781034e2e480d30c39008e085802282d3297c93740ad82523d32054c08b1e9901e632384f904e1013e20e96a70755009e013804d8af6002a013c00b26a2002c17f800b05a60bec0058079004e15bc8ac4027813e457c7b79087009a009c9e98aae804f457431f873d004e456a026c09f22be1b4c23b915d0c7e0b8c19395ed009a02b4875825701520e141cb815d0d661b34027856909ce00649e9844b0422451c87e865b05160a4a0aecaf70f8102a61f186b5083a1d3c1f8830080f3002c17d80790151041e1f6835307f2061c24540a9a32e0b6c1978a9a80f319342fc82eb00f101f6326939080f301149378505029d013e36586cd079900a684382a3211d002e0b491b9005208cc89d927505b60b64827924100160824a84400b801647b4119913b00fa00a490f873d013e49dc41d90ca801708cc0b491b9013e01f4014804f08f649d489d82db209e0b649208079243e46441509277068a1cf432383f900161bb41ae92710806432a03cc0990b0e518c0f2816d006e02c2027c07d005205a48dc8025008a125400d82ef0686008c0ef402980fa05a48dc8261046644ec02e927500522d64a9282db209d00a603e927502d246e402e80790e7a08cc89d809f24ee191c05f91910a363ef423f8029009e597441a8837107a239c17d82e30c360a4203ec0a9020e057490f80790a36063403e4079813e49dc0b491b9046644ec1a784e100f2432a03ec0a9020e49cc0ae921f02d246e436686cb01ee01f40429711032a4ef49d782c707c6102c19b418d8d9a02a407b81692372027c083927302ba487c03e80852e2206540c693bd275e0b1c36486090332297c111924082bb05a48dc823322760a840a89190820f) (ReplayFast.packedGroup 6 0xb400e810d020a0bec01f83e10e5e009c01a8452804f00b4006803f00e6025401b81cb01ee0164006806b0016009c25c84b502d6491201fc03f005a0034089800b01ee0f6c027832f00be4ab425c84b50825013e02780f700b200b40068113065e01443b6404f801a0cbc027805f81ee0602027c02d06d20dac006832f02261604086800b01ee01141e48ba10eda56c452f82cf158900fe035800b016a01ac033800d01ca0bea006c00b008a003406e854d00e200b400689c1003a01ac693804501ba0eb40c68c4b0b3231d2006c02d01ee002c022825b001a56c43b6803f097212d416d9052807f03dc006802d008a096c6d496a7009e00fc20e80fb02a500fe0168369007d013e00680f7005a1db403a8181008a19ec3a7875500d6007403b805f00d2013c0074077801a00b407b804504b608fa034c02d01ee011400683ad0302123c33d874f0eaa01ac005805f00d2013c30993fe80eb002c07b8501017901a6022800b00d600b407b867b0eaa1d3c0c0805f009e4ffc04a807104ee01bc09080f1086e3572027c02d01ee143403885130bae136c28f82b30a7e01a4027405f81ee0604022867b2d4e002c08481dd141236ea006c02d01ee011412d8ba1011a19ec006807100d6002c1fe864d2c2e29ec19881c303162b04237805e80e301d403492d300ea01a4038861501ee5a9c016801d008a07b417d847b07c20f043dd87b10eca0eac191821080d301a40164075808a19ec038802d14461e44198407181ee36a4035802d00160074022876b00e20bec33289cf02da17bc146407181ee36a401682310f2e4dba035cd9b17a501a6015803e80cf002c02293ad01b9018e2e889ee80bf002c07b88ef095e131202ec50d0c29016e33d86cd07c6487424a81951b220d3417d405980b208cc7b4405980b23ec47d584b31f6501667da832f05b63d1202bc0452b0101362f88028808708dc055403f81ee038c00584b90979009e00580450261002e005804301ee56c4021800b01ee01140ae400b81ee0114005802703660ff4132887702520b6c2589284804f0cbc005c02700161a6c07b876c806b1f9403d400b801600b402b8035007e0c6c039403f806a00b402b810d05f6039c0058095003a255c193805f2a6616040d583e0806b015c022802d01ee19ec39e876d0302002c01a809502760994013804d00ea3f44982888d11ce0b6401f8f5d069e1a64235404d805a03dc02b810d05f6011433d8d9b0eda0604013801d001e02ec06180c105b20b3c28781d5009a149c07086a301a500fe01680f702be00fc6054057808a03dc3b682db036500fe65c80e7053a043401f822f00c61292026cd271c3206ba016c0f70049009e5e98045003a010c0168027029e49bc20b815f010e0d8c026875519ce080c0bd8b9927fa2eea026c9ad1f9d009e0268099008a042c016804301ba009c2408bd30e9e1d5423d853f232e302c028c2d92b6101360168043008a037401384810366146c0a8919705b656c2016c043008a0374104926f02a200b2021c0f7007701b4012403783120492016c0f71f45008e89882ff1ed212e489640118a9e0002003cbe10a6a2f7a002c023002250640038acf000a006cb888045118e198c04493d500b2020401c954f009206e44a382ff002600b403b8028805b198c6cc80f30b050046002801b005a004401b86b1008a00040118013027e11740a0854f0b0900de17f803380365c44022894709d9004600980290d62001400d9711004604fc00980290d620114b688039128e0bfc01188c70cc2022429e8d3d0419001e002801b2e22011420289472a9e008c00988c70c2a0e2c16282c7017e1b3404f8011005213fcb6894ad1ad6001c22e813d06390046002954f0002006c0168023009201144a397110c2a0b1404f80bf07160bfc00988c7006604f41da801108ba52b2019c00700b65b44062809b13e100b60168005808a001401b8023128e0bbc0e480c68063024c17d402d805a00cc011801b2e22553c29d8a7714be4ebc04f85ef087e18ba016c023007600b4018818f00661984aa793e9009214ec3178a7680834e2c014403b8076004c01486b1027e008a01dc0450b72008c021803d007614ec53b8a0b12da00b4011801303b618a452f96df0081010e022969a806717c40188023006629dc29d815108ba004c0148147141604dc0db8317022d010622f837b03ad00ce2f88031008a15aa018c013008a00a435881ad14ee00ecb68402f8ade144a016c01300521ac400d803706ca1dc2014c1dd0001008e022808480270114b02808480235c44022894709da01140428405128e00dca03945b01d5000e02288c700ba17a2000c00100060114009814f0132004428880428023000c00980110eda56c400582d9037e3ec2008c0030026053c0008011008a040417d82ed010e0784306401380020bbc008800102be0bec04f8003008a0ddc009811106c6008c19792cd0cc60bc400581a10d6e3974066829f071213bc1c293051116216c4b291a124060b3c887402380460004197800a8047004c240800302365642009c0010d9a2284208832f05f615742938001008a07dc72e84a1030100460098011004a000c177926e8023004c02288c7004a000401b80110046026414089310335004e001801303b2447c91a82d92425004e00182f9029e)))) (q (q (ReplayFast.packedGroup 6 0x11740b2805a80330124001801527a60004009802507d2014c053801c802b00242f78001013e000c00a807d05fe08cc00980970186023c04880b5019a1bdc2188632802b000c90e80492782004c00180010466006417d94ad0186033400a800b20d10066000823300260024013808f295a0ec200bc00307c6001400183e30049000e36580170012009c01180190662006c1ed800301465c22001c0170046006400d802b0662002401380291332000c45f80ac8037008c013801b002e0024012806d062215a44cc81790a25008e00b80270466006401180290c2a000e3378671066201dc3f48009004e000c73581970ab100a600c808902320b7c0044023802e004c00082330032022408c80b5019a023c21880150896008a00cc0270309005e00b809700520cac00c40298012009c02b802e8033025c00c807f0e9e19bc358802926c6398c056402988e2120a00bc6b10052005c29440298d621fa400480270a26136403980ff003201fc9b1832b023500663f48009013e19c449180bd09b2071a009c5e3001300a436686cb006a00dc009802d0032002402392cf07d20f9c10b8357041a2a0404d4019805a5c4400980290d9a1b2c01a80372c0a4b3c0d883e7042e083401c809b150217941898018807300a436692cf042e085401680352c0a4874b88864d00fa0b042e885e5018a0744056402d802600a400086cd0d9600d401b866f0ce21d3c198811900e2179c099891700ee4b3c01683a7011a085410b814300b100a60148037806e004c01d4037804e00dc00984c5088a000201bc035012a4b2c642936307ca148433081c1019225c413b8565066a0fa201ac025002700140658035007200f40098037004e006a009c0130053033c0144037ae22025469e40358102015434380130081009e01380cb2ab2009c24a804d0009001e01a80b5019a030cb42803f2742001a013c027006e0cbc0c0866102121ffcb2b816f011500de06d82fa804f0cbc00093152b621db416c801d80b212e425a924480330e5c03183f080232a04541400f813a0832006c025000a01aa004c00d0012003c9de87b50af6060447d80c109050036007824d026615ec0c086612e22549c05c4009829a17442f281332c0a179c00883ad025e0064037800904260d84182846d110a209c00e800d1ac250a46b6401d83a6358a006c213004e154400e94290019009e1b08213001211b444188eb110223fcb7084070f56318c6b281a7016e073a00cc5e700de00dc6688cd508763332008c00f2aa209340cf81630af602c2007c0130a95002600c8d3100220024b02800e80331afc035400980d6009c0228d3301a600443f580431a56035469486b10ce219bc0e380610bce01bc027871f0e4e08a405d857500f633ec03b89ef0012006427f8b6b0105013e01380451a66034c69a80431a56035469485a902b2311411d81750022013c40e818308c2019c0508a32809f004402181c7098619bc33886b10fd634ac46188cd0b1e16349b5848f0aae34b426f80ed00ea02ea022c027008634ac62284d11d5234c43e880491a69010e022801125c6155c027806f004e17442f28d2d1a6a069c021404f8bce0042022c0110ba2014402288031042179c69a8d2d009e009a022c011037601140078c451466009c67d81570022174403c823b1a5a02fc64680af012502fe22d80d70bce01bc0d380d10256215c43582c88127009c07c80d9062e34a2028c5e50021013e03781a72e09011600885e51a6a179c03785d1049a34b401392cf0f664d7c0d38557008716ec46688292e0900460218d2f0022009a021c0c7017d00b62a2852d005a013c02880430089019e035809300ce00042a285e31975024e049800081a70124035403f9a1600fa064c6b1023103062f380c8817f000403540b7816e030205cc15b01bd01e60f3802680af1b2c0d2405380d60136026805308820f642f385f106da00a2029c5f1048e013402981e307c626142f380170051014e02680f507be17cc225404d80a6091c02680b9003501362f3804d028e005c358852926b604da029c0530bce17c401483d905f6176c18b40538be2051c12380bf01a6015c0f0805300f205840b384a30c3e18ac66b832d187501e603c80d3828e12ac4f385e700525c441d440bf87c6179c01486b1028e02fc2558528817f059403cc5e70052005c2e0403580f2097c01a80be8137120c0c0408b8d6e022a01ac2410069002e005809a819b002c22840c780161022062c59f0321005600580148187002ca4f40c1801604d205fc00b0a3102f62cf821a8177167c1be408f8016023a05cc00b060d02d600583668167002c1b940ad801606a2055c59f0505020e2cf80828153167c0bb40a780160a5a04ec59f093d02662cf83c28127002c19040918016263a046c00b08ad022e0058e5c8113167c2b040878b3e2a32042c59f014d01fe2cf8b5880f7167c15f40798016055203bc59f0d4101d62cf863880e7167c2f440718b3e0aa2035c00b060101a6005825080cf002c582405f8b3e068a028c00b167d013e0058b36808b002c591403f80162c5a01bc00b160d00d60058ae8805b002c573402780162c8200ec00b16690036597800b801a179c0068249005a002c07b8045003a10840ee80b901d219ec3aa874f2bbe0c24114401d8be20036022867b001a) (ReplayFast.packedGroup 4 0x1c25984b900363f047a382db1ed500460138a6f1545003e00a8001000a0f641dc802b0006004c004802700220d4c18a8393072e0e5418983570be217bc2398017091200c49b1802f001e166c0488bb32c79005e00480270a26012c9b180308023000400283d90772000c00980112cc22cec00b81510006004400283d9002659840158027264d005e0048489090e000c00b808714a5005e0048489090e00140018021243a1b3452982c1044a005c05280ac802f002401380850bde175c0e8401180064f4c009800507b2000c00880171b222ecc1dc802b0012009c28985f109b61484034801d145a12f200ecd910012009c02580ab0e66027c3014017800a0ee40158009004e0e641cd878b1bb619b4032947909b6136400f809900be052c243804a802b00141dc802b002a009c0774015800a0f641dc802b0006004c00480272cc22ecc39c817125c6007ca3c802f002a29fc358849909b6136424d80a900be026415c4015800200141dc801300120d4c18985ef00b217c40594005801200142f8800307c6005c1cd801505f61acc4ce4005800a009200dc009004e00ca00bc017000a009400bc0150006004c1f180170092014c2294019876e25c200bc3e928c60f2c0ce40158466009c00a805d002a198400180170032125473995691d9e)) (q (ReplayFast.packedGroup 2 0x110c1b4836b05f61acc001800f07ce0004b88921d00fa25c4366865f0822061ca0e80ac800f00242f88049089d000600485ef05f61acc0048003001e0f9c002802b004e00042898011255a001c26d8123029a003c002802b000602543668c49023a1602003c0090006003c2f8800500560eb400980270016) (q (ReplayFast.packedGroup 1 0xbfc0004003800e001401580270c2a000c00783e7000215e40a68259045a002a003c0090be2001c2ec844f000e00043ba800b80060062003c005000e) (ReplayFast.packedGroup 0 0x35800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33027 : (runProg 6 (evenMask 217) (s33027,get4 s33027 0) p33027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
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
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h84 h86 h88 h96 h104 h106 h108 h110 h116 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33027 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3392,(R Z6912 u108 108),(R u1 Z4 1)⟩,⟨(R u15 Z729 15),Z4356,(R (R Z7613 u104 104) u108 108),(R u15 Z729 15)⟩,⟨Z1482,Z5164,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6084 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3616,Z7041,(R (R Z190 u84 84) u100 100)⟩,⟨Z923,(R Z4552 u96 96),(R Z7776 u104 104),Z923⟩,⟨Z1712,(R Z5420 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2701 49),Z6292,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z378 u24 24),Z3861,(R Z7197 u108 108),(R Z378 u24 24)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4802 u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z1940,(R Z5604 u96 96),Z1940,Z1940⟩,⟨Z2992,(R Z6596 u118 118),Z2992,Z2992⟩⟩,⟨⟨Z588,Z4110,(R Z7341 u118 118),Z588⟩,⟨Z1339,(R Z4980 u96 96),Z1339,Z1339⟩,⟨(R (R u106 Z2186 106) u108 108),Z5856,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R Z3198 u46 46),Z6781,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,Z6960,(R u65 Z32 65)⟩,⟨(R u79 Z749 79),Z4420,Z7646,(R u79 Z749 79)⟩,⟨(R u22 Z1505 22),(R Z5227 u84 84),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2526 113),Z6136,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3680,Z7097,(R u65 Z237 65)⟩,⟨Z972,Z4638,Z972,Z972⟩,⟨(R Z1814 u100 100),Z5515,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2774,Z6416,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z441 65),Z3885,(R Z7233 u108 108),(R u65 Z441 65)⟩,⟨Z1285,(R Z4850 u96 96),Z1285,Z1285⟩,⟨Z2016,Z5696,Z2016,Z2016⟩,⟨(R u63 Z3024 63),(R Z6655 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z617 u108 108),Z4154,(R Z7416 u104 104),(R Z617 u108 108)⟩,⟨Z1382,Z5023,Z1382,Z1382⟩,⟨(R u36 Z2247 36),Z5960,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3235 63),Z6819,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3508,(R Z6985 u104 104),(R u65 Z67 65)⟩,⟨(R u15 Z766 15),Z4466,(R Z7690 u104 104),(R u15 Z766 15)⟩,⟨Z1532,(R Z5255 u84 84),Z1532,Z1532⟩,⟨(R u49 Z2547 49),Z6182,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z286,Z3722,Z7122,Z286⟩,⟨(R Z1070 u86 86),Z4712,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5538 u96 96),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6488 u118 118),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u106 Z495 106),Z4016,(R Z7255 u118 118),(R u106 Z495 106)⟩,⟨Z1301,Z4889,Z1301,Z1301⟩,⟨(R u36 Z2041 36),(R Z5741 u96 96),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z3092 u52 52),Z6718,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4196 u84 84),(R Z7454 u104 104),(R u79 Z660 79)⟩,⟨Z1404,(R Z5061 u84 84),Z1404,Z1404⟩,⟨(R u110 Z2327 110),Z5996,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3256 127),(R Z6846 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3560,Z7008,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4518 u96 96),(R Z7726 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5289 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6214 u108 108),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,Z7175,(R u15 Z320 15)⟩,⟨(R (R u22 Z1098 22) u24 24),Z4756,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z1912,Z5565,Z1912,Z1912⟩,⟨(R u113 Z2946 113),(R Z6543 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z539 79),Z4068,(R Z7278 u108 108),(R u79 Z539 79)⟩,⟨Z1322,(R Z4928 u84 84),Z1322,Z1322⟩,⟨(R Z2107 u42 42),Z5808,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3139 63),(R Z6746 u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4240 u84 84),Z7577,(R u110 Z706 110)⟩,⟨(R (R Z1441 u84 84) u96 96),Z5123,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u110 Z2384 110),Z6042,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u63 Z3273 63),Z6892,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,(R Z6925 u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z734 15),Z4370,(R Z7626 u108 108),(R u15 Z734 15)⟩,⟨Z1492,Z5179,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6102,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z194,Z3620,(R Z7048 u108 108),Z194⟩,⟨Z934,Z4602,(R (R Z7789 u108 108) u118 118),Z934⟩,⟨(R u106 Z1756 106),Z5439,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2738 113),Z6310,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z390,Z3866,Z7217,Z390⟩,⟨Z1239,Z4818,Z1239,Z1239⟩,⟨(R Z1948 u46 46),Z5623,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2998,(R Z6610 u108 108),Z2998,Z2998⟩⟩,⟨⟨Z593,Z4118,(R Z7346 u104 104),Z593⟩,⟨Z1355,Z4989,Z1355,Z1355⟩,⟨Z2198,Z5862,Z2198,Z2198⟩,⟨(R Z3202 u46 46),Z6785,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,Z6970,(R u1 Z38 1)⟩,⟨(R u79 Z753 79),(R Z4428 u96 96),(R Z7653 u104 104),(R u79 Z753 79)⟩,⟨(R u22 Z1509 22),(R Z5232 u84 84),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2530 113),Z6148,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z247,Z3686,(R Z7102 u108 108),Z247⟩,⟨(R (R Z992 u24 24) u52 52),Z4676,(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R u36 Z1820 36),Z5519,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u63 Z2820 63),(R Z6442 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3931 u96 96),Z7239,(R u65 Z450 65)⟩,⟨Z1289,(R Z4857 u96 96),Z1289,Z1289⟩,⟨(R Z2028 u104 104),(R Z5717 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3045 127),(R (R Z6683 u108 108) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4168,(R Z7427 u104 104),(R u15 Z631 15)⟩,⟨Z1392,Z5027,Z1392,Z1392⟩,⟨(R u36 Z2251 36),Z5970,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u63 Z3240 63),Z6828,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3515,Z6991,(R u65 Z71 65)⟩,⟨(R u79 Z786 79),Z4478,Z7696,(R u79 Z786 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5262 u84 84) u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2551 49),Z6190,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z295,Z3738,Z7129,Z295⟩,⟨Z1075,Z4720,Z1075,Z1075⟩,⟨Z1880,Z5551,Z1880,Z1880⟩,⟨(R (R Z2885 u24 24) u52 52),Z6500,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨Z499,Z4030,Z7259,Z499⟩,⟨Z1305,Z4895,Z1305,Z1305⟩,⟨Z2045,(R Z5749 u96 96),Z2045,Z2045⟩,⟨(R Z3096 u52 52),Z6722,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z677,(R Z4202 u84 84),(R (R Z7469 u104 104) u108 108),Z677⟩,⟨Z1408,(R Z5070 u84 84),Z1408,Z1408⟩,⟨Z2338,Z6006,Z2338,Z2338⟩,⟨(R u127 Z3260 127),(R Z6854 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z141,Z3574,(R Z7014 u118 118),Z141⟩,⟨(R u22 Z876 22),(R Z4530 u96 96),(R Z7739 u118 118),(R u22 Z876 22)⟩,⟨Z1629,(R Z5301 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2634 113),(R Z6228 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3827,Z7179,(R u79 Z335 79)⟩,⟨(R Z1154 u24 24),Z4764,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1920,Z5577,Z1920,Z1920⟩,⟨(R u113 Z2955 113),(R Z6551 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4076,(R Z7292 u118 118),(R u79 Z550 79)⟩,⟨Z1326,(R Z4934 u84 84),Z1326,Z1326⟩,⟨(R u106 Z2113 106),Z5812,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3153 127),Z6753,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u110 Z710 110),(R Z4252 u84 84),Z7587,(R u110 Z710 110)⟩,⟨(R (R Z1446 u84 84) u96 96),Z5136,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u110 Z2388 110),Z6058,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u127 Z3295 127),(R Z6896 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,Z6935,(R u65 Z24 65)⟩,⟨(R u15 Z741 15),(R Z4378 u96 96),Z7635,(R u15 Z741 15)⟩,⟨Z1496,Z5192,Z1496,Z1496⟩,⟨(R Z2477 u46 46),Z6110,(R Z2477 u46 46),(R Z2477 u46 46)⟩⟩,⟨⟨(R u1 Z207 1),Z3641,(R Z7063 u108 108),(R u1 Z207 1)⟩,⟨Z940,Z4610,(R (R Z7810 u108 108) u118 118),Z940⟩,⟨(R u36 Z1770 36),(R Z5462 u96 96),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2745 113),(R Z6330 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3875,Z7221,(R Z401 u104 104)⟩,⟨Z1260,Z4826,Z1260,Z1260⟩,⟨(R u110 Z1968 110),Z5643,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3004,(R (R Z6635 u104 104) u108 108),Z3004,Z3004⟩⟩,⟨⟨Z603,Z4130,(R Z7355 u104 104),Z603⟩,⟨Z1366,Z5001,Z1366,Z1366⟩,⟨Z2229,Z5866,Z2229,Z2229⟩,⟨(R u110 Z3213 110),Z6792,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,Z6974,(R u1 Z43 1)⟩,⟨Z758,Z4446,(R Z7665 u118 118),Z758⟩,⟨Z1513,(R Z5238 u84 84),Z1513,Z1513⟩,⟨(R u113 Z2534 113),(R Z6162 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z262,Z3697,Z7108,Z262⟩,⟨(R u22 Z1025 22),Z4686,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u36 Z1827 36),Z5524,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u127 Z2840 127),Z6452,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z471,(R Z3982 u84 84),(R Z7243 u108 108),Z471⟩,⟨Z1293,Z4872,Z1293,Z1293⟩,⟨Z2033,(R Z5722 u96 96),Z2033,Z2033⟩,⟨(R u127 Z3056 127),(R Z6688 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4176,Z7434,(R u79 Z645 79)⟩,⟨Z1396,Z5033,Z1396,Z1396⟩,⟨Z2261,Z5985,Z2261,Z2261⟩,⟨(R u127 Z3248 127),(R Z6832 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,Z6995,(R u1 Z101 1)⟩,⟨(R Z810 u96 96),Z4492,(R Z7700 u108 108),(R Z810 u96 96)⟩,⟨(R Z1551 u86 86),(R (R Z5267 u84 84) u96 96),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2576 113),Z6196,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3758,Z7144,(R Z299 u86 86)⟩,⟨(R u22 Z1084 22),Z4732,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1894,Z5556,Z1894,Z1894⟩,⟨(R u49 Z2917 49),(R Z6515 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u106 Z505 106),Z4038,(R Z7265 u104 104),(R u106 Z505 106)⟩,⟨Z1311,Z4909,Z1311,Z1311⟩,⟨(R u36 Z2049 36),Z5792,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u116 Z3108 116),(R Z6729 u118 118),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4212 u84 84) u96 96),(R (R Z7481 u108 108) u118 118),(R Z693 u46 46)⟩,⟨Z1412,Z5103,Z1412,Z1412⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z6022 u118 118),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u63 Z3265 63),(R Z6868 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3589,(R Z7021 u104 104),(R u36 Z159 36)⟩,⟨Z888,(R Z4538 u96 96),(R Z7748 u104 104),Z888⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5307 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 Z2684 116),Z6242,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u79 Z344 79),Z3832,Z7187,(R u79 Z344 79)⟩,⟨(R u88 Z1161 88),(R Z4771 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1925,Z5583,Z1925,Z1925⟩,⟨Z2965,Z6566,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z557 79),Z4088,(R Z7302 u108 108),(R u79 Z557 79)⟩,⟨Z1330,Z4966,Z1330,Z1330⟩,⟨(R u110 (R u106 Z2168 106) 110),Z5828,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u127 Z3164 127),(R Z6759 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z714,(R Z4326 u96 96),(R Z7592 u108 108),Z714⟩,⟨Z1465,(R Z5146 u96 96),Z1465,Z1465⟩,⟨(R u110 (R u106 Z2392 106) 110),Z6068,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨Z3317,Z6904,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,(R Z6939 u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z745 79),Z4400,Z7642,(R u79 Z745 79)⟩,⟨Z1501,(R Z5222 u84 84),Z1501,Z1501⟩,⟨(R u49 Z2511 49),Z6126,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3661,(R Z7075 u104 104),(R u65 Z226 65)⟩,⟨(R Z964 u84 84),Z4626,(R (R Z7826 u104 104) u108 108),(R Z964 u84 84)⟩,⟨Z1808,Z5509,Z1808,Z1808⟩,⟨(R u22 Z2768 22),Z6406,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u1 Z426 1),Z3880,Z7227,(R u1 Z426 1)⟩,⟨Z1267,Z4836,Z1267,Z1267⟩,⟨Z1998,(R Z5661 u96 96),Z1998,Z1998⟩,⟨Z3009,(R Z6650 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R Z613 u108 108),Z4142,(R Z7382 u104 104),(R Z613 u108 108)⟩,⟨Z1375,(R Z5009 u96 96),Z1375,Z1375⟩,⟨(R Z2237 u108 108),(R Z5935 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3225 u118 118),(R Z6811 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,Z6981,(R u65 Z63 65)⟩,⟨(R u15 Z762 15),Z4454,(R (R Z7680 u108 108) u118 118),(R u15 Z762 15)⟩,⟨(R u22 Z1517 22),(R Z5246 u84 84),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2538 113),Z6170,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z275,Z3706,Z7117,Z275⟩,⟨(R u22 Z1032 22),Z4696,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u36 Z1836 36),Z5531,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u127 Z2849 127),(R Z6466 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4002,Z7249,(R Z485 u42 42)⟩,⟨Z1297,Z4879,Z1297,Z1297⟩,⟨(R u36 Z2037 36),(R Z5729 u96 96),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3063 127),Z6713,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4184,(R Z7446 u104 104),(R u79 Z656 79)⟩,⟨Z1400,Z5047,Z1400,Z1400⟩,⟨(R Z2317 u46 46),Z5990,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3252 127),Z6839,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3542,Z7001,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4506,(R (R Z7713 u104 104) u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5282 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2609 49),(R Z6206 u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3762,(R Z7157 u104 104),(R u15 Z309 15)⟩,⟨(R u22 Z1094 22),(R Z4740 u96 96),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1900,Z5561,Z1900,Z1900⟩,⟨(R u49 Z2929 49),Z6532,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z519 15),Z4052,(R Z7272 u104 104),(R u15 Z519 15)⟩,⟨Z1318,Z4920,Z1318,Z1318⟩,⟨Z2095,Z5803,Z2095,Z2095⟩,⟨Z3124,Z6736,Z3124,Z3124⟩⟩,⟨⟨(R Z697 u46 46),(R Z4230 u84 84),(R Z7571 u104 104),(R Z697 u46 46)⟩,⟨Z1423,Z5113,Z1423,Z1423⟩,⟨(R u110 (R u106 Z2380 106) 110),Z6030,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u63 Z3269 63),(R Z6883 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z172,Z3595,(R Z7030 u108 108),Z172⟩,⟨(R Z914 u84 84),(R Z4544 u96 96),(R Z7757 u118 118),(R Z914 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5311 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R (R Z2697 u84 84) u100 100) 116),Z6256,(R u116 (R (R Z2697 u84 84) u100 100) 116),(R u116 (R (R Z2697 u84 84) u100 100) 116)⟩⟩,⟨⟨(R Z374 u24 24),Z3849,Z7192,(R Z374 u24 24)⟩,⟨(R u88 Z1218 88),(R Z4780 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1931,Z5594,Z1931,Z1931⟩,⟨(R Z2988 u42 42),(R Z6576 u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z579,Z4102,Z7332,Z579⟩,⟨Z1335,Z4975,Z1335,Z1335⟩,⟨(R u110 (R u106 Z2179 106) 110),Z5834,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3177,(R Z6772 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z718,Z4340,Z7599,Z718⟩,⟨Z1478,Z5160,Z1478,Z1478⟩,⟨Z2401,(R Z6076 u104 104),Z2401,Z2401⟩,⟨Z3326,Z6908,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3393,(R Z6915 u118 118),(R u1 Z5 1)⟩,⟨(R u15 Z730 15),Z4358,(R (R Z7616 u104 104) u118 118),(R u15 Z730 15)⟩,⟨Z1483,Z5168,Z1483,Z1483⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6094 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3617,Z7042,(R (R Z191 u84 84) u100 100)⟩,⟨Z924,Z4590,(R (R Z7777 u104 104) u108 108),Z924⟩,⟨(R u36 Z1725 36),Z5426,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u49 Z2706 49),Z6298,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z379 u24 24),Z3862,(R Z7200 u118 118),(R Z379 u24 24)⟩,⟨Z1235,Z4813,Z1235,Z1235⟩,⟨Z1943,(R Z5606 u96 96),Z1943,Z1943⟩,⟨(R u106 Z2994 106),Z6599,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z589,Z4112,Z7343,Z589⟩,⟨Z1340,Z4982,Z1340,Z1340⟩,⟨Z2189,Z5857,Z2189,Z2189⟩,⟨Z3199,Z6782,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3454,Z6961,(R u65 Z34 65)⟩,⟨(R u79 Z750 79),Z4422,(R Z7647 u108 108),(R u79 Z750 79)⟩,⟨Z1506,(R Z5229 u84 84),Z1506,Z1506⟩,⟨(R u113 Z2527 113),(R Z6142 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3682,Z7098,(R u65 Z238 65)⟩,⟨Z973,Z4640,Z973,Z973⟩,⟨(R Z1815 u100 100),Z5516,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2806,(R Z6423 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z446 65),Z3903,(R Z7236 u118 118),(R u65 Z446 65)⟩,⟨Z1286,(R Z4851 u96 96),Z1286,Z1286⟩,⟨(R Z2024 u104 104),Z5699,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3025 63),Z6671,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z618,Z4155,Z7423,Z618⟩,⟨Z1388,Z5024,Z1388,Z1388⟩,⟨Z2248,Z5962,Z2248,Z2248⟩,⟨(R u63 Z3237 63),(R Z6822 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3510,Z6986,(R u65 Z68 65)⟩,⟨(R u15 Z767 15),Z4468,Z7691,(R u15 Z767 15)⟩,⟨Z1533,(R Z5257 u84 84),Z1533,Z1533⟩,⟨(R u49 Z2548 49),Z6184,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z288,Z3724,(R Z7123 u108 108),Z288⟩,⟨(R Z1071 u86 86),Z4714,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1871,(R Z5539 u96 96),Z1871,Z1871⟩,⟨(R (R Z2882 u24 24) u52 52),Z6492,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨Z496,Z4018,Z7256,Z496⟩,⟨Z1302,Z4890,Z1302,Z1302⟩,⟨(R u36 Z2042 36),(R Z5743 u96 96),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z3093 u52 52),Z6719,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z669,(R Z4197 u84 84),(R Z7456 u108 108),Z669⟩,⟨Z1405,(R (R Z5062 u84 84) u96 96),Z1405,Z1405⟩,⟨(R u110 Z2328 110),(R Z6001 u104 104),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3257 127),Z6847,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3561,(R Z7009 u104 104),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4520 u96 96),Z7733,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5298 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6215 u108 108),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u79 Z328 79),Z3774,Z7176,(R u79 Z328 79)⟩,⟨Z1129,(R Z4757 u96 96),Z1129,Z1129⟩,⟨Z1913,Z5572,Z1913,Z1913⟩,⟨(R u113 Z2947 113),(R Z6544 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z543 79),Z4070,Z7282,(R u79 Z543 79)⟩,⟨Z1323,(R Z4929 u84 84),Z1323,Z1323⟩,⟨(R Z2108 u42 42),Z5809,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3140 63),Z6748,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u110 Z707 110),(R Z4242 u84 84),Z7580,(R u110 Z707 110)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5127 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u110 (R u106 Z2385 106) 110),Z6050,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u63 Z3274 63),Z6893,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R Z6927 u108 108),(R u65 Z21 65)⟩,⟨(R u15 Z735 15),Z4372,(R Z7632 u118 118),(R u15 Z735 15)⟩,⟨Z1493,Z5183,Z1493,Z1493⟩,⟨Z2454,Z6104,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z195 1),Z3632,(R Z7051 u118 118),(R u1 Z195 1)⟩,⟨Z935,Z4604,(R (R Z7798 u104 104) u108 108),Z935⟩,⟨(R u106 Z1758 106),Z5450,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2739 113),Z6311,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3868,Z7218,(R u88 Z391 88)⟩,⟨Z1247,Z4822,Z1247,Z1247⟩,⟨(R u110 Z1955 110),Z5628,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u106 Z3001 106),(R Z6611 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z594,Z4120,(R Z7348 u108 108),Z594⟩,⟨Z1356,(R Z4991 u96 96),Z1356,Z1356⟩,⟨Z2204,Z5863,Z2204,Z2204⟩,⟨(R Z3203 u46 46),(R Z6786 u104 104),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,Z6971,(R u1 Z40 1)⟩,⟨(R u79 Z754 79),Z4436,(R Z7655 u108 108),(R u79 Z754 79)⟩,⟨Z1510,(R Z5233 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2531 113),(R Z6150 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3688,(R Z7105 u118 118),(R u22 Z250 22)⟩,⟨(R (R Z995 u24 24) u52 52),Z4678,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u36 Z1822 36),Z5520,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2826 63),Z6446,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3955,Z7240,(R u65 Z452 65)⟩,⟨Z1290,(R Z4858 u96 96),Z1290,Z1290⟩,⟨Z2029,(R Z5719 u96 96),Z2029,Z2029⟩,⟨(R u127 Z3049 127),(R (R Z6684 u108 108) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4170,(R Z7429 u108 108),(R u15 Z632 15)⟩,⟨Z1393,Z5028,Z1393,Z1393⟩,⟨Z2252,Z5980,Z2252,Z2252⟩,⟨(R u63 Z3241 63),Z6829,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z87,Z3528,Z6992,Z87⟩,⟨(R u79 Z789 79),Z4480,Z7697,(R u79 Z789 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5264 u84 84) u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6192,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R Z296 u86 86),Z3739,(R Z7130 u104 104),(R Z296 u86 86)⟩,⟨(R u22 Z1081 22),Z4724,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1886,Z5553,Z1886,Z1886⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6506 u104 104),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u106 Z500 106),Z4034,(R Z7260 u108 108),(R u106 Z500 106)⟩,⟨Z1306,Z4898,Z1306,Z1306⟩,⟨Z2046,(R Z5751 u96 96),Z2046,Z2046⟩,⟨(R Z3097 u52 52),Z6723,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z683,(R Z4204 u84 84),(R (R Z7472 u104 104) u118 118),Z683⟩,⟨Z1409,(R Z5071 u84 84),Z1409,Z1409⟩,⟨Z2339,(R Z6010 u108 108),Z2339,Z2339⟩,⟨(R u127 Z3261 127),(R Z6861 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3575,(R Z7016 u104 104),(R u36 Z150 36)⟩,⟨(R u22 Z877 22),(R Z4532 u96 96),(R Z7741 u104 104),(R u22 Z877 22)⟩,⟨(R Z1630 u24 24),(R Z5303 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2635 113),Z6230,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3829,(R Z7181 u104 104),(R u79 Z340 79)⟩,⟨(R u88 Z1156 88),Z4766,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1922,Z5579,Z1922,Z1922⟩,⟨(R u113 Z2956 113),(R Z6552 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4078 u96 96),Z7295,(R u79 Z551 79)⟩,⟨Z1327,(R Z4935 u84 84),Z1327,Z1327⟩,⟨(R u106 Z2116 106),Z5813,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3154 127),Z6754,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z711,Z4314,Z7588,Z711⟩,⟨Z1447,Z5137,Z1447,Z1447⟩,⟨(R u110 Z2389 110),Z6062,(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u127 Z3296 127),(R Z6899 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,Z6936,(R u65 Z25 65)⟩,⟨(R u79 Z742 79),(R Z4380 u96 96),(R Z7636 u104 104),(R u79 Z742 79)⟩,⟨Z1497,(R (R Z5211 u84 84) u96 96),Z1497,Z1497⟩,⟨(R Z2478 u46 46),Z6118,(R Z2478 u46 46),(R Z2478 u46 46)⟩⟩,⟨⟨(R u1 Z213 1),Z3652,(R Z7066 u118 118),(R u1 Z213 1)⟩,⟨Z943,Z4612,(R Z7817 u118 118),Z943⟩,⟨(R u36 Z1773 36),(R Z5463 u96 96),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2750 u118 118),(R Z6342 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z406,Z3876,(R Z7222 u108 108),Z406⟩,⟨Z1262,(R Z4827 u96 96),Z1262,Z1262⟩,⟨(R (R Z1973 u104 104) u118 118),Z5648,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u106 Z3005 106),(R (R Z6636 u104 104) u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z605,Z4136,(R Z7357 u108 108),Z605⟩,⟨Z1369,(R Z5003 u96 96),Z1369,Z1369⟩,⟨Z2230,Z5870,Z2230,Z2230⟩,⟨(R u110 Z3215 110),Z6807,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R Z6975 u104 104),(R u1 Z44 1)⟩,⟨(R u15 Z759 15),Z4448,(R (R Z7668 u104 104) u108 108),(R u15 Z759 15)⟩,⟨(R u22 Z1514 22),(R Z5243 u84 84),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2535 113),Z6166,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3701,(R Z7111 u104 104),(R u22 Z263 22)⟩,⟨(R u22 Z1026 22),Z4688,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u36 Z1829 36),Z5526,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u127 Z2841 127),Z6454,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z3984 u84 84),(R Z7246 u118 118),(R Z482 u42 42)⟩,⟨Z1294,Z4873,Z1294,Z1294⟩,⟨Z2034,(R Z5723 u96 96),Z2034,Z2034⟩,⟨(R u127 Z3057 127),(R Z6710 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4178,(R Z7437 u104 104),(R u79 Z646 79)⟩,⟨Z1397,Z5043,Z1397,Z1397⟩,⟨(R u36 Z2262 36),Z5986,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u127 Z3249 127),(R Z6834 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3538,(R Z6996 u108 108),(R u1 Z104 1)⟩,⟨Z811,Z4494,(R Z7703 u118 118),Z811⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5277 u84 84),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2577 113),Z6200,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z300,Z3759,(R Z7150 u118 118),Z300⟩,⟨(R u22 Z1085 22),Z4733,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1896,Z5557,Z1896,Z1896⟩,⟨(R u49 Z2920 49),(R Z6516 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z506,Z4040,Z7266,Z506⟩,⟨Z1315,(R Z4910 u96 96),Z1315,Z1315⟩,⟨Z2050,Z5793,Z2050,Z2050⟩,⟨(R u116 Z3112 116),Z6730,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4218 u84 84),Z7567,(R Z694 u46 46)⟩,⟨Z1413,(R Z5104 u96 96),Z1413,Z1413⟩,⟨(R u110 Z2377 110),Z6026,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3266 63),(R Z6872 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3591,(R Z7025 u118 118),(R u36 Z160 36)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4539 u96 96),(R (R Z7749 u104 104) u108 108),(R (R Z911 u84 84) u86 86)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5308 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6246,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R u79 Z346 79),Z3842,Z7189,(R u79 Z346 79)⟩,⟨(R u88 Z1162 88),(R (R Z4773 u84 84) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1927,Z5584,Z1927,Z1927⟩,⟨Z2966,Z6567,Z2966,Z2966⟩⟩,⟨⟨Z562,Z4092,(R Z7305 u118 118),Z562⟩,⟨Z1331,(R Z4968 u96 96),Z1331,Z1331⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5829,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u127 Z3165 127),(R Z6762 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u110 Z715 110),(R Z4328 u96 96),(R Z7595 u118 118),(R u110 Z715 110)⟩,⟨Z1470,(R Z5147 u96 96),Z1470,Z1470⟩,⟨(R u110 (R u106 Z2393 106) 110),Z6070,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3323,Z6905,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3437,(R Z6941 u108 108),(R u65 Z29 65)⟩,⟨(R u79 Z746 79),Z4404,Z7643,(R u79 Z746 79)⟩,⟨(R u22 Z1502 22),(R Z5223 u84 84),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2515 49),Z6128,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3665,Z7076,(R u65 Z227 65)⟩,⟨(R Z965 u84 84),Z4628,(R (R Z7832 u104 104) u118 118),(R Z965 u84 84)⟩,⟨Z1809,(R Z5510 u96 96),Z1809,Z1809⟩,⟨(R u22 Z2769 22),Z6408,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,Z7228,(R u65 Z434 65)⟩,⟨Z1268,(R Z4838 u96 96),Z1268,Z1268⟩,⟨Z2001,(R Z5662 u96 96),Z2001,Z2001⟩,⟨(R u106 Z3010 106),(R Z6651 u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z614 u108 108),Z4144,(R (R Z7390 u108 108) u118 118),(R Z614 u108 108)⟩,⟨Z1376,(R Z5010 u96 96),Z1376,Z1376⟩,⟨(R Z2238 u108 108),Z5951,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3232 63),(R Z6813 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3496,Z6982,(R u65 Z64 65)⟩,⟨(R u15 Z763 15),Z4456,(R Z7681 u108 108),(R u15 Z763 15)⟩,⟨(R u22 Z1518 22),(R (R Z5247 u84 84) u96 96),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2540 113),Z6172,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z277,Z3716,Z7118,Z277⟩,⟨Z1063,Z4704,Z1063,Z1063⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5533 u96 96),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u127 Z2850 127),(R Z6474 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z486,(R Z4006 u96 96),(R Z7250 u104 104),Z486⟩,⟨Z1298,Z4880,Z1298,Z1298⟩,⟨Z2038,(R Z5730 u96 96),Z2038,Z2038⟩,⟨Z3068,Z6714,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z657 79),Z4186,Z7447,(R u79 Z657 79)⟩,⟨Z1401,Z5051,Z1401,Z1401⟩,⟨(R Z2318 u46 46),Z5991,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3253 127),Z6840,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3553,(R Z7002 u104 104),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4508,(R (R Z7716 u104 104) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5283 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6207 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3763,(R (R Z7165 u108 108) u118 118),(R u15 Z314 15)⟩,⟨(R u22 Z1095 22),Z4742,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1901,Z5562,Z1901,Z1901⟩,⟨(R u49 Z2932 49),Z6535,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4056 u84 84),(R (R Z7273 u104 104) u108 108),(R u15 Z524 15)⟩,⟨Z1319,(R Z4923 u84 84),Z1319,Z1319⟩,⟨Z2096,Z5805,Z2096,Z2096⟩,⟨(R u63 Z3127 63),Z6737,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z702,(R Z4232 u84 84),Z7572,Z702⟩,⟨Z1424,Z5114,Z1424,Z1424⟩,⟨(R u110 (R u106 Z2381 106) 110),Z6034,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u63 Z3270 63),Z6888,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z178,Z3613,(R Z7036 u118 118),Z178⟩,⟨(R Z915 u86 86),(R Z4546 u96 96),(R (R Z7761 u108 108) u118 118),(R Z915 u86 86)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5312 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R (R Z2698 u84 84) u100 100) 116),(R Z6274 u108 108),(R u116 (R (R Z2698 u84 84) u100 100) 116),(R u116 (R (R Z2698 u84 84) u100 100) 116)⟩⟩,⟨⟨Z375,Z3854,Z7193,Z375⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4781 u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z1934,(R Z5599 u96 96),Z1934,Z1934⟩,⟨(R Z2989 u42 42),(R Z6582 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z580,Z4104,Z7333,Z580⟩,⟨Z1336,Z4976,Z1336,Z1336⟩,⟨(R u110 (R u106 Z2180 106) 110),Z5836,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3182,(R Z6774 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z726 15),Z4348,Z7604,(R u15 Z726 15)⟩,⟨Z1479,Z5161,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6078,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3327,Z6909,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3394,Z6917,(R u1 Z18 1)⟩,⟨(R u15 Z731 15),Z4364,(R Z7617 u104 104),(R u15 Z731 15)⟩,⟨Z1490,Z5169,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6098,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3618,Z7044,(R (R Z192 u84 84) u100 100)⟩,⟨Z925,Z4592,(R (R Z7780 u104 104) u118 118),Z925⟩,⟨(R Z1737 u42 42),Z5427,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2707 49),Z6304,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3863,Z7215,(R u88 Z382 88)⟩,⟨Z1236,(R Z4815 u96 96),Z1236,Z1236⟩,⟨(R Z1945 u46 46),(R Z5607 u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2995,Z6600,Z2995,Z2995⟩⟩,⟨⟨Z590,Z4114,Z7344,Z590⟩,⟨Z1341,Z4985,Z1341,Z1341⟩,⟨Z2191,Z5858,Z2191,Z2191⟩,⟨(R Z3200 u46 46),Z6783,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨Z35,Z3455,Z6962,Z35⟩,⟨(R u79 Z751 79),Z4424,(R Z7650 u118 118),(R u79 Z751 79)⟩,⟨Z1507,(R Z5230 u84 84),Z1507,Z1507⟩,⟨(R u113 Z2528 113),(R Z6143 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3683,(R Z7100 u104 104),(R u65 Z239 65)⟩,⟨Z978,Z4644,Z978,Z978⟩,⟨Z1817,Z5517,Z1817,Z1817⟩,⟨(R u63 Z2814 63),(R Z6430 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3923,Z7237,(R u65 Z447 65)⟩,⟨Z1287,(R Z4855 u96 96),Z1287,Z1287⟩,⟨(R Z2025 u104 104),Z5703,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3036 63),Z6672,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4156,Z7424,(R u15 Z621 15)⟩,⟨Z1389,Z5025,Z1389,Z1389⟩,⟨Z2249,Z5964,Z2249,Z2249⟩,⟨(R u63 Z3238 63),(R Z6824 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3512,(R Z6987 u108 108),(R u65 Z69 65)⟩,⟨(R u15 Z768 15),(R Z4470 u96 96),(R Z7692 u108 108),(R u15 Z768 15)⟩,⟨Z1536,(R (R Z5259 u84 84) u96 96),Z1536,Z1536⟩,⟨(R u49 Z2549 49),Z6186,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z291,Z3733,(R Z7126 u118 118),Z291⟩,⟨(R Z1072 u86 86),Z4716,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1873,(R Z5540 u96 96),Z1873,Z1873⟩,⟨(R Z2883 u24 24),Z6494,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z497,Z4026,Z7257,Z497⟩,⟨Z1303,Z4892,Z1303,Z1303⟩,⟨(R u36 Z2043 36),(R Z5747 u96 96),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z3094,Z6720,Z3094,Z3094⟩⟩,⟨⟨Z671,(R Z4199 u84 84),(R Z7459 u118 118),Z671⟩,⟨Z1406,(R Z5064 u84 84),Z1406,Z1406⟩,⟨(R u110 Z2329 110),(R Z6003 u104 104),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3258 127),(R Z6849 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,Z7010,(R u65 Z130 65)⟩,⟨Z864,(R Z4522 u96 96),(R Z7734 u104 104),Z864⟩,⟨(R Z1627 u24 24),(R Z5299 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),(R Z6216 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3813,Z7177,(R u79 Z331 79)⟩,⟨(R Z1150 u24 24),Z4759,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1918,Z5573,Z1918,Z1918⟩,⟨(R u113 Z2952 113),Z6546,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z544 79),Z4072,(R (R Z7285 u108 108) u118 118),(R u79 Z544 79)⟩,⟨Z1324,(R Z4931 u84 84),Z1324,Z1324⟩,⟨(R u106 Z2110 106),Z5810,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3151 127),Z6749,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z708,(R Z4244 u84 84),(R Z7581 u104 104),Z708⟩,⟨(R Z1443 u96 96),Z5129,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6052,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3291 127),(R Z6894 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R Z6930 u118 118),(R u65 Z22 65)⟩,⟨(R u15 Z737 15),Z4374,Z7633,(R u15 Z737 15)⟩,⟨Z1494,Z5187,Z1494,Z1494⟩,⟨(R Z2475 u46 46),Z6106,(R Z2475 u46 46),(R Z2475 u46 46)⟩⟩,⟨⟨(R u1 Z200 1),Z3637,Z7052,(R u1 Z200 1)⟩,⟨Z937,Z4606,(R (R Z7801 u104 104) u118 118),Z937⟩,⟨(R Z1761 u100 100),(R Z5455 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2743 113),Z6312,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3873,Z7219,(R u88 Z393 88)⟩,⟨Z1248,Z4824,Z1248,Z1248⟩,⟨Z1957,Z5639,Z1957,Z1957⟩,⟨Z3002,(R Z6631 u104 104),Z3002,Z3002⟩⟩,⟨⟨Z599,(R Z4122 u84 84),(R Z7351 u118 118),Z599⟩,⟨Z1363,Z4993,Z1363,Z1363⟩,⟨Z2212,Z5864,Z2212,Z2212⟩,⟨(R u110 Z3209 110),(R Z6788 u108 108),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,Z6972,(R u1 Z41 1)⟩,⟨(R u79 Z755 79),Z4438,(R Z7658 u118 118),(R u79 Z755 79)⟩,⟨(R u22 Z1511 22),(R Z5234 u84 84),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2532 113),(R Z6151 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3692,Z7106,(R u22 Z259 22)⟩,⟨(R (R Z996 u24 24) u52 52),Z4680,(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R u36 Z1823 36),(R Z5521 u96 96),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u127 Z2834 127),Z6448,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z455,Z3976,(R Z7241 u104 104),Z455⟩,⟨Z1291,Z4868,Z1291,Z1291⟩,⟨(R u36 Z2031 36),(R Z5720 u96 96),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z3050 127),(R Z6686 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4172,(R Z7432 u118 118),(R u15 Z633 15)⟩,⟨Z1394,Z5030,Z1394,Z1394⟩,⟨(R u36 Z2259 36),Z5982,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3242 63),Z6830,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z88,Z3531,Z6993,Z88⟩,⟨(R u79 Z791 79),Z4482,(R Z7698 u104 104),(R u79 Z791 79)⟩,⟨(R Z1549 u96 96),(R (R Z5265 u84 84) u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6194,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R Z297 u86 86),Z3741,(R Z7135 u118 118),(R Z297 u86 86)⟩,⟨(R u22 Z1082 22),Z4726,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1892,Z5554,Z1892,Z1892⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6507 u104 104),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u106 Z501 106),Z4035,(R Z7263 u118 118),(R u106 Z501 106)⟩,⟨Z1307,Z4899,Z1307,Z1307⟩,⟨(R u36 Z2047 36),(R Z5752 u96 96),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u116 Z3099 116),(R Z6724 u104 104),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z688,(R Z4206 u84 84),(R Z7473 u104 104),Z688⟩,⟨Z1410,(R Z5072 u84 84),Z1410,Z1410⟩,⟨Z2341,(R Z6011 u108 108),Z2341,Z2341⟩,⟨(R u127 Z3263 127),(R (R Z6864 u104 104) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3578,(R (R Z7017 u104 104) u108 108),(R u36 Z154 36)⟩,⟨Z878,(R Z4534 u96 96),Z7742,Z878⟩,⟨(R Z1631 u24 24),(R Z5304 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2636 113),Z6232,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,(R Z7183 u108 108),(R u79 Z341 79)⟩,⟨(R u88 Z1158 88),Z4767,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1923,Z5581,Z1923,Z1923⟩,⟨(R u113 Z2958 113),(R Z6562 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4080 u96 96),Z7296,(R u79 Z555 79)⟩,⟨Z1328,(R Z4936 u84 84),Z1328,Z1328⟩,⟨Z2135,Z5815,Z2135,Z2135⟩,⟨(R u127 Z3162 127),Z6755,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u110 Z712 110),Z4320,(R Z7590 u104 104),(R u110 Z712 110)⟩,⟨Z1452,(R Z5139 u96 96),Z1452,Z1452⟩,⟨(R u110 Z2390 110),Z6063,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3298 127),Z6901,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3420,Z6937,(R u65 Z26 65)⟩,⟨(R u79 Z743 79),Z4388,(R Z7638 u108 108),(R u79 Z743 79)⟩,⟨Z1499,(R Z5216 u84 84),Z1499,Z1499⟩,⟨Z2479,Z6120,Z2479,Z2479⟩⟩,⟨⟨(R u65 Z221 65),Z3654,Z7070,(R u65 Z221 65)⟩,⟨Z960,Z4616,(R (R Z7821 u104 104) u118 118),Z960⟩,⟨(R u36 Z1774 36),Z5482,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2761,Z6346,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z414 1),Z3878,(R Z7225 u118 118),(R u1 Z414 1)⟩,⟨Z1264,Z4830,Z1264,Z1264⟩,⟨Z1977,(R Z5654 u96 96),Z1977,Z1977⟩,⟨Z3006,(R (R Z6647 u104 104) u118 118),Z3006,Z3006⟩⟩,⟨⟨Z608,Z4138,(R (R Z7378 u104 104) u108 108),Z608⟩,⟨Z1370,(R Z5006 u96 96),Z1370,Z1370⟩,⟨Z2235,Z5871,Z2235,Z2235⟩,⟨(R u110 Z3219 110),Z6808,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R Z6977 u108 108),(R u1 Z45 1)⟩,⟨(R u15 Z760 15),Z4450,(R (R Z7671 u104 104) u118 118),(R u15 Z760 15)⟩,⟨(R u22 Z1515 22),(R Z5244 u84 84),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2536 113),Z6167,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u22 Z264 22),Z3703,(R Z7113 u108 108),(R u22 Z264 22)⟩,⟨(R u22 Z1027 22),Z4692,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u36 Z1831 36),Z5528,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2846 127),Z6456,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z483 u42 42),Z3996,Z7247,(R Z483 u42 42)⟩,⟨Z1295,Z4875,Z1295,Z1295⟩,⟨(R u36 Z2035 36),(R Z5724 u96 96),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z3061 127),(R Z6711 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4180,(R Z7439 u108 108),(R u79 Z647 79)⟩,⟨Z1398,Z5045,Z1398,Z1398⟩,⟨Z2295,Z5987,Z2295,Z2295⟩,⟨(R u127 Z3250 127),(R Z6837 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3539,(R Z6999 u118 118),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4498,Z7706,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1553,(R Z5279 u84 84),Z1553,Z1553⟩,⟨Z2594,Z6202,Z2594,Z2594⟩⟩,⟨⟨(R u15 Z302 15),Z3760,(R (R Z7153 u104 104) u108 108),(R u15 Z302 15)⟩,⟨(R u22 Z1086 22),(R Z4734 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1897,Z5558,Z1897,Z1897⟩,⟨(R u49 Z2921 49),(R Z6526 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z512,Z4046,(R Z7267 u108 108),Z512⟩,⟨Z1316,Z4912,Z1316,Z1316⟩,⟨Z2054,Z5795,Z2054,Z2054⟩,⟨(R u116 Z3115 116),Z6731,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4222 u84 84),Z7568,(R Z695 u46 46)⟩,⟨Z1414,Z5106,Z1414,Z1414⟩,⟨(R u110 Z2378 110),Z6027,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u63 Z3267 63),(R (R Z6876 u108 108) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3593,Z7026,(R u36 Z161 36)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4540 u96 96),(R (R Z7752 u104 104) u118 118),(R (R Z912 u84 84) u86 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5309 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R Z2695 u84 84) 116),Z6250,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩⟩,⟨⟨Z349,Z3847,Z7190,Z349⟩,⟨Z1171,(R Z4775 u84 84),Z1171,Z1171⟩,⟨Z1928,Z5586,Z1928,Z1928⟩,⟨Z2976,Z6568,Z2976,Z2976⟩⟩,⟨⟨Z565,Z4098,(R Z7325 u104 104),Z565⟩,⟨Z1332,Z4970,Z1332,Z1332⟩,⟨(R u106 Z2171 106),Z5832,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3166 127),Z6764,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u110 Z716 110),Z4334,Z7596,(R u110 Z716 110)⟩,⟨Z1471,Z5157,Z1471,Z1471⟩,⟨(R u110 Z2394 110),(R Z6074 u104 104),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3324,Z6906,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3439,(R Z6944 u118 118),(R u65 Z30 65)⟩,⟨(R u79 Z747 79),Z4406,Z7644,(R u79 Z747 79)⟩,⟨Z1503,(R (R Z5224 u84 84) u96 96),Z1503,Z1503⟩,⟨(R u49 Z2524 49),Z6130,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3672,Z7095,(R u65 Z232 65)⟩,⟨(R Z966 u84 84),Z4634,(R (R Z7848 u108 108) u118 118),(R Z966 u84 84)⟩,⟨(R Z1812 u100 100),Z5512,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u22 Z2771 22),Z6410,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u65 Z437 65),Z3882,Z7229,(R u65 Z437 65)⟩,⟨Z1282,Z4845,Z1282,Z1282⟩,⟨Z2002,Z5683,Z2002,Z2002⟩,⟨Z3013,(R Z6652 u104 104),Z3013,Z3013⟩⟩,⟨⟨(R Z615 u108 108),(R Z4146 u96 96),(R Z7391 u108 108),(R Z615 u108 108)⟩,⟨Z1377,(R Z5011 u96 96),Z1377,Z1377⟩,⟨(R Z2240 u108 108),Z5958,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3233 63),(R Z6816 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,Z6983,(R u65 Z65 65)⟩,⟨(R u15 Z764 15),Z4460,(R Z7687 u118 118),(R u15 Z764 15)⟩,⟨Z1519,(R Z5252 u84 84),Z1519,Z1519⟩,⟨Z2541,Z6174,Z2541,Z2541⟩⟩,⟨⟨Z282,Z3719,Z7119,Z282⟩,⟨Z1064,Z4708,Z1064,Z1064⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5534 u96 96),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u127 Z2852 127),(R Z6476 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z488,(R Z4008 u96 96),Z7251,Z488⟩,⟨Z1299,Z4881,Z1299,Z1299⟩,⟨Z2039,(R Z5738 u96 96),Z2039,Z2039⟩,⟨Z3071,Z6715,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z658 79),Z4188,(R Z7448 u108 108),(R u79 Z658 79)⟩,⟨Z1402,Z5052,Z1402,Z1402⟩,⟨(R Z2319 u46 46),Z5992,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3254 127),(R Z6841 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3557,(R Z7004 u108 108),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4510,(R Z7717 u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5284 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6210,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u15 Z315 15),Z3764,(R Z7166 u108 108),(R u15 Z315 15)⟩,⟨(R u22 Z1096 22),(R Z4751 u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1907,Z5563,Z1907,Z1907⟩,⟨(R u113 Z2940 113),Z6536,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z530 15),Z4064,(R (R Z7276 u104 104) u118 118),(R u15 Z530 15)⟩,⟨Z1320,(R Z4924 u84 84),Z1320,Z1320⟩,⟨(R Z2104 u42 42),Z5806,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3128 63),(R Z6741 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z703,(R Z4234 u84 84),(R Z7573 u108 108),Z703⟩,⟨Z1430,Z5118,Z1430,Z1430⟩,⟨(R u110 Z2382 110),Z6036,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u63 Z3271 63),Z6889,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3614,Z7037,(R Z188 u84 84)⟩,⟨Z917,(R Z4548 u96 96),(R Z7768 u118 118),Z917⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5418,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R (R Z2699 u84 84) u100 100) 116),(R Z6286 u118 118),(R u116 (R (R Z2699 u84 84) u100 100) 116),(R u116 (R (R Z2699 u84 84) u100 100) 116)⟩⟩,⟨⟨(R Z376 u24 24),Z3858,(R Z7195 u104 104),(R Z376 u24 24)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4782 u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z1936,(R Z5600 u96 96),Z1936,Z1936⟩,⟨(R Z2990 u42 42),(R Z6583 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z581,Z4106,(R Z7336 u104 104),Z581⟩,⟨Z1337,Z4977,Z1337,Z1337⟩,⟨(R u110 (R u106 Z2181 106) 110),Z5853,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3188,(R Z6777 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z727 15),Z4350,Z7611,(R u15 Z727 15)⟩,⟨Z1480,Z5162,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6082 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3328,(R Z6910 u104 104),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3395,Z6920,(R u65 Z19 65)⟩,⟨(R u15 Z732 15),Z4366,Z7622,(R u15 Z732 15)⟩,⟨Z1491,Z5178,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6100,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3619,(R Z7046 u104 104),(R (R Z193 u84 84) u100 100)⟩,⟨Z926,Z4600,(R Z7785 u118 118),Z926⟩,⟨(R u106 Z1755 106),(R Z5432 u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2719 49),Z6306,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3864,Z7216,(R u88 Z385 88)⟩,⟨Z1238,Z4817,Z1238,Z1238⟩,⟨(R Z1946 u46 46),Z5621,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u106 Z2997 106),(R Z6603 u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z591,Z4116,Z7345,Z591⟩,⟨Z1343,Z4987,Z1343,Z1343⟩,⟨Z2193,Z5859,Z2193,Z2193⟩,⟨(R Z3201 u46 46),Z6784,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R Z6964 u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z752 79),(R Z4426 u96 96),Z7651,(R u79 Z752 79)⟩,⟨(R u22 Z1508 22),(R Z5231 u84 84),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2529 113),(R Z6144 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z244,Z3684,Z7101,Z244⟩,⟨Z984,Z4648,Z984,Z984⟩,⟨(R u36 Z1819 36),Z5518,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u63 Z2815 63),(R Z6432 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3927,Z7238,(R u65 Z449 65)⟩,⟨Z1288,(R Z4856 u96 96),Z1288,Z1288⟩,⟨(R Z2027 u104 104),Z5704,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3037 63),(R (R Z6682 u108 108) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4158,Z7425,(R u15 Z622 15)⟩,⟨Z1390,Z5026,Z1390,Z1390⟩,⟨(R u36 Z2250 36),Z5966,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3239 63),(R Z6827 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3514,(R Z6990 u118 118),(R u65 Z70 65)⟩,⟨(R u79 Z785 79),(R Z4472 u96 96),(R Z7695 u118 118),(R u79 Z785 79)⟩,⟨Z1545,(R (R Z5260 u84 84) u96 96),Z1545,Z1545⟩,⟨(R u49 Z2550 49),Z6188,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3735,Z7127,(R Z294 u86 86)⟩,⟨(R Z1074 u86 86),Z4718,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1879,(R Z5541 u96 96),Z1879,Z1879⟩,⟨(R (R Z2884 u24 24) u52 52),Z6496,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u106 Z498 106),Z4028,(R Z7258 u104 104),(R u106 Z498 106)⟩,⟨Z1304,Z4894,Z1304,Z1304⟩,⟨Z2044,(R Z5748 u96 96),Z2044,Z2044⟩,⟨(R Z3095 u52 52),Z6721,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z676,(R Z4200 u84 84),Z7460,Z676⟩,⟨Z1407,(R Z5069 u84 84),Z1407,Z1407⟩,⟨(R u110 Z2330 110),(R Z6004 u104 104),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3259 127),(R Z6851 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z139,Z3572,(R Z7011 u108 108),Z139⟩,⟨(R u22 Z875 22),(R Z4524 u96 96),(R Z7736 u108 108),(R u22 Z875 22)⟩,⟨(R Z1628 u24 24),(R Z5300 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6226 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3823,Z7178,(R u79 Z334 79)⟩,⟨(R Z1153 u24 24),Z4760,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1919,Z5575,Z1919,Z1919⟩,⟨(R u113 Z2953 113),Z6548,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z545 79),Z4074,(R Z7286 u108 108),(R u79 Z545 79)⟩,⟨Z1325,(R Z4933 u84 84),Z1325,Z1325⟩,⟨(R u106 Z2112 106),Z5811,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3152 127),Z6752,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z709,(R Z4250 u84 84),(R Z7586 u118 118),Z709⟩,⟨(R (R Z1445 u84 84) u96 96),Z5134,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u110 (R u106 Z2387 106) 110),Z6054,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u127 Z3292 127),Z6895,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,Z6934,(R u65 Z23 65)⟩,⟨(R u15 Z739 15),Z4376,Z7634,(R u15 Z739 15)⟩,⟨Z1495,Z5189,Z1495,Z1495⟩,⟨(R Z2476 u46 46),Z6108,(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨(R u1 Z201 1),Z3639,(R Z7061 u104 104),(R u1 Z201 1)⟩,⟨Z938,Z4608,(R Z7806 u118 118),Z938⟩,⟨Z1765,(R Z5460 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R Z6323 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3874,(R Z7220 u104 104),(R u88 Z396 88)⟩,⟨Z1259,Z4825,Z1259,Z1259⟩,⟨(R u110 Z1959 110),Z5641,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u106 Z3003 106),(R Z6632 u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z602,(R Z4124 u84 84),Z7352,Z602⟩,⟨Z1364,Z4998,Z1364,Z1364⟩,⟨Z2214,Z5865,Z2214,Z2214⟩,⟨Z3210,(R Z6791 u118 118),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,Z6973,(R u1 Z42 1)⟩,⟨(R u79 Z757 79),Z4440,Z7659,(R u79 Z757 79)⟩,⟨Z1512,(R (R Z5236 u84 84) u96 96),Z1512,Z1512⟩,⟨(R u113 Z2533 113),(R Z6152 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3694,Z7107,(R u22 Z261 22)⟩,⟨Z1023,Z4684,Z1023,Z1023⟩,⟨(R u36 Z1825 36),Z5523,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2837 127),Z6450,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z459,Z3978,Z7242,Z459⟩,⟨Z1292,Z4871,Z1292,Z1292⟩,⟨Z2032,(R Z5721 u96 96),Z2032,Z2032⟩,⟨(R u127 Z3051 127),(R Z6687 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4174,Z7433,(R u15 Z634 15)⟩,⟨Z1395,Z5032,Z1395,Z1395⟩,⟨(R u36 Z2260 36),Z5984,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u63 Z3247 63),Z6831,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3534,(R Z6994 u104 104),(R u1 Z91 1)⟩,⟨(R u79 Z793 79),Z4490,Z7699,(R u79 Z793 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5266 u84 84) u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6195,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R Z298 u86 86),Z3756,(R Z7143 u118 118),(R Z298 u86 86)⟩,⟨(R u22 Z1083 22),Z4728,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1893,Z5555,Z1893,Z1893⟩,⟨Z2912,(R Z6514 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u106 Z504 106),Z4036,Z7264,(R u106 Z504 106)⟩,⟨Z1308,Z4900,Z1308,Z1308⟩,⟨(R u36 Z2048 36),Z5791,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u116 Z3106 116),(R Z6726 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z692,(R (R Z4210 u84 84) u96 96),Z7478,Z692⟩,⟨Z1411,Z5102,Z1411,Z1411⟩,⟨Z2347,(R Z6012 u108 108),Z2347,Z2347⟩,⟨Z3264,(R (R Z6867 u104 104) u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z158,Z3582,(R (R Z7020 u104 104) u118 118),Z158⟩,⟨Z879,(R Z4536 u96 96),(R Z7746 u118 118),Z879⟩,⟨Z1659,(R Z5305 u84 84),Z1659,Z1659⟩,⟨(R u116 Z2678 116),Z6234,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u79 Z343 79),Z3831,(R Z7186 u118 118),(R u79 Z343 79)⟩,⟨(R u88 Z1159 88),(R Z4770 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1924,Z5582,Z1924,Z1924⟩,⟨Z2961,(R Z6563 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z556 79),Z4086,(R Z7300 u104 104),(R u79 Z556 79)⟩,⟨Z1329,Z4957,Z1329,Z1329⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5824,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u127 Z3163 127),(R Z6757 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u110 Z713 110),Z4322,Z7591,(R u110 Z713 110)⟩,⟨Z1464,(R Z5144 u96 96),Z1464,Z1464⟩,⟨(R u110 (R u106 Z2391 106) 110),Z6064,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R Z3316 u96 96),Z6902,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3432,Z6938,(R u65 Z27 65)⟩,⟨(R u79 Z744 79),Z4390,(R Z7641 u118 118),(R u79 Z744 79)⟩,⟨Z1500,(R Z5218 u84 84),Z1500,Z1500⟩,⟨(R (R Z2505 u104 104) u108 108),Z6124,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z225 65),Z3658,Z7073,(R u65 Z225 65)⟩,⟨Z961,Z4620,(R (R (R Z7825 u104 104) u108 108) u118 118),Z961⟩,⟨Z1783,Z5504,Z1783,Z1783⟩,⟨Z2767,Z6404,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z415 1),Z3879,Z7226,(R u1 Z415 1)⟩,⟨Z1265,Z4834,Z1265,Z1265⟩,⟨Z1978,(R Z5659 u96 96),Z1978,Z1978⟩,⟨(R u106 Z3007 106),(R (R Z6648 u104 104) u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z612,Z4140,(R (R Z7381 u104 104) u118 118),Z612⟩,⟨Z1371,(R Z5008 u96 96),Z1371,Z1371⟩,⟨(R Z2236 u108 108),Z5915,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u110 Z3222 110),Z6809,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R Z6980 u118 118),(R u65 Z62 65)⟩,⟨(R u15 Z761 15),Z4452,(R Z7672 u104 104),(R u15 Z761 15)⟩,⟨Z1516,(R Z5245 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2537 113),Z6168,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3704,(R Z7116 u118 118),(R u22 Z267 22)⟩,⟨(R u22 Z1031 22),Z4694,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u36 Z1833 36),Z5530,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u127 Z2847 127),Z6460,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4000,Z7248,(R Z484 u42 42)⟩,⟨Z1296,Z4878,Z1296,Z1296⟩,⟨(R u36 Z2036 36),(R Z5728 u96 96),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3062 127),(R Z6712 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4182,(R Z7442 u118 118),(R u79 Z648 79)⟩,⟨Z1399,Z5046,Z1399,Z1399⟩,⟨Z2312,Z5988,Z2312,Z2312⟩,⟨(R u127 Z3251 127),Z6838,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,Z7000,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4500,(R Z7710 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5281 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2607 49),Z6204,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3761,(R (R Z7156 u104 104) u118 118),(R u15 Z308 15)⟩,⟨(R u22 Z1093 22),Z4737,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1899,Z5560,Z1899,Z1899⟩,⟨(R u49 Z2926 49),Z6530,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z518 15),Z4050,(R Z7270 u118 118),(R u15 Z518 15)⟩,⟨Z1317,Z4917,Z1317,Z1317⟩,⟨Z2083,Z5802,Z2083,Z2083⟩,⟨(R Z3120 u108 108),Z6733,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z696 u46 46),(R Z4224 u84 84),Z7569,(R Z696 u46 46)⟩,⟨Z1415,Z5111,Z1415,Z1415⟩,⟨(R u110 (R u106 Z2379 106) 110),Z6028,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u63 Z3268 63),(R Z6877 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z162,Z3594,(R (R Z7029 u108 108) u118 118),Z162⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4542 u96 96),(R Z7753 u104 104),(R (R Z913 u84 84) u86 86)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5310 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R (R Z2696 u84 84) u100 100) 116),Z6254,(R u116 (R (R Z2696 u84 84) u100 100) 116),(R u116 (R (R Z2696 u84 84) u100 100) 116)⟩⟩,⟨⟨Z353,Z3848,Z7191,Z353⟩,⟨Z1181,(R Z4776 u84 84),Z1181,Z1181⟩,⟨Z1930,(R Z5587 u96 96),Z1930,Z1930⟩,⟨Z2978,(R Z6575 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z577,Z4100,(R Z7327 u108 108),Z577⟩,⟨Z1334,Z4973,Z1334,Z1334⟩,⟨(R u106 Z2172 106),Z5833,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3175,Z6768,Z3175,Z3175⟩⟩,⟨⟨(R u110 Z717 110),Z4336,Z7597,(R u110 Z717 110)⟩,⟨Z1473,Z5159,Z1473,Z1473⟩,⟨(R u110 Z2398 110),(R Z6075 u104 104),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3325,Z6907,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3451,Z6959,(R u65 Z31 65)⟩,⟨(R u79 Z748 79),Z4408,(R Z7645 u104 104),(R u79 Z748 79)⟩,⟨Z1504,(R Z5226 u84 84),Z1504,Z1504⟩,⟨(R u113 Z2525 113),Z6132,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3675,Z7096,(R u65 Z233 65)⟩,⟨(R Z967 u84 84),Z4636,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1813 u100 100),Z5513,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u22 Z2773 22),Z6412,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R Z7231 u104 104),(R u65 Z440 65)⟩,⟨Z1283,Z4848,Z1283,Z1283⟩,⟨Z2015,Z5694,Z2015,Z2015⟩,⟨Z3018,(R Z6654 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z616 u108 108),(R Z4148 u96 96),Z7411,(R Z616 u108 108)⟩,⟨Z1381,Z5021,Z1381,Z1381⟩,⟨Z2241,Z5959,Z2241,Z2241⟩,⟨(R u63 Z3234 63),Z6818,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,Z6984,(R u65 Z66 65)⟩,⟨(R u15 Z765 15),Z4464,Z7688,(R u15 Z765 15)⟩,⟨(R u22 Z1520 22),(R Z5254 u84 84),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2546 49),Z6176,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z284,Z3721,(R Z7121 u104 104),Z284⟩,⟨Z1069,Z4710,Z1069,Z1069⟩,⟨(R (R u36 Z1843 36) u52 52),(R Z5536 u96 96),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2859,(R Z6487 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u106 Z489 106),Z4014,(R Z7252 u108 108),(R u106 Z489 106)⟩,⟨Z1300,Z4882,Z1300,Z1300⟩,⟨Z2040,(R Z5739 u96 96),Z2040,Z2040⟩,⟨Z3087,Z6716,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z659 79),(R Z4194 u84 84),(R Z7451 u118 118),(R u79 Z659 79)⟩,⟨Z1403,Z5053,Z1403,Z1403⟩,⟨(R u110 Z2326 110),Z5995,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3255 127),(R Z6843 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3559,(R Z7007 u118 118),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4512,(R (R Z7725 u108 108) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5288 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6212,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u15 Z318 15),Z3765,Z7173,(R u15 Z318 15)⟩,⟨(R (R u22 Z1097 22) u24 24),Z4754,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z1911,Z5564,Z1911,Z1911⟩,⟨(R u113 Z2943 113),Z6540,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4066,(R Z7277 u104 104),(R u15 Z531 15)⟩,⟨Z1321,(R (R Z4926 u84 84) u96 96),Z1321,Z1321⟩,⟨(R Z2105 u42 42),Z5807,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3137 63),(R Z6743 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z705,(R Z4238 u84 84),(R Z7576 u118 118),Z705⟩,⟨Z1436,Z5119,Z1436,Z1436⟩,⟨(R u110 Z2383 110),Z6038,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u63 Z3272 63),Z6891,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3615,Z7040,(R Z189 u100 100)⟩,⟨Z922,(R Z4550 u96 96),(R Z7774 u118 118),Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5419,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z6290,Z2700,Z2700⟩⟩,⟨⟨(R Z377 u24 24),Z3860,Z7196,(R Z377 u24 24)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4800,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z1937,(R Z5602 u96 96),Z1937,Z1937⟩,⟨(R Z2991 u42 42),(R Z6584 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z585,Z4108,(R Z7338 u108 108),Z585⟩,⟨Z1338,Z4978,Z1338,Z1338⟩,⟨(R u106 Z2182 106),Z5854,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3195,Z6780,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z728 15),Z4354,(R Z7612 u104 104),(R u15 Z728 15)⟩,⟨Z1481,Z5163,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6083 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3357,Z6911,Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33027 ok33027)
