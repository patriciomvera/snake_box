import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s26747 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 57349) (lf 57349)) (node (lf 15100813465) (lf 9150593946049359642640) (lf 15100813465) (lf 15100813465)) (node (lf 178127595151426) (lf 1004392886789505044) (lf 178127595151426) (lf 178127595151426)) (node (lf 7449731119) (lf 8707664924895688933396) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 1008913528579162128) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964941) (lf 1134992876326256668) (lf 59926403964941) (lf 59926403964941)) (node (lf 16309215443) (lf 122606687223846) (lf 16309215443) (lf 16309215443)) (node (lf 66528305946681) (lf 828752497295687716) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1220629) (lf 1080971124630487086) (lf 1220629) (lf 1220629)) (node (lf 133602945163411) (lf 1080959575597154350) (lf 133602945163411) (lf 133602945163411)) (node (lf 139103322218715) (lf 122610311200836) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007679) (lf 7748461266753439596586) (lf 1007679) (lf 1007679))) (node (node (lf 33537050976269) (lf 684626312492679184) (lf 33537050976269) (lf 33537050976269)) (node (lf 136901614297241) (lf 1008919572671742016) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852564549) (lf 8707601870102859120652) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 945859281344299068) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 125355869642914) (lf 783709902341521432) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175256455500754599946) (lf 122605479329812) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17248952557) (lf 8707709960891962720276) (lf 17248952557) (lf 17248952557))) (node (node (lf 95117487743109) (lf 963877532842246168) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460010125) (lf 9298167905236374257692) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 122606955724842) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 90165859614756) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 1135014320695902262) (lf 1237015) (lf 1237015)) (node (lf 64324987412501) (lf 8265123225404600696878) (lf 64324987412501) (lf 64324987412501)) (node (lf 16980353181) (lf 111057050402890) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 828760193877082162) (lf 1958079) (lf 1958079))) (node (node (lf 121508719763613) (lf 7895981161854204739600) (lf 121508719763613) (lf 121508719763613)) (node (lf 9224227824150620029098) (lf 1135043453861691456) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577781927) (lf 846753700457709580) (lf 16577781927) (lf 16577781927)) (node (lf 3424565) (lf 1062952873400860732) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 3825524773) (lf 981868287690801176) (lf 3825524773) (lf 3825524773)) (node (lf 15906611341) (lf 1004406082002976804) (lf 15906611341) (lf 15906611341)) (node (lf 9224480056519836713138) (lf 1098959680724205588) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 981891931620196380) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664260774) (lf 819749694476828716) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526426882073) (lf 1004423675128807474) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329366109) (lf 945846087607533604) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1253401) (lf 136350381572160) (lf 1253401) (lf 1253401)) (node (lf 93694038668630720082395158) (lf 131948912050228) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 106390194929471083827036192) (lf 134155384815696) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249018081) (lf 97862441107506) (lf 17249018081) (lf 17249018081))) (node (node (lf 778263) (lf 819734300642934800) (lf 778263) (lf 778263)) (node (lf 35738221912093) (lf 9298140915524447191126) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846266603) (lf 6125057704176870785044) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 129749620490308) (lf 3547567) (lf 3547567)))) (node (node (node (lf 83572548485252) (lf 3506559) (lf 83572548485252) (lf 83572548485252)) (node (lf 129205167055019) (lf 6715389547731715719196) (lf 129205167055019) (lf 129205167055019)) (node (lf 130856783569038) (lf 1062939679261450276) (lf 130856783569038) (lf 130856783569038)) (node (lf 2023543) (lf 8707628904894762926116) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1008900885470511148) (lf 1204243) (lf 1204243)) (node (lf 7583834157) (lf 8043744281021662281772) (lf 7583834157) (lf 7583834157)) (node (lf 120410684874907) (lf 122608163520572) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224522429) (lf 828753596270444582) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6107144219) (lf 1117010368419266646) (lf 6107144219) (lf 6107144219)) (node (lf 66524279136309) (lf 8265069186607118663734) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990885) (lf 6936642381429482881036) (lf 1990885) (lf 1990885)) (node (lf 3391763) (lf 101160975892536) (lf 3391763) (lf 3391763))) (node (node (lf 8191210140627507527822) (lf 1080943082922835984) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 532543) (lf 1004406080392364044) (lf 532543) (lf 532543)) (node (lf 13429788191944845590572) (lf 8707610881700160389140) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178833)))) (node (node (node (node (lf 90119) (lf 3539291) (lf 90119) (lf 90119)) (node (lf 319523) (lf 9298275985030361579536) (lf 319523) (lf 319523)) (node (lf 1459221259480481796) (lf 1004400583371014164) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194287) (lf 828743699994705940) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887580933094851559428) (lf 1134986279256350736) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4094009357) (lf 9297996768450533867548) (lf 4094009357) (lf 4094009357)) (node (lf 16309182611) (lf 1004423674323501094) (lf 16309182611) (lf 16309182611)) (node (lf 13872528070710259286072) (lf 846766894597242916) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10182836931263069331474) (lf 113262784528436) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1089971177395601554) (lf 837765192497971246) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14832853149) (lf 134153237332036) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 8117414162626811232298) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280084) (lf 9150269686876188377104) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136351858475160) (lf 1008923970718318656) (lf 136351858475160) (lf 136351858475160)) (node (lf 2007269) (lf 765688907164893196) (lf 2007269) (lf 2007269)) (node (lf 3309861) (lf 945859281344315452) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (node (lf 3691372583) (lf 9150368770466037219352) (lf 3691372583) (lf 3691372583)) (node (lf 14698537163) (lf 1098983322371915796) (lf 14698537163) (lf 14698537163)) (node (lf 7852679219) (lf 81369766592532) (lf 7852679219) (lf 7852679219))) (node (node (lf 11611021453) (lf 1116999920173121560) (lf 11611021453) (lf 11611021453)) (node (lf 846771849111306380) (lf 8264925065921484406828) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 65426915254343) (lf 1099000916034355242) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980598971) (lf 90165322760228) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691175955) (lf 1008913531397734458) (lf 3691175955) (lf 3691175955)) (node (lf 31339638464533) (lf 9150666020136072118318) (lf 31339638464533) (lf 31339638464533)) (node (lf 778327) (lf 1004423676739420234) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 846774591849726002) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719730829) (lf 9297933711458680799248) (lf 121508719730829) (lf 121508719730829)) (node (lf 1548349) (lf 9150548944137946316878) (lf 1548349) (lf 1548349)) (node (lf 2040037) (lf 8707709956493916209164) (lf 2040037) (lf 2040037)) (node (lf 3506487) (lf 9002956967253887303740) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 1134990677303099416) (lf 1400875) (lf 1400875)) (node (lf 129757137682572) (lf 122606552924196) (lf 129757137682572) (lf 129757137682572)) (node (lf 13724936103172250681444) (lf 747687703466000420) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222795) (lf 1134996726765027356) (lf 11745222795) (lf 11745222795)) (node (lf 4362461229) (lf 837764092986343468) (lf 4362461229) (lf 4362461229)) (node (lf 1549304248486510616) (lf 1004406083345154104) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 114852675792889672658419772) (lf 1098968476817227812) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330573028832560988180) (lf 963883580894396494) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135802102669491) (lf 1008919572671742004) (lf 135802102669491) (lf 135802102669491)) (node (lf 1153045214564941984) (lf 1098993765584617535) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3187075) (lf 990889780731117618) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 1008885487811067920) (lf 1319055) (lf 1319055)) (node (lf 68723570810909) (lf 9150593986731289870426) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040943787) (lf 6936714443421567451156) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 120952453791812) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2885787659) (lf 123158389325859) (lf 2885787659) (lf 2885787659)) (node (lf 8633913990596238000266) (lf 8264916049926136627228) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192721) (lf 1099000915631702052) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147447) (lf 801730898189238308) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 1116987276527599660) (lf 5570453523) (lf 5570453523)) (node (lf 925713) (lf 9298122878036193493036) (lf 925713) (lf 925713)) (node (lf 9224371956933029609626) (lf 1004418178241675324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104127525053) (lf 846767994779959334) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10537361547) (lf 1080983770423492698) (lf 10537361547) (lf 10537361547)) (node (lf 8120639543) (lf 981886979388473402) (lf 8120639543) (lf 8120639543)) (node (lf 1990887) (lf 8707529812508821061644) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 7748542339243313807416) (lf 3293461) (lf 3293461))) (node (node (lf 4362346525) (lf 8043708236831480463376) (lf 4362346525) (lf 4362346525)) (node (lf 1564859) (lf 122604942311436) (lf 1564859) (lf 1564859)) (node (lf 15906726061) (lf 6936741465019331723284) (lf 15906726061) (lf 15906726061)) (lf 3342673)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 6420241640352802766872) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511682) (lf 1004406080929234964) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911023) (lf 8707691946493453205524) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652997286160605188) (lf 878296495538143256) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 59927477723173) (lf 1080949679992602652) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832787605) (lf 1099000915765919782) (lf 14832787605) (lf 14832787605)) (node (lf 17249018101) (lf 846766895805202468) (lf 17249018101) (lf 17249018101))) (node (node (lf 86321931657363) (lf 131954482479156) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638579237) (lf 963865983540789294) (lf 31339638579237) (lf 31339638579237)) (node (lf 16980386013) (lf 6375997510) (lf 16980386013) (lf 16980386013)) (node (lf 2056439) (lf 8707809052178392956970) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186389) (lf 702640711002193936) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064487979) (lf 1008926169741606976) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443547813) (lf 6789203536828359393292) (lf 16443547813) (lf 16443547813)) (node (lf 3309867) (lf 1098981670956613692) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 963853888912785432) (lf 100617059360903) (lf 100617059360903)) (node (lf 14698504331) (lf 1004393987374891044) (lf 14698504331) (lf 14698504331)) (node (lf 16846332147) (lf 7748542319452104507412) (lf 16846332147) (lf 16846332147))) (node (node (lf 6346382602072256233604) (lf 89620667072540) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763625100) (lf 819749693805723692) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 47834326425623) (lf 97862910771250) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250171) (lf 1098968476817080356) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893319) (lf 113262784528448) (lf 10268893319) (lf 10268893319)) (node (lf 64325524299813) (lf 1135007169977434164) (lf 64325524299813) (lf 64325524299813)) (node (lf 1827031) (lf 122609640030288) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 9002857882564526833714) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615939724) (lf 783705504295010320) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064504349) (lf 9150566958536455831630) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449976939) (lf 945832893065232396) (lf 7449976939) (lf 7449976939)) (node (lf 3506491) (lf 9003074060844199149628) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1368199) (lf 3391869) (lf 1368199) (lf 1368199)) (node (lf 90068884532266470469812234) (lf 8043744270026546003992) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028331806795) (lf 90166329475108) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104933028083) (lf 6789167521225479897124) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892968591) (lf 107213926858796) (lf 13892968591) (lf 13892968591)) (node (lf 925743) (lf 963864884029161516) (lf 925743) (lf 925743)) (node (lf 50033349713947) (lf 122607895183416) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792886373586534460) (lf 7453250308979743342630) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416393367) (lf 1080977173353726030) (lf 12416393367) (lf 12416393367)) (node (lf 9076653869361651925158) (lf 1080981565829988404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942181) (lf 134155384815704) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 846777890384609336) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 819734301314039824) (lf 1269903) (lf 1269903)) (node (lf 139100906021021) (lf 14965833791) (lf 139100906021021) (lf 139100906021021)) (node (lf 9224444023324234301610) (lf 7748371182666264117268) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211591) (lf 1098993765584617542) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597722763) (lf 878297594512916496) (lf 9597722763) (lf 9597722763)) (node (lf 4094009387) (lf 6862972507520915324956) (lf 4094009387) (lf 4094009387)) (node (lf 1513271053890756624) (lf 860288695038050342) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16712130775) (lf 801730899531415588) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 107214061076526) (lf 12013707411) (lf 12013707411)) (node (lf 32439284441139) (lf 9298167914032467279916) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555816989) (lf 111057050353732) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513899808129212) (lf 91264163282982) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698111123) (lf 1117015865977405536) (lf 14698111123) (lf 14698111123)) (node (lf 66524816023605) (lf 8043744288718243676218) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925315) (lf 6789140486433576091660) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 1098979471933440056) (lf 3490073) (lf 3490073))) (node (node (lf 6509830169) (lf 8265105194513416765456) (lf 6509830169) (lf 6509830169)) (node (lf 96718788228421268288241696) (lf 1004418175020449804) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104396091565) (lf 9002776801278559600660) (lf 139104396091565) (lf 139104396091565)) (lf 3293523)))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 3557138469) (lf 8264916047727113371672) (lf 3557138469) (lf 3557138469)) (node (lf 1663051) (lf 1004413777510744084) (lf 1663051) (lf 1663051)) (node (lf 7584211025) (lf 7453331363877431509012) (lf 7584211025) (lf 7584211025))) (node (node (lf 95118293049483) (lf 878304192119652376) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739125925) (lf 8855364982673246896156) (lf 130303739125925) (lf 130303739125925)) (node (lf 14765670548) (lf 122606955561002) (lf 14765670548) (lf 14765670548)) (node (lf 2056315) (lf 90164651655204) (lf 2056315) (lf 2056315))) (node (node (lf 10537345173) (lf 963877534855512118) (lf 10537345173) (lf 10537345173)) (node (lf 33538661834773) (lf 1116988373153087534) (lf 33538661834773) (lf 33538661834773)) (node (lf 139103322218653) (lf 122610311200838) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 828760192534904882) (lf 2023663) (lf 2023663))) (node (node (lf 88521223348365) (lf 9297861653864642740240) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399648923) (lf 1117015860944044096) (lf 103916399648923) (lf 103916399648923)) (node (lf 1958119) (lf 828739302619283468) (lf 1958119) (lf 1958119)) (node (lf 3277107) (lf 8707773033276978577468) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1155205) (lf 3277173) (lf 1155205) (lf 1155205)) (node (lf 1035923583015338118) (lf 9150404799263056248856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 1004400584444756004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 1098959680724140052) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 878304192388087836) (lf 5301723147) (lf 5301723147)) (node (lf 96218744414351) (lf 1008900880973856812) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553951382) (lf 97862910869554) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727732084845) (lf 945846087204864036) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429642899) (lf 123156241842240) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593222676) (lf 1135009369000722484) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 70925010280529) (lf 122610311200848) (lf 70925010280529) (lf 70925010280529)) (node (lf 17249050873) (lf 1098976173398458418) (lf 17249050873) (lf 17249050873))) (node (node (lf 270359) (lf 8264925050528321617936) (lf 270359) (lf 270359)) (node (lf 68723570860061) (lf 9298239990318203011150) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449960523) (lf 1098955282677628940) (lf 7449960523) (lf 7449960523)) (node (lf 3408193) (lf 134148203790404) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1253511) (lf 3359103) (lf 1253511) (lf 1253511)) (node (lf 129204361732267) (lf 9150666008041444212760) (lf 129204361732267) (lf 129204361732267)) (node (lf 43435743043599) (lf 122606553071652) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980582645) (lf 7453250307880231714852) (lf 16980582645) (lf 16980582645))) (node (node (lf 10035389081661512728588) (lf 107213926957100) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 532525) (lf 1116987273641459756) (lf 532525) (lf 532525)) (node (lf 121510733439131) (lf 1004423675531460664) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067049149) (lf 8707664934791293583398) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12416458905) (lf 981902379597906006) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 1117024657037197364) (lf 1515577) (lf 1515577)) (node (lf 876579) (lf 1099008059235991647) (lf 876579) (lf 876579)) (node (lf 3195149) (lf 101159767932984) (lf 3195149) (lf 3195149))) (node (node (lf 1564823) (lf 927820693310537744) (lf 1564823) (lf 1564823)) (node (lf 138551150198940) (lf 860278797688422412) (lf 138551150198940) (lf 138551150198940)) (node (lf 13429788193594314408036) (lf 6789149498030877360148) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195211) (lf 134148203937872) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11476787339) (lf 107212047908880) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 85766202359836) (lf 24741897609229) (lf 24741897609229)) (node (lf 12470404365078690807826) (lf 105014501081126) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781975) (lf 828752495953510436) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 963877534318641198) (lf 12013756563) (lf 12013756563)) (node (lf 92487031319405306755432466) (lf 837765192095268910) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1567305453124927516) (lf 115454224400447) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1056887) (lf 1098969576328855590) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 1135043458626453624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543129) (lf 9298167921729048674362) (lf 4362543129) (lf 4362543129)) (node (lf 1876069) (lf 738667310071709708) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 1098979471933505592) (lf 3490077) (lf 3490077))) (node (node (lf 10805813401) (lf 8855419019271705673744) (lf 10805813401) (lf 10805813401)) (node (lf 614467) (lf 1098983321835044876) (lf 614467) (lf 614467)) (node (lf 16980484269) (lf 801722102230433812) (lf 16980484269) (lf 16980484269)) (lf 3178841))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 9298167898639304491024) (lf 15100813457) (lf 15100813457)) (node (lf 178125514752004) (lf 860278798225293332) (lf 178125514752004) (lf 178125514752004)) (node (lf 16175194347) (lf 9002812830075578630164) (lf 16175194347) (lf 16175194347))) (node (node (lf 7453250302387237781643) (lf 1080953530431176720) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094009381) (lf 837755296893321244) (lf 4094009381) (lf 4094009381)) (node (lf 14430134419) (lf 945860936248999974) (lf 14430134419) (lf 14430134419)) (node (lf 13872528070710259515448) (lf 8707691955289546227748) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 29139004497941) (lf 1116999921649516590) (lf 29139004497941) (lf 29139004497941)) (node (lf 133603213598867) (lf 1116988373152989230) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709890977949) (lf 129755190755396) (lf 123709890977949) (lf 123709890977949)) (node (lf 974943) (lf 828755795830571050) (lf 974943) (lf 974943))) (node (node (lf 51129237020685) (lf 7895891089861657165840) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416630936) (lf 1080977167783411776) (lf 12416630936) (lf 12416630936)) (node (lf 7852564517) (lf 6936723446222775697420) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 103359999148092) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335435) (lf 3260771) (lf 1335435) (lf 1335435)) (node (lf 125355399856260) (lf 7895990173451506008088) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175328513094792527882) (lf 1004423673115541524) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140753663541484) (lf 9002857866071852417044) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731940485) (lf 981891931351760920) (lf 9731940485) (lf 9731940485)) (node (lf 130304812884133) (lf 9298239962830412316700) (lf 130304812884133) (lf 130304812884133)) (node (lf 48934106587207) (lf 1004423674591936554) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599027) (lf 1062939679261229092) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677910035) (lf 102265520652346) (lf 1677910035) (lf 1677910035)) (node (lf 33538930286629) (lf 8855446057362144362542) (lf 33538930286629) (lf 33538930286629)) (node (lf 1826911) (lf 122609103142986) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 9002839868166017318962) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386137229) (lf 8264916043329066860560) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150620029082) (lf 8043744299713359953998) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1974503) (lf 7453331359479384997900) (lf 1974503) (lf 1974503)) (node (lf 3359031) (lf 1098981670956695612) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 11074183301) (lf 11074183301)) (node (lf 466983) (lf 1008889885857677336) (lf 466983) (lf 466983)) (node (lf 15839494346) (lf 105014366863396) (lf 15839494346) (lf 15839494346)) (node (lf 2007157) (lf 9003074038853966594068) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 1008913529384468508) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260750) (lf 8264961094718503436332) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 66526963769369) (lf 1062972119552196658) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329366077) (lf 9002956954059747770404) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48932092846101) (lf 136352529055808) (lf 48932092846101) (lf 48932092846101)) (node (lf 93696104730989123407855638) (lf 136347495432244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 140752589668572) (lf 122609640079442) (lf 140752589668572) (lf 140752589668572)) (node (lf 17248952545) (lf 1098976173398556722) (lf 17248952545) (lf 17248952545))) (node (node (lf 86441664369572614215221262) (lf 79169132593168) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311917) (lf 8855446079352376918102) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906726091) (lf 6272631656766815633428) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 134148203872324) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 6862963500321660567580) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192783) (lf 1062972118612672548) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147507) (lf 9002776810074652622884) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422724115) (lf 1008913530458210348) (lf 3422724115) (lf 3422724115)) (node (lf 7583670289) (lf 8265105209906579554348) (lf 7583670289) (lf 7583670289)) (node (lf 9224371956933029675210) (lf 103358791147580) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527069) (lf 828753596807315494) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107127827) (lf 1135024766928781398) (lf 6107127827) (lf 6107127827)) (node (lf 35737953558553) (lf 8043744286519220420662) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 666609715362562060) (lf 1876163) (lf 1876163)) (node (lf 3178773) (lf 1062950674377506872) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 1116971880478670864) (lf 1318945) (lf 1318945)) (node (lf 516155) (lf 105012756250636) (lf 516155) (lf 516155)) (node (lf 13429788193594314358828) (lf 9002758786880050085908) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3211601)))) (node (node (node (node (lf 155659) (lf 3244381) (lf 155659) (lf 155659)) (node (lf 352291) (lf 702645109048705048) (lf 352291) (lf 352291)) (node (lf 56630687948871) (lf 828743699524943892) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943823) (lf 828743700665794580) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887652990688889487364) (lf 1134986279256612880) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7315365933) (lf 927827290380304412) (lf 7315365933) (lf 7315365933)) (node (lf 133605361344659) (lf 1062954526560845862) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710125068344) (lf 7453331372673524531236) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10182836929063844724740) (lf 117660831105076) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1089973376418857106) (lf 8264979110216524578862) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16980353243) (lf 134148203995204) (lf 16980353243) (lf 16980353243)) (node (lf 2105583) (lf 8707709972986590625834) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280076) (lf 9297843639466133225488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 136351858475160) (lf 1080981565829988416) (lf 136351858475160) (lf 136351858475160)) (node (lf 1876133) (lf 7748398199865981878284) (lf 1876133) (lf 1876133)) (node (lf 3326245) (lf 103359999164476) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3260781) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6912663591) (lf 819738698689445912) (lf 6912663591) (lf 6912663591)) (node (lf 15772278987) (lf 1098959680724262932) (lf 15772278987) (lf 15772278987)) (node (lf 8255332403) (lf 1098959680724041748) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537246853) (lf 1135014318682636312) (lf 10537246853) (lf 10537246853)) (node (lf 1062952877763674276) (lf 8855220876281263800364) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48934106488855) (lf 1004403883919212594) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846315739) (lf 945846087204782116) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691175943) (lf 1116999922454822970) (lf 3691175943) (lf 3691175943)) (node (lf 64325255864357) (lf 837769590141796404) (lf 64325255864357) (lf 64325255864357)) (node (lf 778319) (lf 1062960569982378058) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 846774592386596914) (lf 8658067553) (lf 8658067553))) (node (node (lf 6936696433977169445004) (lf 783705503489703952) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738222026805) (lf 9298122896727891165262) (lf 35738222026805) (lf 35738222026805)) (node (lf 2040049) (lf 9002857861673805905932) (lf 2040049) (lf 2040049)) (node (lf 3359035) (lf 990895278289256508) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9666409167489918418951) (lf 3187075) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 32438747504683) (lf 7896134288639582126104) (lf 32438747504683) (lf 32438747504683)) (node (lf 15839494284) (lf 909832139095752740) (lf 15839494284) (lf 15839494284)) (node (lf 13724918087124272316468) (lf 747687704002871332) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892706443) (lf 1135014318951071772) (lf 13892706443) (lf 13892706443)) (node (lf 3154485265) (lf 8855274919476792344620) (lf 3154485265) (lf 3154485265)) (node (lf 1549304248956297240) (lf 122607895085112) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 114852675792889672658288700) (lf 9003074047650059616292) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330573028833030774806) (lf 963883583041880142) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 101717107859607) (lf 1080977167783411764) (lf 101717107859607) (lf 101717107859607)) (node (lf 140752589668512) (lf 1099000918718709842) (lf 140752589668512) (lf 140752589668512)) (node (lf 3219847) (lf 1098976173398622258) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 1080943082922737680) (lf 1564833) (lf 1564833)) (node (lf 68723570745373) (lf 9150666047623862812768) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846250187) (lf 738671707312914452) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 134148203937860) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033271307) (lf 878285499884830736) (lf 5033271307) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 8855211860285916020764) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271053890756686) (lf 860280998456541222) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7986667575) (lf 801730898323456036) (lf 7986667575) (lf 7986667575))) (node (node (lf 82814444134824463330082835) (lf 1116999921515298860) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7583834129) (lf 8855419034664868462636) (lf 7583834129) (lf 7583834129)) (node (lf 9224371956382669815962) (lf 122608163684412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131228) (lf 8117414160427787976742) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550643867) (lf 1117012567442522202) (lf 12550643867) (lf 12550643867)) (node (lf 66524279136281) (lf 1008908577555349562) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 9002677717688710758412) (lf 1892547) (lf 1892547)) (node (lf 3326229) (lf 909828285704781880) (lf 3326229) (lf 3326229))) (node (node (lf 6509830173) (lf 9150512881256066826256) (lf 6509830173) (lf 6509830173)) (node (lf 1564855) (lf 1004413776973873164) (lf 1564855) (lf 1564855)) (node (lf 139104396091621) (lf 765693305211404308) (lf 139104396091621) (lf 139104396091621)) (lf 3162451)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 774702702281457688) (lf 1400995) (lf 1400995)) (node (lf 12027664488512300269574) (lf 81370236354580) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040714415) (lf 9002839851673342902292) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720907) (lf 878297595049787416) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403915789) (lf 1134992876326354972) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443400341) (lf 1004400584847409194) (lf 16443400341) (lf 16443400341)) (node (lf 16712114361) (lf 8117414159328276348964) (lf 16712114361) (lf 16712114361))) (node (node (lf 10268876947) (lf 138551552344116) (lf 10268876947) (lf 10268876947)) (node (lf 31339638579221) (lf 981880382318706734) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101304989) (lf 14965932102) (lf 15101304989) (lf 15101304989)) (node (lf 2056431) (lf 9002956957358282653738) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186381) (lf 7600761199080276983824) (lf 103914386186381) (lf 103914386186381)) (node (lf 94905178124558541550665754) (lf 1080983764853276736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449927751) (lf 6936777489418304241676) (lf 7449927751) (lf 7449927751)) (node (lf 3326251) (lf 7748542341442337062972) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 1008889885857579032) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772246155) (lf 860280998322323492) (lf 15772246155) (lf 15772246155)) (node (lf 16443662547) (lf 909808494495481876) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 107212853116956) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 837764092583641132) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 122607492431922) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846119099) (lf 7748542328248197529636) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282175639) (lf 117660831105088) (lf 12282175639) (lf 12282175639)) (node (lf 64325524299797) (lf 102258876825652) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827023) (lf 6376063056) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 97861233049650) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414155484147122316) (lf 7600842263873569800208) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860085) (lf 9150593980134220103758) (lf 68723570860085) (lf 68723570860085)) (node (lf 8255283307) (lf 945832893065248780) (lf 8255283307) (lf 8255283307)) (node (lf 3522875) (lf 111055641034820) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532267569981440010) (lf 8855401009271242670104) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535523139599) (lf 122606553006116) (lf 44535523139599) (lf 44535523139599)) (node (lf 16712114419) (lf 6936741473815424745508) (lf 16712114419) (lf 16712114419))) (node (node (lf 7600842263877932630150) (lf 819749701120606252) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362461201) (lf 981879282807078956) (lf 4362461201) (lf 4362461201)) (node (lf 104576584825608357357961242) (lf 1004418177973239864) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245805) (lf 765703201487142950) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10805780629) (lf 1117005970372755534) (lf 10805780629) (lf 10805780629)) (node (lf 9076653869361651925142) (lf 1135024762163740724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 1062972122370768988) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 846777890921480248) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 9150404794865009737744) (lf 1564827) (lf 1564827)) (node (lf 139100905906333) (lf 129755190755423) (lf 139100905906333) (lf 139100905906333)) (node (lf 1941613) (lf 738671708655091732) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 120952453791814) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10403029131) (lf 107212047810576) (lf 10403029131) (lf 10403029131)) (node (lf 3020251149) (lf 783712101364776988) (lf 3020251149) (lf 3020251149)) (node (lf 1728595) (lf 1004403883113906214) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 8707664933691781955620) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 95668450885678) (lf 14161191059) (lf 14161191059)) (node (lf 30240126951443) (lf 9150666019036560490540) (lf 30240126951443) (lf 30240126951443)) (node (lf 68725718605853) (lf 122609103093828) (lf 68725718605853) (lf 68725718605853)) (node (lf 9335178535360133824700) (lf 909818389160558630) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12550627467) (lf 1135030264486920288) (lf 12550627467) (lf 12550627467)) (node (lf 3825639449) (lf 8855401027962940342330) (lf 3825639449) (lf 3825639449)) (node (lf 1990851) (lf 6936714439023520940044) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 945857082723811384) (lf 3375389) (lf 3375389))) (node (node (lf 4362346513) (lf 8855401004873196158992) (lf 4362346513) (lf 4362346513)) (node (lf 1597507) (lf 122604942458892) (lf 1597507) (lf 1597507)) (node (lf 16175177901) (lf 6789203541226405904404) (lf 16175177901) (lf 16175177901)) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 6778429477) (lf 8855211858086892765208) (lf 6778429477) (lf 6778429477)) (node (lf 58829979639883) (lf 81370236452884) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194641) (lf 846758099175309332) (lf 7584194641) (lf 7584194641))) (node (node (lf 10537246859) (lf 107212584779800) (lf 10537246859) (lf 10537246859)) (node (lf 103915460059277) (lf 8043744272225569259548) (lf 103915460059277) (lf 103915460059277)) (node (lf 16376283284) (lf 122606955577386) (lf 16376283284) (lf 16376283284)) (node (lf 8389615707) (lf 909817289648930852) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268876933) (lf 1008913531129298998) (lf 10268876933) (lf 10268876933)) (node (lf 64325524299827) (lf 1135002771931004974) (lf 64325524299827) (lf 64325524299827)) (node (lf 2072797) (lf 129749620613190) (lf 2072797) (lf 2072797)) (node (lf 2023647) (lf 828760192669122610) (lf 2023647) (lf 2023647))) (node (node (lf 103914654638229) (lf 6420241635954756255760) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399583387) (lf 1135030259721961536) (lf 103916399583387) (lf 103916399583387)) (node (lf 2023655) (lf 7748461250260765179916) (lf 2023655) (lf 2023655)) (node (lf 3309875) (lf 9002920938456868274236) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1220741) (lf 3309941) (lf 1220741) (lf 1220741)) (node (lf 1035927981061849222) (lf 8855274908481676066840) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906611403) (lf 860288694903832612) (lf 15906611403) (lf 15906611403)) (node (lf 16846315731) (lf 945837291514511380) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154239495) (lf 89620667170844) (lf 3154239495) (lf 3154239495)) (node (lf 131403384971431) (lf 1080958476085526572) (lf 131403384971431) (lf 131403384971431)) (node (lf 135254830145686) (lf 122607492530226) (lf 135254830145686) (lf 135254830145686)) (node (lf 68727732084797) (lf 90165859713060) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12282159239) (lf 123158389325888) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 113254932676660) (lf 1499191) (lf 1499191)) (node (lf 106390194929471084095537232) (lf 129749620613200) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249050865) (lf 1098976173398474802) (lf 17249050865) (lf 17249050865))) (node (node (lf 778273) (lf 8855220860888101011472) (lf 778273) (lf 778273)) (node (lf 35738221977645) (lf 8265123247394833252438) (lf 35738221977645) (lf 35738221977645)) (node (lf 8255266891) (lf 8707809035685718540300) (lf 8255266891) (lf 8255266891)) (node (lf 3440961) (lf 945866977925742660) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1187973) (lf 3383707) (lf 1187973) (lf 1187973)) (node (lf 102815948431499) (lf 9298239960631389061144) (lf 102815948431499) (lf 102815948431499)) (node (lf 130856783569098) (lf 990896932388569124) (lf 130856783569098) (lf 130856783569098)) (node (lf 16712114405) (lf 765702101975515172) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731956877) (lf 927848737165393964) (lf 9731956877) (lf 9731956877)) (node (lf 368657) (lf 1135001672419377196) (lf 368657) (lf 368657)) (node (lf 138003542139083) (lf 1062972119954849848) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719085) (lf 9002812839971183280166) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 828750302635278484) (lf 1008923975214694486) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35737953558581) (lf 1135039055815114804) (lf 35737953558581) (lf 35737953558581)) (node (lf 106994141370981130044981282) (lf 1099008066416705644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 909828284765208632) (lf 3293453) (lf 3293453))) (node (node (lf 1826967) (lf 963849490866372624) (lf 1826967) (lf 1826967)) (node (lf 1135011022429847708) (lf 1004396184787566604) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 110016824881924623630630956) (lf 6936723450620822208532) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3244363) (lf 1099008059235991632) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13624270987) (lf 927848735286345744) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964965) (lf 963856087936040988) (lf 59926403964965) (lf 59926403964965)) (node (lf 12470512451469747699730) (lf 122606687125542) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781943) (lf 828752496087728164) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 1008901984982138926) (lf 14161240211) (lf 14161240211)) (node (lf 92487031319406406267060242) (lf 95661807009838) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1567320846287716380) (lf 122609640030276) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1056863) (lf 9002812842170206535722) (lf 1056863) (lf 1056863))) (node (node (lf 1286173) (lf 6346364587667236257808) (lf 1286173) (lf 1286173)) (node (lf 8120705081) (lf 9298239979323086733370) (lf 8120705081) (lf 8120705081)) (node (lf 7852630117) (lf 7748371178268217606156) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 103358791188540) (lf 3522845) (lf 3522845))) (node (node (lf 10805813393) (lf 9150566924451595370512) (lf 10805813393) (lf 10805813393)) (node (lf 680003) (lf 1098955282677751820) (lf 680003) (lf 680003)) (node (lf 9298240007368016167084) (lf 801722102901522452) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3211609))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 155653) (lf 155653)) (node (lf 1008894837687255184) (lf 9150666003643397701648) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1459221259480481796) (lf 1004393986301149204) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194343) (lf 6936804515414115024916) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 1080971122617221136) (lf 1155085) (lf 1155085)) (node (lf 3020201997) (lf 8043618171436002656284) (lf 3020201997) (lf 3020201997)) (node (lf 16309248211) (lf 1004418176765280294) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445950812216) (lf 9002839860469435924516) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29139004465157) (lf 10939269172) (lf 29139004465157) (lf 29139004465157)) (node (lf 837769598262853778) (lf 1135002771930906670) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1810651) (lf 129749620613188) (lf 1810651) (lf 1810651)) (node (lf 115457138689183988937637950) (lf 8707691958588081111082) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51131384569877) (lf 8264825971336519286800) (lf 51131384569877) (lf 51131384569877)) (node (lf 16644513974) (lf 1135020364117164096) (lf 16644513974) (lf 16644513974)) (node (lf 6778560549) (lf 8707610877302113878028) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 1062952873400762428) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3178861) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 8264925054926368129048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175328519691862294538) (lf 1062930883168428052) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1990771) (lf 81368558632980) (lf 1990771) (lf 1990771))) (node (node (lf 95118293082253) (lf 1008913529116033048) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 783720896652492844) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426915254355) (lf 1062972119015325738) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980599019) (lf 1098968476817063972) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691192343) (lf 107214866481210) (lf 3691192343) (lf 3691192343)) (node (lf 33538930286613) (lf 9150593962542034059310) (lf 33538930286613) (lf 33538930286613)) (node (lf 794719) (lf 1004418179181199434) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 846774591044419634) (lf 2105473) (lf 2105473))) (node (node (lf 121506572181645) (lf 8855211853688846254096) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150619963546) (lf 8265105228598277226574) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2040039) (lf 846753701128798220) (lf 2040039) (lf 2040039)) (node (lf 3408183) (lf 945859281747066940) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 466981) (lf 1080947480969347096) (lf 466981) (lf 466981)) (node (lf 14765605004) (lf 90166329376804) (lf 14765605004) (lf 14765605004)) (node (lf 68727597867061) (lf 6936723459416915230756) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745239183) (lf 1080971123422527516) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664227982) (lf 8855256905078282829868) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549304248956297302) (lf 1098983324385181746) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 68727329235005) (lf 990882084149723172) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330428900450345598996) (lf 138549404860480) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730989123407757334) (lf 138546787123252) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709958095008) (lf 1062964968028889170) (lf 123709958095008) (lf 123709958095008)) (node (lf 1157563659344281824) (lf 945853784188928050) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1319067) (lf 927820693310439440) (lf 1319067) (lf 1319067)) (node (lf 68723839311901) (lf 9150666042126304673878) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906726059) (lf 6567779561946705330196) (lf 15906726059) (lf 15906726059)) (node (lf 3195205) (lf 115454627168324) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006739467) (lf 107213926793251) (lf 1006739467) (lf 1006739467)) (node (lf 8633913991695816810658) (lf 774704902110019612) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 53331750412305) (lf 1098983323445657636) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147495) (lf 6789203550022498926628) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570207763) (lf 1080958479508570156) (lf 5570207763) (lf 5570207763)) (node (lf 532497) (lf 8855401020266358947884) (lf 532497) (lf 532497)) (node (lf 8191345281055680184474) (lf 122608163536956) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527037) (lf 9002839861568947552294) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6107389979) (lf 1008926174237950042) (lf 6107389979) (lf 6107389979)) (node (lf 66524816023607) (lf 9150593966940080570422) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876131) (lf 666609716033650700) (lf 1876131) (lf 1876131)) (node (lf 3227925) (lf 1098979471933341752) (lf 3227925) (lf 3227925))) (node (node (lf 2214830105) (lf 1134986279256588304) (lf 2214830105) (lf 2214830105)) (node (lf 516151) (lf 76972189843468) (lf 516151) (lf 516151)) (node (lf 139104396091627) (lf 6567806583544469602324) (lf 139104396091627) (lf 139104396091627)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277149) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 8264843990133075312664) (lf 417827) (lf 417827)) (node (lf 47834057990151) (lf 1004403881905946644) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943791) (lf 7748461254658811691028) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652997286160605194) (lf 1135014318145765392) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7315234829) (lf 981870486714056732) (lf 7315234829) (lf 7315234829)) (node (lf 8929206034056095482002) (lf 1062972118746890278) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130805) (lf 846766895268331556) (lf 16712130805) (lf 16712130805))) (node (node (lf 10182836931262867980292) (lf 119859854393396) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8929061901273685835922) (lf 9297996778346138517550) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832853149) (lf 134155384815684) (lf 14832853149) (lf 14832853149)) (node (lf 2105567) (lf 93463186538538) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736230924) (lf 6346382602065745772560) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16644513944) (lf 1117010363385823296) (lf 16644513944) (lf 16644513944)) (node (lf 16443613413) (lf 765688908372852748) (lf 16443613413) (lf 16443613413)) (node (lf 3424553) (lf 990895278289109052) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 83567179104280) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893197963) (lf 1099000914557960212) (lf 13893197963) (lf 13893197963)) (node (lf 7718199347) (lf 909808493555925012) (lf 7718199347) (lf 7718199347))) (node (node (lf 11610988677) (lf 774708756574732316) (lf 11610988677) (lf 11610988677)) (node (lf 1062944631225090188) (lf 9150368781461153497132) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426915254295) (lf 1004406082942500914) (lf 65426915254295) (lf 65426915254295)) (node (lf 16846315707) (lf 90165859631140) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 1135009371618508858) (lf 5838921751) (lf 5838921751)) (node (lf 64325255864341) (lf 100059853537332) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843423) (lf 1099000918181838922) (lf 1843423) (lf 1843423)) (node (lf 8658067521) (lf 8117414167024857743410) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117288054694580748428) (lf 6715398548333900709904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738222026781) (lf 8265123242996786741326) (lf 35738222026781) (lf 35738222026781)) (node (lf 136355549855972) (lf 76970512121868) (lf 136355549855972) (lf 136355549855972)) (node (lf 3391803) (lf 1062952873400926268) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1171591) (lf 3219847) (lf 1171591) (lf 1171591)) (node (lf 90068884532267570048622626) (lf 8265069170114444247064) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1695823) (lf 1004413778584485924) (lf 1695823) (lf 1695823)) (node (lf 13724936101522781798452) (lf 8707610890496253411364) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11745222791) (lf 783720904101576748) (lf 11745222791) (lf 11745222791)) (node (lf 532527) (lf 9297996777246626889772) (lf 532527) (lf 532527)) (node (lf 51133398278219) (lf 122607895101496) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 6936741474914936373286) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330573028833030774804) (lf 1008919577168183374) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 135802102669479) (lf 981902372551442484) (lf 135802102669479) (lf 135802102669479)) (node (lf 843877) (lf 129757338239064) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 9003074055346641010738) (lf 3252619) (lf 3252619))) (node (node (lf 1826977) (lf 1116971880478572560) (lf 1826977) (lf 1826977)) (node (lf 103916399599773) (lf 9298240000213807661152) (lf 103916399599773) (lf 103916399599773)) (node (lf 16846250155) (lf 738671707447132180) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 1099008059235991620) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2885804043) (lf 878287698908119056) (lf 2885804043) (lf 2885804043)) (node (lf 1417261) (lf 9297933718055750565916) (lf 1417261) (lf 1417261)) (node (lf 1513262256791076880) (lf 860285396503117862) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16712130803) (lf 801730898994544676) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659219) (lf 1135001675037114412) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161132335120) (lf 8855446056262632734764) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 1810525) (lf 1004423675799896124) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 8707709970787567370278) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698127515) (lf 1135026965952036954) (lf 14698127515) (lf 14698127515)) (node (lf 4362543157) (lf 1080966172667019322) (lf 4362543157) (lf 4362543157)) (node (lf 1892515) (lf 6125057699778824273932) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 101160975990840) (lf 3375385) (lf 3375385))) (node (node (lf 2214797329) (lf 9298086833846011674640) (lf 2214797329) (lf 2214797329)) (node (lf 1564847) (lf 76972189941772) (lf 1564847) (lf 1564847)) (node (lf 16175177957) (lf 7748398204264028389396) (lf 16175177957) (lf 16175177957)) (lf 3227987)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 774702703086764056) (lf 1466531) (lf 1466531)) (node (lf 12027736546106338197510) (lf 122605479165972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8855513644349823500462) (lf 846758098370002964) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95117487743115) (lf 107212584681496) (lf 95117487743115) (lf 95117487743115)) (node (lf 59927477723149) (lf 7896134290838605381660) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443482261) (lf 1004403883382341674) (lf 16443482261) (lf 16443482261)) (node (lf 17249018041) (lf 8707709969688055742500) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537312403) (lf 100066497396790) (lf 10537312403) (lf 10537312403)) (node (lf 64325255864371) (lf 1008901980485582894) (lf 64325255864371) (lf 64325255864371)) (node (lf 16980386013) (lf 122609640030278) (lf 16980386013) (lf 16980386013)) (node (lf 2056415) (lf 1098971775352111146) (lf 2056415) (lf 2056415))) (node (node (lf 121506572230797) (lf 8264843985735028801552) (lf 121506572230797) (lf 121506572230797)) (node (lf 94905178124558541550600218) (lf 1135026961187029056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7986798663) (lf 9002812825677532119052) (lf 7986798663) (lf 7986798663)) (node (lf 3326257) (lf 909830484728037436) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630683653) (lf 3178869) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 1116976278525083672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416439435) (lf 1004396186398179364) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662515) (lf 9002920916466635718676) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 878301993364799516) (lf 3154255887) (lf 3154255887)) (node (lf 3154468903) (lf 94562295382060) (lf 3154468903) (lf 3154468903)) (node (lf 135254830145746) (lf 122607492448306) (lf 135254830145746) (lf 135254830145746)) (node (lf 9298289549712696230074) (lf 909817290588504100) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429659287) (lf 119857706909760) (lf 14429659287) (lf 14429659287)) (node (lf 64324987297813) (lf 1008908577555300404) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843297) (lf 14965997648) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 97861904138290) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414157133615890572) (lf 7895990169053459496976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 33539064438813) (lf 9298167932724164952142) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315742795) (lf 1098955282677547020) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 115454224416836) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 102816082665643) (lf 8265123213309972791320) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535523106831) (lf 945860936114782244) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980549875) (lf 765702101170208804) (lf 16980549875) (lf 16980549875))) (node (node (lf 1187857) (lf 878301994438541356) (lf 1187857) (lf 1187857)) (node (lf 7583834159) (lf 1008900880973955116) (lf 7583834159) (lf 7583834159)) (node (lf 104576584825608357357895706) (lf 105015709204536) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 6936777503711955402790) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 101715631349909) (lf 1135020368882270286) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651826838) (lf 1080987063388209204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942183) (lf 1099000919389798492) (lf 942183) (lf 942183)) (node (lf 3490055) (lf 8707709980683172020280) (lf 3490055) (lf 3490055))) (node (node (lf 1826971) (lf 9297978747454954586128) (lf 1826971) (lf 1826971)) (node (lf 103916332482716) (lf 860277698176778252) (lf 103916332482716) (lf 103916332482716)) (node (lf 68726792478765) (lf 8707601874500905631764) (lf 68726792478765) (lf 68726792478765)) (node (lf 3260743) (lf 9002956974950468698186) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11476770955) (lf 878301992559493136) (lf 11476770955) (lf 11476770955)) (node (lf 7315234859) (lf 9297942725255005323292) (lf 7315234859) (lf 7315234859)) (node (lf 50033618214931) (lf 860290894061338662) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 9002812838871671652388) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 107214061174830) (lf 12013723795) (lf 12013723795)) (node (lf 92487031319406406334308386) (lf 9298239971626505338924) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 68725987057693) (lf 6375997508) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872510601273245884) (lf 91264834371622) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14698111115) (lf 1117024662070427760) (lf 14698111115) (lf 14698111115)) (node (lf 8120639541) (lf 9298140900131284402234) (lf 8120639541) (lf 8120639541)) (node (lf 1990819) (lf 738667309400621068) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 990893079266000952) (lf 3391773) (lf 3391773))) (node (node (lf 6509830161) (lf 9150548910053085855760) (lf 6509830161) (lf 6509830161)) (node (lf 565315) (lf 1004423672578670604) (lf 565315) (lf 565315)) (node (lf 16980484325) (lf 6936777493816350752788) (lf 16980484325) (lf 16980484325)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 9150359763266782461976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 50033081278475) (lf 122605479264276) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132323242064) (lf 7748479269057321205780) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11610988683) (lf 927848735823216664) (lf 11610988683) (lf 11610988683)) (node (lf 130304812884139) (lf 8855401011470265925660) (lf 130304812884139) (lf 130304812884139)) (node (lf 134155184259220) (lf 93464864358442) (lf 134155184259220) (lf 134155184259220)) (node (lf 8389615675) (lf 90165322743844) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312389) (lf 1080971125167358006) (lf 10537312389) (lf 10537312389)) (node (lf 29140480991253) (lf 8265105211006091182126) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810589) (lf 134148203995206) (lf 1810589) (lf 1810589)) (node (lf 2023615) (lf 828760193340211250) (lf 2023615) (lf 2023615))) (node (node (lf 103914654638221) (lf 774698304234946576) (lf 103914654638221) (lf 103914654638221)) (node (lf 138001394393259) (lf 1117024657037197376) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892519) (lf 8707691942095406694412) (lf 1892519) (lf 1892519)) (node (lf 3326259) (lf 945859281344397372) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (node (lf 8486322024707295297670) (lf 927825091357048856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832722061) (lf 1004403882979688484) (lf 14832722061) (lf 14832722061)) (node (lf 16846315699) (lf 9002956945263654748180) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723143) (lf 107212853215260) (lf 5301723143) (lf 5301723143)) (node (lf 131403384938639) (lf 1116987273641361452) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526963769431) (lf 1004418177570586674) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727731888189) (lf 1062939679261327396) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 14429642887) (lf 131952334995520) (lf 14429642887) (lf 14429642887)) (node (lf 31339772796967) (lf 117653516058676) (lf 31339772796967) (lf 31339772796967)) (node (lf 106390194929471084095537184) (lf 129757338239056) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050849) (lf 909824987169898546) (lf 17249050849) (lf 17249050849))) (node (node (lf 221207) (lf 9150368766067990708240) (lf 221207) (lf 221207)) (node (lf 35738221977629) (lf 8855419057754612645974) (lf 35738221977629) (lf 35738221977629)) (node (lf 7181262891) (lf 9002956940865608237068) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 111056580591684) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1253509) (lf 3408255) (lf 1253509) (lf 1253509)) (node (lf 129205167038635) (lf 6420241642551826022428) (lf 129205167038635) (lf 129205167038635)) (node (lf 122059683872910) (lf 1004423674189283364) (lf 122059683872910) (lf 122059683872910)) (node (lf 16980549861) (lf 7748398213060121411620) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805715085) (lf 963877534184423468) (lf 10805715085) (lf 10805715085)) (node (lf 925741) (lf 8043708252224643252268) (lf 925741) (lf 925741)) (node (lf 121510733373595) (lf 1099000916973879352) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719037) (lf 6936804525309719674918) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269787) (lf 1008923977362178134) (lf 1269787) (lf 1269787)) (node (lf 3825655861) (lf 1116992771199598646) (lf 3825655861) (lf 3825655861)) (node (lf 1892581) (lf 6051198665889813790732) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 101160439021624) (lf 3326221) (lf 3326221))) (node (node (lf 1564815) (lf 981863889644290064) (lf 1564815) (lf 1564815)) (node (lf 138551150084252) (lf 1004400582834143244) (lf 138551150084252) (lf 138551150084252)) (node (lf 13429734148749317144620) (lf 747678906567671828) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3260747) (lf 1098993765584666706) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11476885643) (lf 963877532305375248) (lf 11476885643) (lf 11476885643)) (node (lf 33538124898317) (lf 1008892084880834588) (lf 33538124898317) (lf 33538124898317)) (node (lf 12470512453668770955282) (lf 122606687141926) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577650871) (lf 828752496758816804) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 1008913530592428078) (lf 14161436819) (lf 14161436819)) (node (lf 102816619585683) (lf 927837185984856110) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101305051) (lf 14965997636) (lf 15101305051) (lf 15101305051)) (node (lf 1007735) (lf 828755794488393770) (lf 1007735) (lf 1007735))) (node (node (lf 15944730714125) (lf 6420151563962208682000) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524816023577) (lf 963883575726948416) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315693637) (lf 738667310608580620) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 909830483788464188) (lf 3359007) (lf 3359007))) (node (node (lf 15100813469) (lf 9298140877041540218896) (lf 15100813469) (lf 15100813469)) (node (lf 1663171) (lf 1099000914021089292) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 7748434233061047418900) (lf 1957999) (lf 1957999)) (lf 3277145))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 286725) (lf 286725)) (node (lf 303139) (lf 9298239956233342550032) (lf 303139) (lf 303139)) (node (lf 1459221259480481796) (lf 1004396185324437524) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194319) (lf 828743699860488212) (lf 16175194319) (lf 16175194319))) (node (node (lf 24740957921293) (lf 1116999919636250640) (lf 24740957921293) (lf 24740957921293)) (node (lf 7315234853) (lf 8855274910680699322396) (lf 7315234853) (lf 7315234853)) (node (lf 14698569875) (lf 122606687289382) (lf 14698569875) (lf 14698569875)) (node (lf 13872496543863466033208) (lf 846766894463025188) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10182728842672787832836) (lf 13086752820) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1089973376620322978) (lf 819750793988456494) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16980353243) (lf 129757338239044) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 846770194340085802) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569869) (lf 8855121781696298680336) (lf 51131384569869) (lf 51131384569869)) (node (lf 136351858475160) (lf 981902372551442496) (lf 136351858475160) (lf 136351858475160)) (node (lf 1941733) (lf 6936741460621285212172) (lf 1941733) (lf 1941733)) (node (lf 3260709) (lf 909830483788480572) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3195245) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 8855220865286147522584) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1062972117538930708) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 945837291111743508) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537279629) (lf 1080971123154092056) (lf 10537279629) (lf 10537279629)) (node (lf 130304812884109) (lf 783720897457799212) (lf 130304812884109) (lf 130304812884109)) (node (lf 48934106587159) (lf 1098971775352168490) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599003) (lf 909817289648947236) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838675991) (lf 963877535123947578) (lf 5838675991) (lf 5838675991)) (node (lf 64325524332597) (lf 9298167915131978907694) (lf 64325524332597) (lf 64325524332597)) (node (lf 778331) (lf 122609103208522) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 7453331380370105925682) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730837) (lf 9150359758868735950864) (lf 121508719730837) (lf 121508719730837)) (node (lf 9224227823600260169882) (lf 8855401038958056620110) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1974501) (lf 7748479264659274694668) (lf 1974501) (lf 1974501)) (node (lf 3424567) (lf 8707809062073997606972) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3506553) (lf 2617368583) (lf 2617368583)) (node (lf 162731479318564) (lf 1116976278525181976) (lf 162731479318564) (lf 162731479318564)) (node (lf 15839346828) (lf 122606552907812) (lf 15839346828) (lf 15839346828)) (node (lf 68727329300533) (lf 747687702660694052) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13892722831) (lf 1116999920441557020) (lf 13892722831) (lf 13892722831)) (node (lf 385069) (lf 9297978762848117375020) (lf 385069) (lf 385069)) (node (lf 1549291054346977304) (lf 1099000916571226162) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 114852675792889672658419804) (lf 1062939679261392932) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84628054252200188107210772) (lf 138551552344128) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101717107957927) (lf 963883575726948404) (lf 101717107957927) (lf 101717107957927)) (node (lf 1153045214564941984) (lf 1062972121699680338) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 9002956961756329164850) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 963849490866274320) (lf 1319063) (lf 1319063)) (node (lf 68723570810925) (lf 9298239994716249522262) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040943819) (lf 6789140490831622602772) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 1098993765584617540) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1812045835) (lf 13086654499) (lf 1812045835) (lf 1812045835)) (node (lf 8633859947400709554314) (lf 7895981168451274506268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843434513) (lf 1098968476817285156) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147479) (lf 6936777502612443775012) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 1080971124496269356) (lf 5570256915) (lf 5570256915)) (node (lf 925761) (lf 9150548925446248644652) (lf 925761) (lf 925761)) (node (lf 9224371956933029675162) (lf 103360469008444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 846767993974652966) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537361555) (lf 1008926176385433690) (lf 10537361555) (lf 10537361555)) (node (lf 3825655833) (lf 927843783054721082) (lf 3825655833) (lf 3825655833)) (node (lf 1925351) (lf 7748299120674179547148) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 909828284765225016) (lf 3277077) (lf 3277077))) (node (node (lf 2214830097) (lf 7896134284241535614992) (lf 2214830097) (lf 2214830097)) (node (lf 516143) (lf 122604942295052) (lf 516143) (lf 516143)) (node (lf 16175177963) (lf 6789167512429386874900) (lf 16175177963) (lf 16175177963)) (lf 3293521)))) (node (node (node (node (lf 1106053) (lf 3342685) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 8855139800492854706200) (lf 1351843) (lf 1351843)) (node (lf 56630151012359) (lf 846758098034458644) (lf 56630151012359) (lf 56630151012359)) (node (lf 16040911055) (lf 828743701202665492) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652997285959254020) (lf 878287699444989976) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538124849165) (lf 1008892084880932892) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443482323) (lf 1098983323579875366) (lf 16443482323) (lf 16443482323)) (node (lf 16712130745) (lf 7748479277853414228004) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182836931263069331460) (lf 123158389325876) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33538930286643) (lf 927837185984954414) (lf 33538930286643) (lf 33538930286643)) (node (lf 1843421) (lf 122609103093830) (lf 1843421) (lf 1843421)) (node (lf 2105535) (lf 1098971775351963690) (lf 2105535) (lf 2105535))) (node (node (lf 86322065875085) (lf 6420169578360718196752) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 1135024762163740736) (lf 1531963) (lf 1531963)) (node (lf 15906676901) (lf 8707628891700623392780) (lf 15906676901) (lf 15906676901)) (node (lf 3162411) (lf 1062952873400778812) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 56628540137479) (lf 927825091356950552) (lf 56628540137479) (lf 56628540137479)) (node (lf 15772377291) (lf 860278799299035172) (lf 15772377291) (lf 15772377291)) (node (lf 16577896691) (lf 1098959680724058132) (lf 16577896691) (lf 16577896691))) (node (node (lf 11611119757) (lf 878296495806578716) (lf 11611119757) (lf 11611119757)) (node (lf 1062952877763674252) (lf 9297942734051098345516) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426781003847) (lf 105015306387506) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250203) (lf 1062939679261245476) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893331) (lf 1135014320964337722) (lf 10268893331) (lf 10268893331)) (node (lf 33538661720085) (lf 1116992771199516724) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827035) (lf 115455096930384) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 8707709977384637136946) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117414157133615939732) (lf 6862972500923845558288) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311931) (lf 8855419053356566134862) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925227) (lf 76971183210508) (lf 1925227) (lf 1925227)) (node (lf 3440955) (lf 1098981670956761148) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3375485) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 9150512885654113337368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523139655) (lf 90165322702884) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936103172250566708) (lf 6567806592340562624548) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13892706439) (lf 94568939159596) (lf 13892706439) (lf 13892706439)) (node (lf 385041) (lf 927836086473326636) (lf 385041) (lf 385041)) (node (lf 67626072694859) (lf 1004413779926663224) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852565098911132447113276) (lf 765703200681836582) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10268893333) (lf 1008919579315667022) (lf 10268893333) (lf 10268893333)) (node (lf 135801968418983) (lf 1008923970718318644) (lf 135801968418983) (lf 135801968418983)) (node (lf 876645) (lf 134148203995224) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 846777889579302968) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 1134986279256490000) (lf 1269911) (lf 1269911)) (node (lf 139100906021037) (lf 105014367084580) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772246187) (lf 738671708118220820) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 1098989367538040902) (lf 3162439) (lf 3162439)))) (node (node (node (lf 5033517067) (lf 783715955024183312) (lf 5033517067) (lf 5033517067)) (node (lf 3020251173) (lf 783712100559470620) (lf 3020251173) (lf 3020251173)) (node (lf 1513271052884099088) (lf 1004400584578973734) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130791) (lf 7748434241857140441124) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 1135014320024813612) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 9150593961442522431532) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 14965850180) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345000124) (lf 9002857875967457067046) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627475) (lf 1080987068958376032) (lf 12550627475) (lf 12550627475)) (node (lf 35737953542169) (lf 1135009369000771642) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990891) (lf 6272631652368769122316) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 1062950674377605176) (lf 3424537) (lf 3424537))) (node (node (lf 4362346521) (lf 8043744265628499492880) (lf 4362346521) (lf 4362346521)) (node (lf 4362575929) (lf 122604942393356) (lf 4362575929) (lf 4362575929)) (node (lf 16980517101) (lf 765693306419363860) (lf 16980517101) (lf 16980517101)) (lf 3277139)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 7895981166252251250712) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 122605479182356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1974385) (lf 846758098504220692) (lf 1974385) (lf 1974385))) (node (node (lf 9731940491) (lf 878301993096364056) (lf 9731940491) (lf 9731940491)) (node (lf 95119232770189) (lf 8265069172313467502620) (lf 95119232770189) (lf 95119232770189)) (node (lf 16376365266) (lf 93464864260138) (lf 16376365266) (lf 16376365266)) (node (lf 1153058410315284664) (lf 9002857874867945439268) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86321931657349) (lf 107214598045750) (lf 86321931657349) (lf 86321931657349)) (node (lf 33538661834789) (lf 1080959575597252654) (lf 33538661834789) (lf 33538661834789)) (node (lf 15101304989) (lf 14965997638) (lf 15101304989) (lf 15101304989)) (node (lf 2056383) (lf 6936804531906789441586) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730843) (lf 8855139796094808195088) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399648939) (lf 1080987063388209216) (lf 103916399648939) (lf 103916399648939)) (node (lf 6912794663) (lf 828739301948194828) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 8117477222917199183932) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630814725) (lf 3195253) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652258) (lf 819738699360550936) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314768011) (lf 860285396368900132) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577880275) (lf 1062930883168305172) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 837759151358033948) (lf 5301739535) (lf 5301739535)) (node (lf 61026049810471) (lf 963864884029063212) (lf 61026049810471) (lf 61026049810471)) (node (lf 122060220809366) (lf 1004413779524010034) (lf 122060220809366) (lf 122060220809366)) (node (lf 2072701) (lf 8707773020082839044132) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 119859854393408) (lf 12282159251) (lf 12282159251)) (node (lf 93091568025198314593337364) (lf 1080966172666970164) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332555800657) (lf 120952655151184) (lf 53332555800657) (lf 53332555800657)) (node (lf 8657838145) (lf 945853783786160178) (lf 8657838145) (lf 8657838145))) (node (node (lf 270363) (lf 8043564121643404345360) (lf 270363) (lf 270363)) (node (lf 68723570860077) (lf 9150666037728258162766) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315742763) (lf 1062926485121794060) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 5906153540) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1187975) (lf 3539325) (lf 1187975) (lf 1187975)) (node (lf 96218878664843) (lf 8855446045267516456984) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028197556295) (lf 1004418176631062564) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028069) (lf 765702101304426532) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5435957261) (lf 94568939257900) (lf 5435957261) (lf 5435957261)) (node (lf 7583686673) (lf 1080958476085624876) (lf 7583686673) (lf 7583686673)) (node (lf 121510733439179) (lf 122607895248952) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180221) (lf 801731997700866086) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12416393365) (lf 981902377450422358) (lf 12416393365) (lf 12416393365)) (node (lf 9076653868811560468630) (lf 1135030259721961524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942187) (lf 1099008064269221996) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 9002857885863061717048) (lf 3178765) (lf 3178765))) (node (node (lf 1237135) (lf 837748699823554576) (lf 1237135) (lf 1237135)) (node (lf 138551150198956) (lf 1004392886252634124) (lf 138551150198956) (lf 138551150198956)) (node (lf 68727060930605) (lf 9002749779680795328532) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162443) (lf 1098989367538155594) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13624254603) (lf 89619861864464) (lf 13624254603) (lf 13624254603)) (node (lf 33538124898341) (lf 837755296490618908) (lf 33538124898341) (lf 33538124898341)) (node (lf 12470512453668972421186) (lf 1004406082137194534) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880247) (lf 6936804524210208047140) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 927848737299611694) (lf 14161207443) (lf 14161207443)) (node (lf 92487031301390908245950482) (lf 819750793317351470) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1567320846489067610) (lf 14965932100) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1056891) (lf 1098969576328790054) (lf 1056891) (lf 1056891))) (node (node (lf 14698373275) (lf 1135039060579942512) (lf 14698373275) (lf 14698373275)) (node (lf 66524279119897) (lf 8855446063959214129210) (lf 66524279119897) (lf 66524279119897)) (node (lf 8929278100447367282850) (lf 7453223273088327909388) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 1062950674377670712) (lf 3440925) (lf 3440925))) (node (node (lf 6510092321) (lf 9298122862643030704144) (lf 6510092321) (lf 6510092321)) (node (lf 581699) (lf 1062972117002059788) (lf 581699) (lf 581699)) (node (lf 15906676909) (lf 801722102096216084) (lf 15906676909) (lf 15906676909)) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 783709901536215064) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175328519692063694914) (lf 1004418175557320724) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194349) (lf 846758099712180244) (lf 16175194349) (lf 16175194349))) (node (node (lf 86321394720901) (lf 963859940656201752) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125901) (lf 8855446047466539712540) (lf 130303739125901) (lf 130303739125901)) (node (lf 16376365204) (lf 1004418177033715754) (lf 16376365204) (lf 16376365204)) (node (lf 8255266907) (lf 945846087204765732) (lf 8255266907) (lf 8255266907))) (node (node (lf 702645114753925252) (lf 1116999922186387510) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 64324987412517) (lf 9150548926545760272430) (lf 64324987412517) (lf 64324987412517)) (node (lf 16980353181) (lf 134155384815686) (lf 16980353181) (lf 16980353181)) (node (lf 1958111) (lf 7748461271151486107698) (lf 1958111) (lf 1958111))) (node (node (lf 121506840682637) (lf 774698305040252944) (lf 121506840682637) (lf 121506840682637)) (node (lf 7010609527555859234970) (lf 1135039055815114816) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040911015) (lf 9002839847275296391180) (lf 16040911015) (lf 16040911015)) (node (lf 3391797) (lf 103359999246396) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (node (lf 319525) (lf 963853888912883736) (lf 319525) (lf 319525)) (node (lf 15906463885) (lf 860290893927120932) (lf 15906463885) (lf 15906463885)) (node (lf 16309182643) (lf 990873288056700948) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 963877533110681628) (lf 5301985295) (lf 5301985295)) (node (lf 855780147877691534) (lf 1135001672419278892) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332287348761) (lf 122607492595762) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926889558125) (lf 1098968476817162276) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429905047) (lf 131954482479168) (lf 14429905047) (lf 14429905047)) (node (lf 65424633258023) (lf 123151745286196) (lf 65424633258023) (lf 65424633258023)) (node (lf 106390194929471084095471648) (lf 134148203995216) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018097) (lf 9002920932959310135346) (lf 17249018097) (lf 17249018097))) (node (node (lf 188431) (lf 9297942718657935556624) (lf 188431) (lf 188431)) (node (lf 68723839311925) (lf 9150566962934502342742) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040960235) (lf 1062926485121859596) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 5906235460) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1253521) (lf 3441023) (lf 1253521) (lf 1253521)) (node (lf 102816082649227) (lf 774704901304713244) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998050958) (lf 1062954526426628132) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135043461982863588) (lf 765702102512386084) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 87970662170764) (lf 981891932693938220) (lf 87970662170764) (lf 87970662170764)) (node (lf 4362444817) (lf 8855364991469339918380) (lf 4362444817) (lf 4362444817)) (node (lf 138003407855819) (lf 103360468910140) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653501) (lf 828753595465138214) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3959660571) (lf 1080981571400237142) (lf 3959660571) (lf 3959660571)) (node (lf 31339772813337) (lf 1135007169977516086) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925349) (lf 6789068428839538032652) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 945857082321043512) (lf 3457297) (lf 3457297))) (node (node (lf 1826959) (lf 1008885487811166224) (lf 1826959) (lf 1826959)) (node (lf 1564735) (lf 1004403881369075724) (lf 1564735) (lf 1564735)) (node (lf 13429788193594314407980) (lf 747678907372978196) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3293515))) (node (node (node (lf 13624369291) (lf 981891930814890000) (lf 13624369291) (lf 13624369291)) (node (lf 59927477723179) (lf 1080949679992504348) (lf 59927477723179) (lf 59927477723179)) (node (lf 14698602707) (lf 1004413778718703654) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 7748461263454904713252) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1080959579020197934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 1008901980485484590) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101305051) (lf 120952655151172) (lf 15101305051) (lf 15101305051)) (node (lf 1007711) (lf 828755794622611498) (lf 1007711) (lf 1007711))) (node (node (lf 33537051025421) (lf 684626311687372816) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639513) (lf 981897974504865856) (lf 8120639513) (lf 8120639513)) (node (lf 7315693605) (lf 8117306059743079727116) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 103359462277180) (lf 3408159) (lf 3408159))) (node (node (lf 10805780625) (lf 8855446040869469945872) (lf 10805780625) (lf 10805780625)) (node (lf 1728707) (lf 860277698713649172) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 801722103438393364) (lf 7584211023) (lf 7584211023)) (lf 3293529))))))
set_option maxRecDepth 524288 in
private def p26747 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1e10a830686170854185426b842609aa25ac531096912de29884b689d714bc27544e78a5e139a272c52f09c913a629784e88a8b14b42a245438a5a150a2a4c52d0a9143161c090c4a147163c851509584264252879c59120d9406e298901a836b08540da502b87d640aa1a5c211069543c6296850f214143be2c4865ea1db014c11c50eb828e43a640b876f908a1dba873c59d0475439617382cd16b21d3458150e3857e033406280608eff1dfc0e150e189da125a86fc10d20fe102286ec0e5080d436e2c485ad0ad2197a3c6c8450f191fde40e87f68f4f21143d350d985b22af286bc64b21ab1024869c7cb107543460718406a19f0b944e650cd8ed220ea865c053219208e215ec723057a0782864c0cd019200aa863c56b003e08e2862c3eb0ce604cc1a945478a4a1cdc29e45118a22151a861c2db05ba2782860c3ed018a402a85fc135214d42f60f483ad02be062285dc1eb103e42e60c4877b8f821dea2a0c5250a8142de30286030aed42d640b8843908a210a859c59d0b5942c602890af80760182856c7090e221baa203c3f5006a042c83f8406a1570ffc24d50a78a62429a854c5312132429e33c84ba8b431cec81785a10aed42961fe85cf0aed428e02082a51fe90e8e1f483a2a14308042a347938f6a1e4a84fc017003e018284ec5a12131426e00d8060a133014411d45a18b42167c39142f7841a0bda84bc2d716311aa635483a2a05f1cec81742378422167411b43a587d20e9284ac5cf010209a2849c7270c8a1b2a052c1fb014a037a162c3ed05890896107859104494246160908f8c2218342bb502d89461322597c20b00d209422a5c7430a9528d6140902c86bf0d7c51a908f165a0df4597508f86c60dac5a14a3586be28d451583651459423639486caa11704d425c440580621012844c20b00de0942843c633093140b62be85b707ea082c034803120591f2e40887caa10b03940198335203a405e80b810a8ed320443b4421f8082087a841c37f0c9542062c686e50cbd41fe3e6876b8f6a1daa83ec5870b3a1a8a83dc72d07e141e6292873508d214fa83bc3f5080b15f420250758f2e1d8a839c6a30e721c8a838c68f0d2a1c8a837c06f049d1e5e4258796a0db083c02182229f9b0b4417389b09d473a8c2c1857f1f993a8e751857b1d493f068368fc10b023f6a836c57b0afa3f0a835c0fd09190d0e1f28342a0d300ac7f9830106a5419e2c59065852e418e0208ff4a0c300ac0b381e0a0bf205482ec8530ee91a8e35286a30aed08e61088238a0b7162432c85aca0b3162434985aca0af058426a445f8a66034422f50558d56121427350538f7a206e40e881aa09700fc076802aa0871a840b28392a0630fa4358902f8c061c8a0dac63f01fa0c220d9c1b3038a06d2414c55b209617823c7c32101c604323a8c5970092105a3a6c6090c451d262b085650af2162c2c385891d023ddc7b08f79040e00dc3a890531ea640bc10e9043063e40c479087c30f8e0c2c3a4874d071e0e5c3c788291e0616dc12682d10bb940be2c58e810b0e40ba829c20720a30cc4148821c8ea31e243a887cb20633d842c583f51d0200dc818504f8e761baa826c7cf0f8510061fa8400a09720944258820a0931b043265047840e00bc149821ca08b16d42ee5043840e087480e831f1c1e03c4790440987ea1022820c5b70502177281fc6c30bbd40f60fc815aa07702c40c7819903c140e6027804d001e06741cd81e0a06f10142f090358f8e40ce41e8828833b067406e80b0a06315e42035029a0521e3a817c2871eed40b6128878f0e921f0c204502b8cfa04fc1a947d78fae40a642587c2a04f054c0a781e0a04b160401a8408a047188430f8722a04318f4359830aa03f0394086501d8b060cd410e501b8cfa04fc25c501983d6070c29e877d10b6204a80bc7870ecf20bc3b350158386200c429877ea0271a343488722a023049c333814b0d12403e3b8881d108d40363038622a0171824162500987ca049433483450d121e8c42d883ea00f162c110500580ea02c22f1c52d0a950d2e2ce834b00aa08ea2efc5e30a9e177a077c5b50bc1001e0038005200903b607780ed03c11bd6107821e88bf184c22f42c387da0b0a379c6f30e0e1bd27f5c2151fd5401631482f6a00714cc22f427f84fe1fba800c84b0fad1f3e3a487ce9fff16dc2da8e589ffb212c3c74ffb8e961f623f7c007000616dc12747d1899a128c5d1474f8e9e1fba3ccc74f0f311d2e3a587d09ff31f6c41e87ec9fef1f7c3c842bf87da0afa3efc7510fbd3fd610782248ebf2064419875e827b04e409e802a9fe704ec09b802a826304c4097802a96bb161c3114a3981e20c2251bc36d06ea0d745ae435f94720d7c1bb8361146d0d7e51c8b5d06be291a51cc37106b60dbc51c4d8f850e0a141378d8e9fdb3b1c1468d7c9fd703c431a83089fd305ac0b48fea847b08442b482ff04793f9e7f48fed1fcd3fc66c98d73063e36aa7f6cfed1d2e0c447984fe99fd20c9c18783231ce93fbe387870702d60e8a7f6c3150656399a7f1cfe3127e21e416b88f49fc73f8c48082d311093f9e7f48fe69fd703c4015857306153fa67f4831b066239927f4ce85062e3c8a7f3ce771e2e0c7c7ab4fe586de0dc44544fe385aa0bac4384fe185aa0bac4de440387ea100a7efc1f707e1) (q (ReplayFast.packedGroup 6 0x47a8cbc50f0a8946560b881e0a327215c0c551918ef21ec28c7c419010a111a8c6c03f01611dd627a8774a317095c161518983a213a28c3c7690f21461623f901aa1ef034487b518380621024045875d0f9946063e68408a2ff10ec311515d87d24572848c03b212200aa8bed09100c145ee861853ca2531a9c89451798be2188a8bbc4290a8a150c0e2870709d143663da81610d36070c25384d2968704cc0ad40a59686029486c50cf807a2d662c78ff4814b433c05280a916b217cc81782b0a2eb062c8b9c7790f7945c68a18408a19f433c5a1516f8e7617c43a6516d8ba6111a8b5c23105fa00aa8a7c15f229d45a60b381690055459e0b781e0a29f0ee48a7516582ce04540d751638e121c4437851618bde1bc28afc6750e45457635683a30c7318e43915159815e4562112c04304494476042911ca2b7010c7fa51598a4217e40d982b121e61bca8abc15f075a062a8aac4f50e56108a8a9c2550e0e1c2c1d281d1226d45460af914f8d3a0e528a6c5c504c942a63a190a8a2971b348a4c82f0f71451e08b81110055146639e8518a1d31504874814a823b02ac08e81aca2071cf48815145857e0b143068268a2871e2c3e6514187e244040a5513f9fe60d5228ac73d0a2a150a89ec6b309d502860508095005544ee0998352a2731ab40b78303074d44de12a82c2a1fb1d0c88f50e58872111a42bc77b10ad02965ac80a50e764392581c6550dd5029687e80a516852af628e8496939b09ac15640a585b20b341728abd1606273406280a4a1fb0f741ec90fd168544d60998354a267014411c50cba196108a882c59d047114660fe85190a9142a60fe90a896b344145ac51318ba6112a897c517225b07f42a2512b82c213cc26ac69b09a944a621484e8a22f07ac88b512783f204640d6512582ee1acc274512388c21c6425d51218152037a88fc2030bc544762e98448a23703141615119807a088a2fac5f50cba1baa88bd079222b417c0c55113818a43e2888d0530845443e0af818aa1ff1cdc87f510da1a61002885c0a90895439688290e50bde2d62872d0e51685442628a90a0a20f080c2a4510585ce2d0a881c2030a2144063b887bca1ff0de440350fd85ce0b941668b59139a2c0c87dc0c504aa43e630482c2a1ef184c16150f58b3a4262873c74f0f91435e34d84d2a1971b34861c82f102942a628b8548a13b010c80e5091809a013c0f050858b0e16b283ec1c30f0541ee3038460a0df006403050698b02435a82bc58721654126276849ea0771a6c3c75039858a402c81bc6110b5940be01e901d8b16088a80cc6090581404607e863f0615168610885a0857b0fb415e5009807e40ea7f4c3eb20d13f7e29290189f9b006481c486387ea40da430c21121cd217e1f6909090bb084484e485b8982404242cc2112195214e10890a890a30dac804484d8af64122425c2151fd114462968510908b0b6486146a58d4a40ba41ec2e91f9920e6108907c90670f8483d481d840e4212408c5bd20dd1e3e29390568a7f00cc80e419d80720672213c0350f1d0936105824c84a3082c12842538416094a127c20b049d0fe61fc84268847149429f441187ee104220bc3f7082d0d161f2834486830fe421142fb87ca0d0210ec2070439083610682fa85f3083417c42f5841a0bd2403c3e11fbd0fc61f083f08f8300d4201447b87f611ea209c3f7082510561fb841488ef0fec23b447987f611e226ac52709a91d563e087548f7f1f043df47b38f821eca0e1c81d0385012e40e804a8ef320743bc47b5903a201a3b8c81d0ee100363da800c8f2b1ed43ca478b8f6a1e2a3aec7b50eb91e763da879c8fff20443ff47e790221f9a3adc8110eb51fc640887f0906320cc41847a1908a1e823fac8450fe903ae42980ea905f214c428480390a6200a3d6c8530f591e7e429879e8efb216c3be475390b61d4a400c85b10011fce42d87f28f57216c3d547a390b61e8a411c82f10712036417880c8ffb20bc3fe480b907a202a3f2c83d0fc91f6e41e87da8ff721343fd47e3909a1f8a3b0c84b0ec11d1e42587468fd7212c3f5470590c61c12410c85d0e091e0e43087048f03217c382477d90b21c122adc8230ab51d86410855a83871e040e147558f06070a3a9c77d038503ae3b080ea80971d54025400d8ea600323a3c74700191dd60f585250a7e2054429877502be0624428869d0d96204c42d87ab06420e4a828c2070af641421c9c3e307250e561f1839489a7149c26944b38a5212ca210c3f9084110961fc8424883f0fe420f447d87f611f229ec5250a7914ee292853a8a8f07dc2a3454b8a5a152a850c52d214142661089098a11714c484550a584264292354c3e90d51087e107821ea0f307d483c50898b7a4222835c63f20d540961fa9024a08f15fc8235021842a4082821c3e32085401e10790068ea30fdc3a850558a5e4152805c3ed20150b061f682c08447083c1114221841e0882131c21304c5099e109826684cb084c13244e38a5e138a21cc3fd087128e610a8a3888bb14cc22e445b8a66116a230c53308c10d461f5835086ab0fac1aa435787d60d5a1d3c3e9074d0e861f483a0873f0fa41cf423b842208ea134c21304d10c1610a830486130854184448d87fe123211ac211046912ee29884ba897314c425c435387d60d4a186c2150619) (ReplayFast.packedGroup 6 0x16dc13a85e08ed320b41f4826d054e0a6c62f8c330afa16dc05783d90d6e17821efc03517aa0fa43b487cb07be31943ce83d7054e1e4a3cec6e50f2741dc62f43df87d20c84213804702f60f52126c581006a0fa432686b717f20f6a023c6290b0200d41d483f517aa2f3c40e826d054e0a6c62f8c330b6e0ad4036884d2302038c40e83df0ed61e4c3ce800d021a042c12682f702be0794092804680db00d486a40478ea61dcc0c5400d841201b4023800c9a071e5c17b4caf81c600d4085907505ed2ce6121881c94f30bdc53c879a861b48b459c9223061a2f525fcc17b21bd2f8e01a83e908121f343e3876b206604342f08185078a0ee49018c5a94df110421f8c5b189601bc2de84cd08fa3fe4212430d861a310c1f483eb07da0c148d4830700422ffc2b7863504d631946198a6f17f20f641eb81a9054e2f8c62d86c118bd2fe66328c4317fe0fa435b8be307aa06a424e4be384da0a9c62f85b7245e20b42f04a6f87d215bc1f6826b186631945ff881d187e0ccc15a83e907da2be457d849d075e0eb4582851f14dd2ce69168b390b0215ec6218be32146340a59cd22d07d20fac657857d167231945fc90a31aad48de2db85dca46b102481a85dca46706a41ec52318812439c23d522f8f964092916c23f103932be1778caea4570fa41f69170a4530fa41f685c522e148960a1810aa4430b2c16f8b16a43f20b43ad914ca43b3fec1a0481da422207290dc2b10552171413552179ffa094290ac12723c2403c0a352138ade197a684c49318a932be1f483eb1a122ce4657517180ea09aa8a6c069011543362e7808104d5420e2de8340991f130c5dd4a018e9e1f524f8c4c1098627c24fac9f5131212fc5004c8b87d60e0a641c52b017e070a63cc58518e300dc6384c7580de16f42124c71a2e20872186c3e907d603f431f830c98070fa41f68c0298db0fa41f6914c985f18a40718c2f05ee1e6c3cb8769106a31ae841810a985f0d9c1b4810b219a192a59cc635060d2a061d68b3894f31f2c2044a7794f229dc1d78a80980701d41314b2b8d02029257bc62d01d211ea40ec3e907d631d463c8c2f165631b418381b52352484c31a8c8318062cb457b8c8f04da20740a0837924492f6690f821c8f0f208c3c34b2b98f230bc1f59215062231c490b838495ef0fac1f68c7515ee0fa45958c79185e2ac41258c6b04ca098c2e2807519160a4c5ec521587d631d459683ed242931e690c922318da31e490d8c7507d6323c84e8c03244200d490e8b2d0c520bdc3cd87970ed220d4085864b02820df4912c38318e1488e1f483eb060e0c142b0801304454876909832118d9486e90d8c8f0b0231e290dd219185e161463c5215859a2bda63ad21b205e30bc90e8c750b06485263ac3eb243a0e0c0ab8c03244240bc61780330282486c33f8c7502161da441d922318da489464792278c52192a912d21d0d26486a911c3e907d60c1c31286350c96323a910c3e907d60384071830518d9487e3c388230c954876638902f048a30ba90dcc7507d602941c2836918e131d69098c6d07d20fac90d8c2f06220c7418f831718e2300c6478c7507060e1408c865907b1486e9098c6d07d648646478321062a300c638906d0b520e1290cc03d0b22088a909c3e907d6484a90bc31f242b1a4c6475213860e0c148d485610c6a004c6018223191e0cd4617521187d60fb411b51ef898247ba907c3bf10650f8e1f1869d0ef948363d187b68c7b084c10882c08c7318f431c520b8d3a1b32904ce0b1ee20cd473e518b805643248c551078e86441a903c6550cba423a902c1c92005480e28e8a830a362dbc1e48b32a34713bc34d872b03d645541e491a2a40301ec03884468363029c0fd81b0a3ff05dc35984e6a3fb1ce432c8696a34b1cac8d251fb8e821a5a061c0c1018600aa8fcc51303fb1d040fe51f782be1a741c951f58e5613bc21141fd83fa15228f9c3cb049645428f8c4f5031547be0938667096547b62c28408a3d7430c368519182be0ee48c89150a09701d4109904aa3d319a41b58682a22b07ac0b084f1222a14f28eec36b23b93fb61b581250cd20d126b8c28d050e35c26cecd9d050a3a0a6dfcfed050e0a146df51e78bae1b42874c1f121d1479634d90caa3c707c40a551e18cce1a128eec12523b903de07d80f703c1477e23f84b4a3bb1cc40f884c321d1476e0f783bf0e5a0dbc1f851d987d205ac0f051d7819e41ea8eac16b07492ede0b684e9885e13a25d8c7070d5a1ac45ae857693f72ec423289fa823b147408e91ad005527ae4f58bcb140a11945db49eb93d611a42338bb293d7280423189eaa3a7184c0688460a33b04b48ce51d1a3523f9a8e7c075239b171413351cb84ce01e403a80dea39305ac35449d386b6274a8c8d191031544a628d84292252074422e51c7819a08c416251c58226046c01551c3807202c28e0c47f097146fe2c6865ea37b121c24c519f8c26467a8ddc1d706ad46e62e68268a36f1a6c36651b58ee21ea28d9d191031146c615f825f1fe546be17e90c8a35b059c08a81aca3570bc41c951a981e20c1209fc13f0975469e09a84baa34b14f48d1d0c30d95432e39590caa34343241624431886211fc38884e689cb0ffc1fe84e4a33f0344162519d8cd60d0a218c47f09ca12e4218813ca337204c21151998036))) (q (q (ReplayFast.packedGroup 6 0x2ad295ec3ab15ad4aee3cb82f8a57318a407182f8a56f4adc1e383c316814ade5ad83bb173d4ad695a828b0512360295acd73051a3a52955c55f0aba4aaa959c0e324e94ac61728ad6a55f2bd455d83bf15ad4ab63618af4a5570aec11c801904cd4aa603e8266a54f1c4c38585f4a54b059c07f4769805e1da2617c32d185d48562609214a31718f48c54bb18e262ec28b5c21522d53fa62b98fe884fb01a413e523f8af648fa8f2c4ef23c9479e39491e6a3e307ac8f8477587661dd242ed21110b94a3e2cc928e914307ac450527b89e249ea582c20716094a8e018840881df15f40774c8387ce320a2fac51b0be93f361408fcca3ef0ee48fb4bb78a1a2eda8aac1eb22a9144639e8510880b0fd420248118416204229fc2070a7d201e39b8806a39f0a7c8e7492d818e41ea464c1c503a2037a45bd2a3116e24b41d688c8916f0ebc1e288b6a547248c4a283b911754a8616682c711ad4a7e10a8213253b0f5c1ee816b074d3f3603485b7049d098e03a829b009a01447e6914504c519f621680cb08b904fe33e813ea53716642cd8722a53319a41a1529780ea01c4161529582da139a949c1cf038e06b2948c5c708714a3e2df85870aed4a369468dff062e374a946c32f063239c2945d28b063a0cd47a1528b9c720c7c6fd528983de051a450c4f10a79227e44f88a10aed49de25e9276a50f0bc419b460b8c1615da8bbc4ff22ed4a1603a8268a5071c2c38986eaa32b14bc8ca52818406037a93fca9508c62a7293dc16124f549f60f58188a4f707ac0c5515783d2455a93cc0b701721d5c04552778e624782654cd2d1aae32a293ac62905ed49ce19a8321187149c62518ba6a4df00dc918526d89462bda935c71503aa0e8c1d381a300ea0a6c8c652698ac6197a933c0e501c632f2932c0e3063a101a380c4d30e021d4a931c6330919498631a865ea4bf09ec5ed40418082088a88ac7312229497692e8c39065e32b292ec31d06323102000c0010811496e1978c76a4b3068c8c6522581ca489292bc353047549561d383d6a4a7123424d52518cb20f72927d0330bb149362968531179f49345e78a32a49b12f42618a30a49714bc2998077087149263e78750a48f1334667524586de490e0a39101a2020fc213ec27d030e023a920c0d722991dee3bd8704a47f1b04324523da1e6356a652c29304f2329291dc157023d48e62f783dca45f03c408f522d889e20122f0c3b10bc148ae3e487fd205948a60ab8060a447171413451818fae10228add119188d2f56298852f17a945462e285faa1d743cc62b50d5899a0c3283fc0f10615089614c82248e2f161438b507d8aae1092402c0490b2e10523d9c4c3175118ae85a8688801b18a43b5858107ea0c8421380e30c9a192c0f281610c560be417b84f309a60ee4092880510121e9c3d987551fda00348a84c8f8a5a14c429784c1191d41d609381f1097e1cac875853ca0d70dfc42d459185421642831c581080d405e62f810a9ff31adc32f48638afa218a6abc52f0a66342604085cf0871322e0788c658c6a0c2a62fc76718b71f242014c5588e6190c080849a88af116422b907c9897006405840bd8ece1f243e040b9817202f43a34c439046192261fd1490d9116462c89062986f14c42978b74986716041968406980741fc0834bff8ff61f125fcc1f70e6e1a6c27783bf241e2f8e8a486ca97ab03cc2464bcf89822d3a5bccbf117ba2dd61ff906a8b1f163c88c4b698546163c8ad46d18e561b425afc6b302ee0e92003c581106a20ec3cb87cb000e1022598c5b513eb15f491a462b8c561a7417c49f193e227d2597c59d10512c16149853e8fe31fc43cd421d86620a3c10e46a78d4e138a57cc3fb01ce019c3a34a85872e0c2a537c06b0b6a0d02426c5b705022cba414c34704751e761a383088f271dac0854769a02e411a38bc03704391bc687384088bc30ee4326439180da1a12023d22d008d0c36074862d08f909362c2822d806e10220e9c5b70bc101b63df8848808f0c3461b8bd5008e01b45ff8c3f0632310c40e83e907da074c61983910ed1074e61f831901c60932036c30d17aa2ce40238c3f187630dc38b870f07d608b418d8c6500da0ecc1c882f1075630cc5af9229092a1bc2036cc3f0636319438b83e90e1e072c0e98493092a31542738c5b0a92322c08c879d0f261bc40368b69077a2a123cec3e9077e0f24541479396ea2de42788a88845b0fa40238c3f061a30dc6218bd5167230ec1168c33072220741f68769856a2be2116cc03245248ac13685af045a18a43168d0918c908b662f857d187e0fd41f5822d18ca055c3498386845b207410487170e1e0fac1f686430d861bb45828829045a2cc21efc82310550936601826d245248ac62f85af0afa2f8a036c6e3087e316c2668c4a808f0c3461b8c43008e3154074862d17aa0fa40368c0307ae0f5461981a303522ffc1268a6f18bd093601a87170e1e174c2be86eb08121f2c3c9406d986e2ce461d804718aa18b45ea83e9049a2ffc03680af07b101b601a8bd5054e317c2be86b707be3194190806d0c990f7e3b487cb0f3909361f581570705011e5ea871707d21c3c0238bff03460f541ec82a709261244375404797aa038c1ef883b0f2631943148321008e09323c9c82d07d21da460183d718661adc3728c5f0afa) (ReplayFast.packedGroup 6 0x120480d530d8402152a985c36d241d4c2606981e0a60f07ac4c85305902e2054421882f0d0a1bf48494aaf955e0b1c16c8b1a955f2abc1668adaa6071a6c0b086cb2603215c0c452ff858e0b6458a52fd87860df441952fb8a3a112a8bdd17b24154aee421882f0c8a4aea97cc2d9058e2882976c7a706854b7e16c82c716314b5656c82cd1559363e55482cd15a9284e6c7837d06e2284a6c7ca1506ee2ad2534c3c514d136061668a10954f363c6c0484190821a124cdcaa713360b6416389b09337267c166899a954f0b6c17282cf154d05362d3814ca3d713d48aa83c923d545169669144a597210c04850bba176108a960c9ff05b62bb2945d28b1d7e373c1908e6ca5771b2437e86848da320bc36852b789fe150a955c1c509cd4a9e14182891af9477657a8a6b236313d41e29052a35f143c2a1414d8b0e0532887c1cf06ad0ed60f583b5221d444639b9111100d210641788408a831cd42a04ab195620ef45304aaba5c24b2c56b82cd155505362b2814c8147028c7f951578cd20dac34451018e6a18742a0414983de040c1de9101029140ee07c81e08297403c0a5475f88c6477206cc75f01b12b8e5718ae695a703e48d842fb83d2098e1e28832829b0bec131823f029a098c12282fb25621c4c3858ad315ae0b3455580c525022bb40fb873701be111c22581fb083213b453585f50a0a2bd457583c50d360fc43c78ee990061ee2569c7130e160b9c9658613018a2b3c9408ad50e6a118c06f84470896078c0fd841909da29942118813100217d42828adb20762b4a6c2c51d224d2b2e0b09193236d0bee17d826305ba0b6410c8b40959308fc77642fba5624abc13192b10e261c2c5648aed0bea2b5c11f82451d260bea564c2e715aa2b249538e9295930b9c9658613159e118c11f8d8515b6029c5648a6485f70b34555873703ee2bd404285630e26029c53583c509ea0fc43dd87bd0f4e1de48ab91f1159606f40ae83a3074a028c17792ab05f62b1406e91ae95932b241e492de9593455440a905d010a47c493d815f15a62b245af92ab1dd14abe385911e9b0b1c4c38592ae8ef71bf434141b98a4a1dec8f8414d850e363c14292ab1b0905260a681b9029148860de8188a3cf0cd463c50c389ea455486191e6934b13d48aa905f03190b5e91082d7134a0b3c55552b1908a4adc95889a48eeb1cac3ba4bc5979629645aac4bf17892d2e5a589cb08ca2d52728c081088d35b64e883611385098e96a92c104c6162c6c092ab25f6090c6b6481980be0d7a131d2d52582206442280db01ba16242c58263108a0b7402f92f90b524bb2131c0390ac6157c390871f1d063a1473c82751ca24a1403a8263071e0e5c015904b1cca03846e38629204a0c8495d87c2a5f735c474152f985b20dfc52252f780aa08ea976c2d905ba2e726c0d2ed1b014b5696092d5108945060f79140a5eb0c846e152db80e64b6a6b6ce4d051a35b2910c2dd24414bce75e828d1af14b8616e92e0a5e305dc1d342bd8e261c7c385871906960af2977c4c3130d360673082731b014b3606492cca5db0a3413a8d6e9fdb1ccc0f78feca5d72e0c2328b96a5d319148f052e386ae0e228d8c399061546be8d781d7236146be390871f0e3207848d78356a44348844f082c913754b8616c82c7162d4b1e282847f092d4b0696092e10e162b5c17289a50b522bcc963805f14361d2488f92e2a5cf1c9c3228684a5c34b0497052e581ae35f2971c4c315d94b861ac8ad705ca26942d48af30e66017c50d838b03de216c09f8ae4a5bb0d2c0f052d780a2013c1ab4c4b801e312a960c58b25ae4adc96e85a925814b7e1738ab4942f286425e8a16a5bb017c9684ae3898613045714ae7943a2bbc25f8ae6a5b7064c05852d9a06a41da96bd2b725ab16a4906c05f07193fb67f6920d07e14b06960837f1d06186c73e52d38f861f3c20b4a798c52038c53c52d185ce2852967c2e715814b3603a82bea5970b9c1688aa6a58f0dec56b52c581da047a829c54720a6201a961c02101614ab628d86ea85af4ab416b82d5133d4ab655382eb13353a4e05383dc9033157c40c8e93255a0a2c13a858b256a39dc729807504ce0aec1218e44a55b1c2c40c8e930e26162c9618ad7258a0fbc2c486ed255a3a12962ce7715ae0db455d52c38e161c4c96185890dda4b14963462b8c561502962c5890c364b12957c65d0dd93a4e2c487130e161bb42c592af1d2502463348688811b0244001808ca55f0a2c957861b05164b1c962c6c31d7d3a4e2c587130e161bb474b92c5256a0b7474982d9173d3a4e16e82751ca6157c03a82670c261b04749843d1d160b645c18e8d2593113c74452c5a58a2bd4963c2e715b54b161ac86bf0d821ae49618ad705ca0b344d28aab018a3a4c74392c5088e037c20c81e303f60fc453587bd0f6a1e3c2828aeaa58b3a4c2bc8085087a029c7458a6b0b6a07a42ee83f1105a1ef43e58779204a0632961c61b1d194ade17482e7133d20662c48818954b031415f4831954a0efc55748198e261c2c37692c310320b7495b48198e261c2c37692c30b164abc17392c48c3b2064418861ca58b1c2c16882e9154e267c3098acf1d7a447c2318ad4a587162c74a52bfa57e2b3696183bf07562b32961cac907662b6a960c2e715b14af655d92bd15954afe55f8ab3075e)) (q (ReplayFast.packedGroup 6 0x2aec53f83ad166d2aee1de83ab150d2ace5e58b9905aa2c923f9cbc305aa2e22038c07300e207821dac14d0fe6266c02f83b494e70b1c5884a63850e3c2a530c4ef16250ed61da903725f205221dac149058e0ed247dc499093e18cc32f483187fe125a375c6f909350ed61da9037155518162899106876b40dc0a492df076a2acc81b81490dd60b643028a728dd70ed45599103206e052497f81e50bde0524389870b0e62130c418837d07820fc482987bb09da210c37586430d0d20c60a688f311ea20c21dad03702920ed496f48e1838e4caa1dac3b5156640dc0a482d911e623d49878a72876b2acc81b870b076a447c0f28149162a2c9c1be83c125fa1eec3db87a10f56053447d88fd216e07940a48aff020619142408339164209bc470914f16150ed681b8aaf09861cc40f2817b029205341e584f50a7a205440f905d105e1efc53192fd162623cc47a90b711c214141ed8a6116123c241da828124152ace81b899a89031a6c2798161090123860bb88e0956313c40b08fde94cf14148ff4a6389ea1cc488a828d236d29862e4826491db118c58748e7850e0a146b448e3890a47fa470c50520a9234e32084890055233e6b88d9c8ddf1c4c38586ed08821bba456c5092485215e44d836b122d1fd616e82d9127d1686276849c870f0d148da91e2829316842d583870292017c4cd468983d20ef41f846858ad215bc30a4387a1fe0e1a0a3c103077a07941f887bb0f7a1dbc3bc81468903062442b9092870f05241c38d8114290e1e0a492d5260a05341c3848115da2384471883089034c941c384810b42181605385210bde112a2d0c14915551206261873103e20e1c982814d0e261c2c5098481119e168434283a91562181432a86ef09da1a2429e46058c0a180c57987f511591a162618731029a201c3dd8843255a190c32a86850cd2234a456c6050c062bcc46990b7024a2b7c45645a194d62aec9678ac48903284c2618731070e4c140a4814d119e239c24085a111da297c1d68ab28b430ea430286030e264aa457985a10feb0ef4457448189861c4c385905309da12041ea91608903201c3dd87f50986414c27684810b420ff42f784428b431c84389871f0e3242dc2d08213042a4c7a240c7130e32195417f864108e6121424091ef15c213c453348ed877a0eac53148e794d62aec1de8adf20a6049c2788ae5230a2baa467cad711ae2364418d32f216d0e1e0a48d8f14264c9453081fb15d20e1c47691dd09860534389883107ae4afc82984ed09de4ca4987820f042a15d4467865f1fcd20c698288e723ba180c0fd84c302921c4c418905309da13bc8e591d5253e4ca49874831859a20c2530cae909861cc45308ac7157e2b6c53692cf824a2b7a530c4c30e6207c496791b114c2297c3348390a61f07ec8d64ae9a64a2ba40fd930f11db23b447791aca61f4c149928ae911ce07ec2618149029a1c4c38c91dd261e4afc82984ed09de4ca48d681fb04224cb2987c60303f6130c389816b26460ea494f905309da13bc8e59329074e0bfc85b51dd83f6235c46c91ac82770d4c1a8813b0471239e0fd88e511ce46b2574c4c3260a05348ee86050c06130c3989331157e2b6c536932715be049c9878ae8a663130c39881f1259e46c445788ad14be42dc1c88667261e299a954c2ff07424aa41d152cf8e622ad49678a64a3bb477456b532f8caa4ab6389870b25594886395810309ea488246ac23f1bc5234e46a88d3216d46b6053851d01be23248d681ad0076030a996c21506ae029c995c1d701bd4ab62f792aca63f4c7c1ab532987fe0ff427188dea64f23b44778576a64b05244cd439186fa476c3228390a647180c389816b23aa0e8c109826705fe009485b53218e4e4c82982c14926094c860f592cea63f073c1d3531d807e047a98dc5bf0bf54c6628e81b2a62b084410a8350a60b185c55552d18a361bba967c3c9259d48860f2853d102e20543b7905d028f48840a352cf89ea1914982853ca59716642d652bda3ee0ee40af91b28c17183c30552af87922992921c48525294186098906095bf07bc56f50ff8e1646ba579c8d1119e15da46ec3ff11ba406c46a4adf82060ef49214a1b87fe12d2474c6530aed1be610a83ff0c7e15da35ec8e911d615da2a0c8e111c615da048c3650121052630492b100be182495892af0c124ac4845814d0e3215044738a1b15da423c0a48ac526222b9425f86090e324ac40a6908b11ce423c56b861315be14ac35e8af30ca64c44572866b024a0de438986f923c51af639b837907c21c4c38585fd098619a496587bb102e1e0487f8547075213b435e8af50caa1bba0a4c60915ae1cdc50d8379029a4ac484588e7211e1c4c9878ae5097e049c55d914102920ea495e8a6b02d62b4617f83a28a831824958908b0c26053438c92d10a824b3c1b382e711b22b54567908f0e6a118c98a84bf26222b42344d2cb102d150696886092562422c309814d0e161c6417388d915aa2b3c84781f10e6a118c9878ad1097e049c2a0881710861a2456c86530d2e0d648745317864239c2344c37f0d114c5609290e8a33b18fc24d508b842608445525037829a1fce30490368edb04f425d46f98eda1e8c3f984b3233a11cc17786408d17120484546878d161be434353138a364a0a344c6670d114c4624084b4a61f) (ReplayFast.packedGroup 6 0x35c23647e98b1631142b080d7005e0a4c295852508da1fa43ae878b229a411c8288c97063e337c65880f1150911ae14c80430b0e34142c58c4519fe1b0429585250c360a1c8f7846a97a71d3c3e4840080071f4c3e787db0f861084001840885eb14ac2938d1c85c718a418f82f48533010c2bc82990a56149420087c50fc60a9630d846a8533353c2bc8c61006e3564152824d05321f0c3e690010f161f3c2c38d451a362f4c1718c2497a72f4c2b285630a56149c291803b01e600ac03184211a5601fc03d902700c1346e2958529008a104c68d42e385c614fa6a7c0d50af2353a6acc40921ce149c294862708ed31862c3858b18c1353e295852508da4ccc2004c2b8a4e14946154d0b80ee00aa5fdc5270a52189c5fd907698571b0427b4bfba1ce11da37ac52b0a4e16d420f40439a16010c615852b0a5214946a787c10f861f243e287cf0ffa1f8c263846d02821bd406a80610072035c5fd4d1d80d61082653c18309f1319e293852901ca11e2021c0431a152d66079802a904f1d0c2a142a58a56149415246f58a5614a402284131a390a96126933308d9010e0218c670a56149412682990f8a1f8c174846c853314ac292933480870a645fd80430dea14ac292826d052e0a946538d590b6e186c2be85dd104e11aa14cc04301ae00c4295852508da1fa43f1875d0f8a41dc6ac8b5904da0a648a68ca6a68318b417b50a18e82428299fc73508454cf62348467169144460fb9110a6770fac3398722a0d707b48355205a40a15126fbc2010a89372e6e58335063e37da8dcc39d2371372e6e583211cd14cde304900b266e0b025ecc58317b146ce0af91b3229d4b7696e900aa6730064064823b201518ee31d86370e454cde0648268a66b0934999846a88e311c4999c7e50f8d18be318862f0e45335e0f383cb010e062a39fc73f0e99335666b8cd503c119be337866d0aed4cc61c09134a5eb12ec0eb846085e70bcc1a14e4fa5ea393a996cf211ef20c7c740532b8ce212ea994c5c3087105a63a08548822f045c08883ed219207840b491468c7b18f401590c900a20b12224c3fd0891498e24f926309314c9e1fe85710ac617ec22153258aba159c2fd4acb83ce0f2c0438acaa6470efc3968be323b54c7e2e085fa8de7147c37953118b46169c351530f8a361bca982c7130e0e188a980c13307194bce1c68352821f08043a085e28213043c0028108a5ab161c2b385c120e216b2967ca8b16ce0ee45c24aa3875e2a8a95fc2bb23952e4639a872b173d23b616888ec96ab2a3c5cd84f317212b1e2e98ac696431cc45aa472f8e5e2c8293cc6752621447e3a0911e915b1aac456468b8cea1a2a5dbc6af176d47261e891c8a1b3149c86c4ae780ca49e2218c4e508612b8e01a8b30942f2b9c5718a16a55b1cc429e52a9a06a1002413c7e3104d4a7e0a881e08f0f13045d9464f8f0e193a8e5c0512395494e0e784e6a49313dc40587c6a48749243e1520b806a00dc6e751ef8fc6209c2ef47598fc61d628eec4bf171545d68ba82cd05ce2c8a30ec7350c3a108a841c06f2105450e8a18716a3ab0b4417388f2a397167c11c51b58c4e41a28bdc6270c9945d65cb82d11629296610a8a589d4700d48344db78afa101a570c4e108852b1e2be8ea2954f4bcc1438db7050a4bca506caa70291282e5068a0b15c1215e42b8ac697330584278927c90af2e641be88568147025c051516184ae02541564a0d941607bc0f48a0ca22b02a422350ff81fa126a84bc0850551415698086cca06f02a49404ac7958e22a27f2d299037a0e4a343c16d224d01b632291db00da1a1a7f0c06d25cd3c5e2f98ad69ce7084c10782a89c03404480d414b824e052c8f04d9d86ee130c9104a9387620ecc5494b558e662d526c7c3c909010636081818c9b03058455d4d6d865e38e2546c4ef151935a67028f17063a39da52cca590055036606c84228c571cc433384bd0c55274e057931c92ff25fc4e989e306ee26024e9c36f06e226224bfc0a513860df44bf49c1938235b44f149c193a60dc41b289c093a7274c0524b299ad236045ce82d3165136067f090969ad335a45024d718a0a494a6b4cfe113c52f2e38c93110c152c7626184c1163927c60a089f0978b03cc24b4bc3a022322c24c4b038e261c2c5814b9990ae0d9444b4b9585e24af25aac72717352b1e4a18363123d2ace27a917a94b31c8438f80f52075295e10180c701bd294e63290110935290e39983f094472f145118a5314ad288e26184c117851fce5118a590fe6290c529c4bd14a529665118ab316aa2962511cac70fe6290c25e8a3f05aa288a3f9c4c309821fca563cab314b212fc5634b899baa0c847394b6d8c6a0c22593c0c708b929fe53f8b4116da0ec45484b218e621ccc5cb4b1f863e3802505c1f703d607c45054aed8b9209aa52ccaed14b12c4e18c8f2296172e7c54883b916d92bfe7ab8e0506423c5a576ca4705aa28a2521ca5715da290a579ca9309e22e52576c2d514491db650d876c95d72bac7f280a506fa2252575c90712860ddc44d4ae9920e250c322894695130eac1de83bf15112b9601b8b3095c3290c0f28a8e95bf18d43754ad78426083c1564ac7963e0b545c647f38fe62c720c6c3bd0d1245cc0c64ac58cba4a0a55dc1e9077a45d434448d38e261c642b988d294ff)))) (q (q (ReplayFast.packedGroup 6 0x3ac3bf4b718c4e2f625b1c31f06620cd46fa4b6196c20c741978f3096c3388c18b8e0296b319cc9984b4d82be0ee40c54a9b9c0240aa4e6c011007200f44e64a9585ce0ba44f24a83a10e197a53bca7715122a4c5414a67851e31e2117c3e907b108263cb82090c52038c3b08747045e49d2528c53122bd27a606281fb014e037a4f3c47f14cd259606292810e86441c220862292b7031481b421d8b0608724abc5852545253601d8b5887674c9484242038766080a4a4c7130e3e1c2c94d905891d303a49a0483f888a4ca42254833842e372c79c831d1c55201630d90448fc3159c2af85ac8ee33e2c7cf844f1f2915b62b585630b5915962b685650b591cf61f687430c121c8a37fc371077e191419b46fb87d604dc81d867306a5196e0168181011d140e0108011023d13a6136900689cf00c420142e385c640bc62e4437841601a43a343df8c960f7c2ee42e39a0234642c2803705c634e421b80d509ce34a422784090f9a1f14122823f0f161f8c66c8c890e2e11bc028859d0c2e20a482c84e889cf161401b84e705c6140a21bcd390b0a00dc27382e3086e34a4281cd57087e328c6a984090f8e40cc30d9236886f34e468c84e70072161401b82e3089e10243e187cd0f9e1e2c4028717191201442ce8061048a33640ab8829086e308a273cbf5005e0b8c69c8d010b0a10243e6875d01ae139a274cd55063e3302273c08b229a01ac6518d571a510b8e68c8d0105c609b42c4828517ea34e41438d53087e34a4227824d0f861f1480087e32106328c2e29285050633b437283970bf6185c2d5846f21020354319926b093110de18e8cc085c70b8c1378ca285c710dc6aa826d0e3e077c27385c5050a2fd48e79285058a0e3c1cb8cc11a0243d4126833b0f861e5c17144e7850e354a21bc28319d90d9e396837110661eec95d87b886cb00dc01a8dc484070d8417886690d3a1c9c3228203107e1a0a101c7a30f563f920e0c4f503d646920ddc65b11d104f61f686110e45010e09e80430a1e14ac1b28527027a2dfc2a2854304061d0c5d789e88087010c2c4813d09d20d94295852906ce07040e382010376429c54a41bba14e04f427383650086190c37f852b03761bec2948b7d1756292c1e284fd0a861f843a1837d086e2e9a1b3c13d00860d9c318863309fa4aac2a244e98a0644b21b3c13d06ca14ac294836709d211fc4a444e9827a0d9c1ff81c1038a1abc2bb84fd09d1139e39e85010a850d9e0e081c509fa139c3838542838313f42a2417582ea337a0a2c0391a1504f629283650a5631144a7894d0a522e942938bad028a017409e414586ca14ac2938525175a14a45d2813f16c2010c32181bb03821bec526836712ae19c45d991e9108e1dc40a2847f0202141424c49578a5614942948ba50a4e477c5d64429a3261b2a1b2c42906c910de30d8c3f148510ae2878df686cb10ac29385290a4a0d9421b8bba86cb256c02185890a52149c4ab895908560d9438591970a1e2e8c64b920492b710dc21546798a1e12e6101854486cb10ac4ad873d0e8210a402186350e12190c37f852703761bec29484b917822e1c5df86791bee13b44b2870306b20d9489d8b6292cb149c29483a9078a0ebc54d8fef16e11c0e3659149148519e62948527177e2e1c5e080430c861c0c37d8a510cf21a0c42487bf23b62d3225cc42b008618cc38587090971256e21480430c6610ac38587090a4e14a429284b9177510a6215870b0852116a25cc4b908c110ae21589e712b6010a215c9e724f246bc4f38be30a4e14946228bbd12ca259c305846103ae10ac8538576988b16240214bbda35e14942938be312ca259c4f38043177a318422d86330c152ef65de804297c710a46224bbd8b1a110a4f3c9e7235e149c2928529177610a429385250a5231145dd49e7a35e14a429285270a0a2eea4adc48f19e119e62938529170e0df452844e18852110a21acbe307e106361b7818c80872ef402192b7086a010c5de870909fa47040e38544886f1c2c38492f4886b010c5de852b0a5210d45be84fd0a8615143a18203174e0bac4f34435808645dc5de4043808610dc5de40438cf22ef402185230a5214941ff847f12b6121c242860b08b6118421a84e109ae07240ee9091093d337e0b8802a8cf314ac2928529174a4b1c5de44378a0a125a09ec47f24f2477c25b87110cf2073c09e8577086e13aa5dec52b0a4e14a42928bbd19be2eec5d68cf1896e12d40eb871908c1337e5de8cb18a1e125a5e5d14b07e12ef62948cb10a4e2f2c8d78743177a2e1c287854504060bac4f74cb199622f2a5d7c2eb175d32c68cb81c709761c248d74ba38a56149c29481c70392429c5d1860f08c12f2e292852712ca14ac5d6852917760ffc0218bcb08c2075c85384bb0e3219d422d8c97885615da630c45b08ba1c6425cc1d70971311622d845d0e264622612c0a70889304e0bb913c97cb141c35346af8d561abc2bb4ba9818e1182542c5811ab11fa62cd86750aed000e295852700051f8629585290a4a2ea45d287898e82150a236c7e50fa511ae018918105e90a96295852700de16f41fc42998fc61f62021c58708d60a6429585251a0a010c23687e1054911b680086f5087a33c2021c2991a0a010c2368be4852b0a5481f446d8a5614942c58c450fd2304c58287890fce) (q (ReplayFast.packedGroup 6 0x43647c689310c021e0c25284ad202a134a7c6c3c707fa2c9c2d58fe2956319c449983c711ea0f9c5588127025a226c48b8673218e4cc25b1c3c711ea0ff405a80bf10f22c9c498477595d224ec1fe83ff1826141427184e50e2607448018931124a0ee427a817b0d6e0ff448383d90eea3e342278f9695d305ec4adc7410a1e43c48ee45d787fa441a1e3c90724260f1c5b18947117a44f449885730ac60ff41e4895b0bae24ec7cc8463127e16ac87d8ae90cbe0f747cd844f1f213e665b19213117a0ffc1fe895b182624dc0b089470bae24ec39583c903d613cc85d91a30202190c85545d7878e03144b290370bad259630489648baf2d8c90983dd11b20ff445e8947079244f449885630ae2175a4adcb63078e484c45e8947079244f44988563004a15c41fe83d9254e256c46c82692226175e49f85fb0bae3e3c7cc844f1f41256e4ad83c6a54f0f1c5b19213124a251c45e913d126200942b883fd12761dd4231893f222609a42f99114a4d7047c85551679b96459c46552418ac615cc910c65f2155484e8c985f90bde1fd446c45018a021a9a8c9c3fd23252d8e4f483c696c32d8c5b052058a1e230a8fec4c3097e254c338894aa3eb210c34151ef8e320b028f4c3ff096d478e2b9856307fe197c24b5167a2ce25ca8eec029002e0ffc8ee51df88ca11a44a851b787fa0ffc27284e303a21c4c161516789e225b28a0c4bf111d1a9e1fe83ff0d4d372e6e584f309ea259a6e5c8c309de230266bc51d117919c63388a1a969b0ffc3348667122e406c49943c7a2ce21e489e893107fa477c49d8465169a110c0fa85d30be617bc46c89470e56372c40a882f19ae22f4874893709de0f1a66bc4f519ad372e8aa91f522812d3689e893110f2459c8ef893b08ca07d42768b4d0ba617cc2f788d9128e1cac2118815105e335c45e850d126e0f1e8db83c7120d335e0fa872b0846205482e83fd07fe0f2c66b8acb1b96057449b869909d52d3628e84ed227a24c443c916723be24ec23281f5117a478c3a6916f0e4a251c211881520ba2d328f1c025002e0ff40588446a3bf143c8548025002e0ff422184450be602c28eec11f093146962878444969b13d41fe83ff169a111a8c9c51b08852d360428b4d124a304c49b8907079249ea8c4c3ff230304d425b5167927e457e1748878a297080428851498cb220c25f2c3fd07fe2f9289ec6132279450e492869b182624da8a0c93721d222f289ec3fd01a2400a896c1cf038e06ba5dec3fd1779441e303845aa1d305b427250e790f2236416588f4a08742a40579326902f057c0f58731097a228440b8813102a210c3d5905d20860624189832123c12d0e1c08b42a1bf4a9c748505383f247624c6ca6505ca2632828c3c514ed2a0653b8a8915013dc67b88ebf06463e8a823c5f30e7d3ec67108e95066a3ec281fd03f06622d8281fd03f1bae0c6c6e2503f86320ccc73a503b8a3612727fbc29d07b93f96999846e9f3f0dc48294dcb89ea07ac865483380fe10e226fc4df09391b466e5883288631414218426389ea098c1e286d10f713e2e2df85c10e4537de6fb8aaa9d4b130c092836b23c5380603893089b3b0f246ce4df7a5620ed45e04d719526480a4cecab505ca26726a9c51d08892f1e6a98bc69ab30ba41738980978f2f1c5a04d559c82374c18f8dfe9aa70b9c17489c29a9f17dc2f485769a8b0ae48b392229a734b9475d4d2b940e0b945cf4d2985ca2e5a68ed08f0aee17141614a3b93c60b644d34a0f94fe28ec5074d1b8602190268cc7070c81342e8b481fb03c2037c0498ff29a0b19cc8fe4b7b85ba288a585c43b093d2a8e2df85c522352a1e5858aa3150e0f145bd4aa3875a2a8a680c5cf09ae10e267fc55f24252f1e17289ca948b29148ee8b9696ef09641554b73850e4ad24c3c98705ca29125adc3d90561195e32886570aed2cde94b91c2953b07e408b815a940b281417482e713c5281650282e51739296e1f680c900fe0782507ca9f141e2a4454e8127097e450251dca3b16b62e7c5e38bcd14b612fc0a34a3ba3662cdc5b98b7719fe28ea5b7c3c916dd33fe25f92208907120c24d4cf183464c72676c51b093d31861398c6099bf0b148058cd9829a4c6a630c03124812e9e2e28c60962f15bc5d349bb93be12f44ed483d907a2c5c4dd4cc1927a0ba443b4b17859e0b344f049bb93760b9458b4ca3a5de27fa64bcd71093d3226158807505553186911826500f20b1262ec441035d311612682dd228520468418ff7102130fe94b863c817b02f49124c2381ae00c4034808b0eae1d747fe87cd049e153c2044bf5806a437a5f1d11f021e01825e0c0c505892efe0638bbd8c0e400a59dc5ef0c452cb60f584f108450e1e02f8a2d070e43d41198b3b014a0e341bf8bb309862cb25d9c7490b592cee1c38b41223e2cfc59d805f145a43d488f8b3f17662ef481782451d752ece25f8bb2977b0e1c5a0911f167e43d402f8a2d16761cd4874812717652cee23191d316752cb633c8b3e870f430430485ab12ca089c0528b3f00be28b41bf84c3177a2cb40928669070d2ef62d580a50c12259459f805f145a07c41bf873110b62ece09f8b3c975f171414f928486d30da45964bad82664bda419c8331d492eae12e86b1074d2e9e12c885e97470acc7e64b7f847608dc02982c281d7) (ReplayFast.packedGroup 6 0x147424c81a30889007e077824f07fa0ffc00f851b092e1b94221401f8ae600a42b1801707fe007c24c84970202047c32f895b07fa0ffc0e091670361070660983d88363091420d401f875215cc0148563002e0ffc282850f003e197c24d8101023e055c0d888b312262434487872b1732417c45041b18ae600a41fe81b106560c447a58fd71f960c2c126838f072e1f0c3828f14836315cc01483fd07de3d84185824d071e0e5c3e18ffd0361007e287850509da0ea41fe83ff003e3ef47e2821b0c86125471481c106521a4c7b041c19166244c486890f099e070210dc3ff1f8a0ff47de867f0052005c7e5849b0c4e047c0ab8f61065622cc486890f17b2017c2d584d1005e21cc88b8910803f15cc014801707fa0ffc1268c790f863ff410d849b023e055c00f830b06120e3c1cb8b590362431c1b683c6803f007c2b590c504760fbc120832b1df10fbe790831f1ef1086e24a821b07de0c4418e86931c1d0fbe6ff83290d263c8210dc57300520ff4185838f072e1a4c0d883291c6642246f741b19ed6422478140ef849e15cc2b1821b1f0609343e187cd0f8e1fac3c590330e2e0fbc0d880ef0cbe256c29084951c3e0ca43498f528a430ffc7d283fd1f2a00a47d590d522ce3cac81084e281df0ffc7d283fd1f2a3e0c35b8be50a3603bc7d58fad099a17e446f41b187fe3e941fe8f95003e005c28e8fab0932435408c8f2b213e212c0d843ef87fe3ebc55e8f830e2e00a400b832b0a7e3d4c91d8e1e8437093c1f7821b0a42146c19883230052005c3ef811f092a055c7bc47df865e0c8c2b1928d2156383c3bac69324c1148628d8775116502fe05a80bf10e61124484421b87de086c46888b30a421dd6489865b878a06da290c3fd0bf2110a10dc3ef043622bc20ec3bd036d086e1fe821b0152111210dc24f065e0c5c19183ff0436427c20d841d093215cc01483fd07fe055c0a98f611e42465c200830b0f8e304c81991671b9603bc2fc8f76883b0ff47b581571c65106e7ba81571c7d0fbe127801f002e0ff420e83ef1f7a09343e6878b0e2e0c8c1988317065e3dac7eb8f3d083638ca20ec01f002e0ffc7e2824d0f9a1e2c38b832306620c5c1978f731fba3d1471d841b82ae212c84f849503610fbe127851d07fa43a41f784cd11be02bc22243ef803e005c7e4824d0f9a1e2c38b8323062e0cbc7ba8f491c7e212c0ab81b1213d093e012857107fa0ffc75a8ec1049e397c20d8e9107de23441338269078e304c1df83bd11be23bc45784cd0a423b121f7c24f1cbe106c20e8e911d5a0ff475a8ea10fbe35f43ba865b07dd1dd63ab875d20021f34204854f00d61dd232dc3fd1d6a01ac01480170cb6023c6e9817b24751f7e1278e5f0836107474883fd1d6a3a842b98563053e3b1c2da88630d6e1b0c764865f0d260fba20ece911d4200a400b8031006a35f46e9841d015e047c0ab83ef87de3a0220ecea1006a374c0188d7d07fe3b041fe8eb5004a15c4468826704d20f1c60983bd11be22bc26681a51d89106e1278e5f1d4200a40128017083600c401a8d7d1ba60a6c0d1918d00be047a20dc24f1cbe3ab41ff8ec107fa3ad475080250ae20fcc3ef829b10ca099c134913d18260e5c46d88df1ce2107420d88bc8fbf0ff475a8d7d00d63a8420187cd0eba34e4045424f87fa3ad403785bd0fbe1e4443c824e917b03a420187c320021fac3a38341081a2bda43cc2b3056a431c72547df87fa3ad42de806f1d5a1f7c3bac341089e3aea3aac3c704cd0fbe1f781b68e0b3ff484446c789361b9c24c453da09a102229dc7110e0e1a5a256c9212036258a0dbc1b72426251a224c3fd164d0f8e2f79192836f0f8c45e851d036e174c1f188bd078e112425680af21cd12b61f180a7117906de256893b0e560f8c45e853d078e23d41f38ab10e0a1d54874893709de1dd45a689430ce224cc43c86c710aa206c3da84230a7606dc44dc4a509a521e61e388f507ce14f4256893b15621c143aa83e3117a43a449b84ef0eea2d344a1867112660ffc321849d0202046444d890703e241d419390ca8eeb1cac29283ff0efa213c3638643092d1c16382893f095a24ec1f188bd07fa175c498846510f2029c6a947058e0a1d561f18cd68e0b457c1f188bd07fa3092256c3e3117a1adc1fe8517208611121f1c53d078e23d41f383fd095a250c5a6872715620f8c49d892507722ba43be8821109e1eb48f988d90e0a079c43c80a9222a11142e984ed0d991c1649284ad12861c9c29e8ab1078e23d41f38b4d07c624ec57488210f5a47dc177870502be2d8c1fe83ff0eaa04843ba8933025a245c7c6893709fe138c38890c706ad3e361e388f507ce12b44a18b4d0e4e14f455883e312762ba4382892502be2d8c3aa877512661e0c3da84f309a64364258850f1fa52ba6293852b126e45dc4984925924a078c1f191971275249629e83ff07fa2494609893702c212b44a18727169a0f1c47a83e71562149c38283e312762d8c3aa87751266049c215889a8eeb04848f4453d87fa0ffc34e914287c72ac425689430e4e2d341e388f507ce0ff41ff852503d613d43ba853d1026206c3c183e322852ac61e388f507fa17f4300845b12611dd625e84c31266462444d44ad96c60f1c47a83e715d224ec292872b03d613d433889330eea24dc0b0869b1562))) (q (q (ReplayFast.packedGroup 6 0x3dec05c87c312ad114e1e2872d0ae6158c2b8856b10aa1b342e982b116e61502228c52703861dfc3c188031135094605d83ff089e11442298f89038612943c140bb87fa0ffc7c384a31f2502de1fe83ff2036286c25b86712312198438887190242073c0eb84eb2006215c05b83430f521e8c3db80bb115225ac4a9851d118e07940b08c8312060f1c17d851b12f102ee1ff901b0ce2462442b80bb0986094423ac51d111d09468c484c307fe12dc0eb83fd14361c64801889d039e1c4427588a30cc2048405b83430f461edc3d481eb02c2320c28d8251112502ee05d8a1b0cc20ffc80d8671231212dc42b8121016e0d0c3d187b70f52075c1fe87192006073c38884eb114a259c4a7851d1186146c0f2816104a2320c47e40bb94361c241ff80bb096d09461e382fb14860f041d688ef226e24ba05bc3ff231219c480d8897123e130c287891a80970ffc0258671231211d492086e70935012e2b98563016e19fc02590ab0dce197a025c0b7034e012c45f84bd2409012e0258251016d134628d896284a3005c0d38029023e04041d484ed036e0dc439981e907e21eec3de87a10ef21bfc2f186cf097a191c128896c816f02dc38084d08e53201c17d868912e225e439291088e03005c0d3802924751b3e1fe83ff217a178c4938c1312b1191e1d484ed0dc2442428388c312ce178e0f481610311134605b85730ac6134485545218a2622fa21ac69b0e5a1b2a13cc8a3097e259a128c3fd07fe304c28483d8817b15cc2b185710ad6227c4ac89630d364c8a05bc04b075215cc01485630ae215ac1fe83ff017a147405b83090616304c1288961113e34143398279168607fc43e81b707ba0bac4af83658be6111a13cc95912c61a6c45f816109da0ff408084950d2e47ec392895d03d645b482a42518ae600a41858397071e09e424a836504a210d429085e304c6365c1948d628bc70ff471683291ecd148677f83291bd510d67ac83291c4909461fe8dcd1d323a9c72b8d75006a01ac2de827304a21e443e5840286cb0ff41ff84a306ca148474f8dd11d66397421a87c08a430ff41ff83291ace389c71882631bd909e62b9802906160e5c1c783fd07fe09e429084a31faa36f47618f1304c63f1a290c3fd1f9e36d47dc8eb104c63c3a13cc3fd0a42178c2c1832b1ece365c77f8f5900d64a8c13c85bd242e1f0a2f1c3fd1d323a9c72b8d750b024a8c3e18ffd04e64222290c3fd07fe128c1b2832b1d3e3acc6bd8e5d0b024a8c21ac7c32002420c2278eb886cb0ff41ff8f691cfe366c7808f5f04c701ac13c85bd04a240a412640b780960ffc05b8521086a1254131832b0bc5098e1ff8f4709463cea05bc51b009614744b085710ad602f42b18573113e02dc24a90c512320ffc4b181b706b63c8c78c8d911e363c7c323922b254502de1b290ab0dce258c32190c5123222fc0f580b70ba606dc1ad82628a430ffc29084350652178e78d84a31e3d10d61ff8e6f094639aa05ec04b0ae6158c0a084752156190c373865f017a147425f814108ea10d42908103240914861ff8dfd094637e221ac14108ea42ac2b986e70c8613b401483fd07fe0c2c60985210206230421a88ca8a430ffc1fe857300520c2c609814108ea42ac2b186e70cbe190c1d484ed0a1e230c4b3897303ca4c0c2d5872912dd11d601480170a4102f602584ed0ae600a41fe83ff017a0c241858d051826258c4ac84358d364c8c0db40bd809602f420dc51d117d02f60a08029002e05ec081811f06e637ca05bc3fd088d012e276804b017a069c05b816286cb143c4ae41638052005c08f9189121502de1d485730052005c1fe83ff02c648bc459830b1826243420d81610a5204041ff805f10e6079c05b81890ee60a4c3a984a706ca3ed220dc3e107ce0f1c478436587fe36cc1b28eaa8527200429484a309561c020b1c029002e48ec0b187df094639ac78d8f3b006e1a048da416387fe3cdc2518f32817b012c85540bb838e178a025c3a909da15cc014856307fa0ffc32186e7092a197c48980bd06120c2c6098397121a1a6c0258359070222540db872d03de10d2025c91307fe0ff4609890d0d360e3c338890b10ce0ea427683f302c6128c25384750526106c73d8d751b9a3a9c72b8031028601ac51a85bd244a2254367876316b221547fe8747044e012c05d8252883719c448584a30b0a106c6cb8d630f27050c203441b8ce2242c20d8895097e143c487441b968607fc0fc887311660d960438c7885270ff47ac8dad1d323c347d98e25028600bc13c810b230e42220b1c3ff07fa304c48683a902c63d7c1228e9e82c7244c34d84ed07fe16ac488908d0526215473f8d7b1ba21ed40a180310806134c3e681630f250a4e2d585630ae20ffc63c829304da362c2fd827b1b750a4e2b1857107fe31e42d5826d04f20a4c2fd8f10817b02f42b98563083502f605e8e69048a3c6205ec7df06ca02f46f982451b8902f6072884b017a3992425c58518f2101c0a182851b211f7e1ff8e6f048a3c7a3ebc26f050a3632382c0370b0a1bc486a4521834e047a268c6e708371a4c32f43ef848a090c725424f889e4a8c3eb8a6e843705ac1cf41c1a21a192a00fc01f0363158c00b8222817f0c8c38b40b7816e02fc484913d11e1068e8288a8081df0ffc2898496803f03bc00f83fd07fe) (ReplayFast.packedGroup 6 0x23c02580b312220214276851b0a3a14144bb88c512d21cac0b081b706da2aea059c2e7036d023e28780b7011e02cc2d5816302ff2294260897082c712f425f88a8816b253c8fe889c816716ac02f80b7011e058c17283c7016612f416789028167143c05b808f0a5213b4059897111fa199c05a85d7129e146c28e85050c0225cc46189670e4e1a6c0f390d90f05058e28780b7011e220425e888681cf1cdc3968972816f02dc0bd91890ce2145c0b140b787fe4624338804b0ae600a42b1851b0cbe4c7424d408f836e012c04780b7034a039c27685092156242c32180bc81cf147c05bc4d1117e15c42b585630ae6023c44f81ef00960214276872d031a242a047c04b010a13b4485817f12ba1cdc05b896106e2060445f80e71576023c4b141818ae6158c0d2851f244105fe485810f0096021427689610e660dc40bf85190a0222fc6c0895882ff2584025808509da258c29080e7877e19141b8873307fa0ffc0f48abb0e0605740b0869909d6256205dc87d08ca252a047c1610a0e2562025c1b1009502265ff8402809702241fe804b011e12f425f84470b5617cc45488eb00be0b6c443408f8096143c04484ed0ae6158c2b8856b07fa111c2d585d30bde17cc4b889730a82130439388a50a3a141402f88c312ce2b2c440404b811e012a059c3e107ce0f1c47e404b8a1e022402582ef09da0ff44b784bd097e25d4453851b0a3a14148628977118a25a448e872b03d6058434d83e5025a017c44280bb0166477a05dc251036d023e287808f01760b4447e40bb85ce0f1a047c08900960bbc04780bb05d606da05dc735097e12f429484ed07fa21ac44390c50a3614742828875111a21b443f83e5025a19ac0f5869b02c202ec43d80b388ba116c05985fd08a102ee39a84630bfe039a047c089097e143c27683fd0892111c02f85d3113a023c0f580b8811302ec044416382c611d4261851d1185058e28e88c681cf1e0c40d8b2c817746241ff84b711c2427a05cc4630bfe187205bc5ab05ce257a044c4d10d6e02244b0851d117e143c28280e712b9022628e88bf009613b40db84d105de15cc2b185710ad60f1448580891232431444f810323b645cc36740898e5a0f141fe83ff05e20d6c49382fb18261ef43dc89590ef220bc34d85e306421b2a025c0b70172106c05c804b0a3a146c465404b8172012c044851d01d5023e28e9141118502260df8453006202ec03584030f9a06dc3ae808f05be0222075c1b7077e22ca05cc50f017203ac02584bd0cfe0ffc28d897302c6490424a890f0c8a3ea42518f9082c712f41e4890e81d702e405b850f12ba146c282896301cf256407383c91215039e4b181eb0cfe05ec1ff80e709360404240816281cf15cc93440b98a1e02dc27683fd07fe02e4073895d12b207ac6098507124e258c34e91f70e560ee495e87ab0202213c85586430d95039e05c804b07fe0a4c073845301d605fc2518d7506620cbc6da84951ac505fe6bd8331065e36f424a8d6681d700942b883ff01d6128c6bd8db118f209b41e08277078e099c6c540eb804a15c46d68d7518f209dc13683c10eaa3622073c3fd07fe039c0c080eb02fe06245338fbb09463eca0c4c3fd07fe3a9c2518eb282ff0ff41ff817f09463acc7188331092a3f520bfc3fd1d4e38b419884951f9d03ae0c080eb094605fc24a8dcd031238920bfc4a302fe3a647dc8331051e00bc5b8417f80d600c420187c30f92400441184250a9e155c0bf8eb1051e1074638417fa0d20f2432440eb87fe0b4c24a80eb1fa23aac7da833114cd03ae035818102fe07ac29483ff095212ac075872b07920f2c10e803118f2100c76187c320d2400483e421d80d60ffc74f8cf91f8e00bc35d821d17b21e142ab900108ae0fe2075c3ff01d63a7c7e38331005e160c327821c81d701ac29483f307fe00c420187c30f92400441184250842153c2ab8559081a116432487471a9203aa169c18107fe389c6e88189851e107463c40e787fe02ec03581bf0062100c3e187c920021fac41184250842153c2ab85b90b76039c7c4844f1f39039e0f5852909da128c252847d19c6039407381891c2e1dcc24a877d1f221cac32441bf87fe06fa149c50512cd06fe7c084a31ef502e605c81bf129e44f447e81b70bae0b544b741bf817202dc0db81bf129644f447c83fd052621f45df82d512bd0a4e89e82d311f106fe02580b9036e12fc0df8293099e227447b84a705be0bac46d904712a1133e89e844910e20bac2eb890085270acc1698293077a242426780c710e5133e5de84491fc50a4e25f829301660ff422e889d094f017c43d445387fe36842518da685270a4c05d873707c207ac0b0852705920b543bf875320ba204c93d8b99165a01ac016808b0eb211ba149c3ff094e12ac7c441bf92a6112489e888705a6240a05cc0b7009613b428d80b9036e06fc4b0896304a2118c2d5895e84a30f1439b81eb02c242ec2118101102a42ac4178643086906fe39b83e103d6058429383ff08a602ec0df82931f12129c267875304a2466a149c293089e466a0dfc0bb07fe06fc22c84cf1f11114e1e283bd122506fe0df873707c207ac0b085270176094422c9111048a3a2205cc16107e6257443489730d3606dc1f081e9078a02ec22987790f6a43640c4818b09a6116401680e51d12)) (q (ReplayFast.packedGroup 6 0x84410983a1073e1c4488741f19d9a391413d8eec837f029c0c441bd816206220b2c1650422084c55281bd19820844109901902c906f60b282110426406417282e7110506de7368e7d0626373a0d8c8d7128a0edc491418d89fe10e20b2c8f302ca0b644664189841e084c0bf81819ae609cc729417f84de0a146c3416582ca17cc4798ad701520b944374177815e39ca0b4c4f3086905968ea88fe82c7083c10985f9055502d60bb80b4828f0bf41d340078c52001c325412d806a16046174127874a1c548ec412387a206ba077c03518061022073d2031ae202f61dc8b44816f07ac0f481e713bd02d610a82130d660e9a025cd59130d007e14d91b8802f005c2d5804b0fea007a059c5810c95023e3398354802f15b41f18016804b0ec42788816802f012c00f8017122625e401288ab06ee023c2b985630cbe012c1ff81b70e66049c0f783bb11960fc492287bd0202206c24e84ed0a26151c4b940299b86379418f8df0804b005c2b985630cbe25e4489804b07fe06dc1b8801f093602f413683bb02320f747a940178096005c136801e802f15cc2b1865f0052005c01281b715d602cc05a80a5112a07bc97e87bd103602dc48780ef24d502de025854709de46c448680b7116502d601281b701661cb457580e70ac6005c7fa85730cbe012c05a88a923b61ef440d8127118e048c05b897112d613bc2a34127809600a400b83ff02f6051c08f85a0824703bc46340b58e5a012c091812725ce21243df8689100e0b7c17088a5016a229a093c5730ac615c42b583ff0cce19a444f901b112d048e322872d00960fcc1ff91db03de0e443dd87b706ce1bf433186650cd21dbc3d087ab0baa2b1c99184ed093a04049448339066e06f4091820704f6156c1ca8799041902ce396804b0ae6158c2b8856b11a2224435e80b3072104861da862281d70dcc1bf80a4804b0094073c1b7077e0f0c46840bd87fe055c24d4025836e15cc2b1865f017a0ffc01290e10096039c16488fd11e23e7c48140258ae6158c32f80bd004a0b64073c04b0ae6158c2b8856b0a8223447cf86bc804b00942b883fd07fe13b424e81191b96304c13491b6817b0ffc65840bb86f646c205bc50921d102d6447860510d502ce333866911b9023e1ff8127024a12b2025c029002e0ffc025808f23121264080811f0096023c33891e3011e462433883ff2036012c2b980290612125c8e4864306be02cc1ff808f096e071c0258a1b0e1215248c4871907fa075c80180b50e22138c09086610ce2406c05b88a9123e25ac052892b03e2059417883430f521e94641879f12064a1c1d583c6816f02cc1ff808f096e071c0258a1b0e1215248c4871907fa075c80180b50a561c4427181210cc2406c2618731112e228c44a889907ca1a8417892990f4a1e9c3cf8781250e18041d583c7112502ce1ff808f096e071c0258a1b0e12152409091890ce2406c0148017114a25c448d836b092e126432181011fd602cc4b9811f121e472449482f125321e943cf9287075606da059c04b07fe023c33884970ae6158c7fc408f80960ffc04780b3017a02dc85088c3092e126407386430202243c4b983c90176459c4b380eb0ef2215421a81b681d7178c0db40bb817a012c04780b72142039c4b980b31186243c1e483ff0932040424b86430ae600a41fe8c1312520c2c862891b05e247dc3d787a106ba4a1a05bc0bd011e02ec05b890e817702ec0758667017a02cc047804b07fe125c05b8643118606dc1ba873303d20ef452191f50f7503ae05e808f016e25c205ec0bb0166023c02585730ac60ffc25e80bd118e125c24c8101014a197c353896b083a2e6482e87b9036e0db439440bd8166023c02583ff017a125c24c80e70c86040445988cb01d606dc1fe83ff03ee4c2c1b687bb17f21e84460833718260bbc45c90c505e222d205ec0bd0cb606dc1de80e7122502f605e804b07fe125c3218499020204b4278816124fa417440a80e703d6058c2d5897682c74cfc83c8463111a11244aa412d89e207ac395930281cf012c8a440bd81ce02f439b81b681cf012c41840bd8cb2190c05d808f00960ff41ff84990202039c60984e509c602f4645815d0d3213d48628913125e2484178812d0cd60e4c1ae92ed0f5d039e0f5808f00960ff44b6890d01ce269488e91ea81cf16ac02f896908d221fa05ec1010c860ff41ff8c1309ca138c645815d0d32431493e87730ef21eac42a86cb122624bc8d58920817702cc047804b07fa0ffc45f84970932190c080890b016e25740f580bb0cb2258c27a872b07924c0c4ac8c13124e322c95e90c505e2246205dc0b3117e023c05b895d03d60ffc02584991216040424b85730ac6258432f87310d4e25640b084f10176107485d40bb8ada017c2eb80ba816f0ffc02584970ae6158c10081690a22197a059c08f00960ffc08c8498811f012c04780b312ba02dc28c81fd23c502de02591dc8167012c8ee804b016605fc28c91e2816706dc02590e907fa0ffc24b91f90c8619644528967121e25cc07391db0d360efc3dc882f0d92174c221408f80960ffc29a84970c86023c25f816323ba196487488ab112a09e40db836d17f1023e02583ff092e190c2b985630ae215ac44f84c312c2477432c90e912c6242c4ac84ef017a06da025c50f011e012c059896e8097) (ReplayFast.packedGroup 6 0x133401f86a2899b14b42978c59099a314c3308537191e055c52a45638d4e3122093c6650d4200fc2ba869309da077c0ed81cd03aa1c6c0ab80610712006c2218357263a355c6458563024d1a9e25187508d47055c03082190036274a350c6650cdd19d66188c631892311c5eb8c5718b2101425192428ce31714372829d0bf519be276852f0a6620fc0088019245108662968531043119962ba8693241915d627681df039a412433280df012e015c24b85b90aea11f2335c1df039a4482332c6650e3e077c162883c8ccb16ac82484ed03b61c6c24b8c3702ae4b8a331c52d0a662d2a330c52d0a5e14cc4fd8bc88bab14bc29885bb16ea175460f465b99e6355c64c46478c8e315a32bc5310a5e32dc5ba8d248c9f14c42978cc316ea351a323cc37187118f684e858b09da14c429782238446004c931461d996e32ec2278cb48c17355c21f8c0704f6309a302c0590055133e0fb84bd0cce133a2ffccbd094632d2266cc4d099a315a2fecd4b063e32f22f1c4931a4e13346a145d998b233f465f8d430e0a349a2ebccbf063a31622eacd4b066a315a2ddc5bb185a300418f8c088b7749cc663831d18d116e624f8bd5092d1686313862909bf33ec61b8cb289b7136c26f406d86ee01b22c9c73b22f115fe5c48335163d15de2f385ed072915ce008801900fa01840ac929e8ae300e48be456b8ad616ac2b6c56d149e12f4525456d897e1eca2b5cba5149a16ac3c3456381e233c2272c0e508f504e62728139096d156e2c487748a8f4c041ab45418e762cea290c3351be5143e287849e8a3311fc25b45178a2e059416688768a2f0b3c0b245138d56122c94a44878b0e17ea08ac487022a1262288c5a90b4a0e52242c485092d099e22981ac82d702042e78266824705ac091450d9d2e0c8473340cf819e00aa280c3a703c20ae487644eb82c20f1486b84eb1012050c85c44eb82c2435c77482fa89cb12d409f86750611135634d84170826164c2278821100613520e9c27b0afe1f1c81981d30d6e33fa271d1ff087a304a269c4fd0a92071c8e0435b8b3a08441ad44d1891218d407f44cf86e23f849074017802e2a72256c0171a3912ae00b8d0a8953005c32b44a7802e353a252c0172341120600b8b1688fb005c4a641bb802e06ea0a2c017028911d600b86ae88bb005c3f44175802e05d222bc0170c79114e00b916888a3005c3374117802e045a224c017227d10d600b9310884b005c52c40a3802e028a20ec0170c15106e00b91ac881b005c94743ff802e481a1fec0172315030e00b80c287f3005c8a343f3802e471208ec01702390fc600b904a87c7005c84743e1802e2ec21e5c01722d50f1e00b90908143005c05043c3802e21621e0c017216d0eee00b885e876f005c41c43ab802e41ca1d0c0170d450e7e00b8ff28263005c098402b802e00aa1cac0170aed0e4e00b83ed252e41848e143918c362cc21b5cd4d1a6a33f469382870c362b9210cca1704322f3c05243678a5e312462c8c4d18a6315c22787d086c72e6c54791b316d5020e464808286bb005c02d8c3f01bd0d6e00b90130b9a06ea1a1c2bb055a283219fc32d10461d9c63543398f361f9c237416382c6111a0fec1eb03f906fe2b081be82d30f140b4424f8afa093a19bc3a9207d0bce3908948825304a417941b98aea06e2178c741235d051e0b7814685d7160495142e18a5a1cf216fc7371721007e03a801e8087010c60d42d5808633d2169c0431a6d0b2e0218cb88593010c64e42b780863142149c04317d909e60218d3a8497010c690421d808634ba10dc0431a7d083e0218d10841b010c6994201802e0acc0b290c8801b149c00640d983ea03620fec72b156507c62ba88d2837f15a456f41bd8796430a0dcc6771fd106c61d58a9283130d8c7f640918e6602420b1c44b0a1a10e205ac57d0bb1009e278878e80471cc442d401582ca4a840b18023002a009c13681b1031206f433c8189016a08340dc88bb09ea24e20dcc027059205920c4c1b1004e06fc013816505920b2c43b40b5816a009c0b281890592248a0c4c1b1004e0594109824b1e1206e40c48f0a8373084c10780270362059412582871ca506262208188816b009c0b282c9042606c4013820f0422080405a81f10362009c10782130372298c72941b9856a059205ac21504260e7c0b580851176083405a893509e607f448a81c502ba0e843838699036205941f38211088215247968f091dd624e419f82b70e5606e2100c1b10312009a0d8c20d004e09b410a821307860f2c0d8821b117505de0218ce682db05b42849126804f05949508027043a05dc45d40278402009c0af821d1245009e100817b116e083413c8027041e084400a82d30f62215410e892312721a748fb872b03d613d436582d5120a2e54322831f122a0a4c4a042d586422412169c779040205ec45b820d04f20a3c1078213043a24e484b91f0852737245ac811e851f4a840b2427984a209de10e893d02ca0acc8ea42518e8646ba10ec2cd02c90806100820d82ca0b344a24201842a084c1cf816b0402083445d83bf116108361098201041e0f1446b82a911ae059416780a910ed08060b2820d04520802106c1fd02ca0b3448a42018422083c72282151daa07f4100835d063e3b74777869307090806108820f1c8a31e477341fd842a))))) (q (q (q (ReplayFast.packedGroup 6 0x18a40e04007816600141b3800700c632d4084c3150622347c8798c4880c7001c0028cef021a02cc1b38109007e13b40ed85310e3614bc10a8b75092e43cc7f58c8b0c6a31241aa838f049a0c8c2ce87c319ca0e547fe83970b5e326c2ce803b047200ac159806304a5001e00280b306ce13b4298852f000e32d45ba849721e609146244007800a33bc68b80b306ce00fc0ed871b05de0d4c05f8c4921e6218468f8c7d0d02160419e8006821b02cc0028367007e13b40ed871b01e203cc1a9849721e6312405fc24121ea31f2059c00506ce13b4298852f24c612640708c3719de305c65a83130522345a002c367007e13b40ed8531039a1c6c2978005186e0d4c059815b24c6006c05f810d182a32cc0a1831314560cf44308c7a821b02fc29884ed0a5e02cc93180e1093e001461b8367021a30240a180350f820a4419483250f9a30e4656876b0b22041c0c18bdc821b13b4059849f06ce042408683130622088c600410d817e14c4276852f0166498c0708367021a0a448178c008523050c0c2c035202d043605f853109da14bc059926301c2076c01f871b000a30dc1a983670b0a09043c990f5180902fe29884ed0a5e02cc93180e1007e076c24f871b000a30dc1a9836719fa32fc6108313021a060c0c28bf319d6164487a83ee8167001461b836709262f5431280b319fa32fc6a883150b0210043e488230c9a1b143608ceb1a9a2da41228c58816702cc0028bd50c4a15a438d803f0e1a124c34b8c3706ce042427680bf088611ec14886810b0210043e488230c960c541958c388523091463440bf800a1c6c01f870d09261a5c61b83671966343418a8b2a816700145ea856f0e3600fc38684930d2e076c61b835306ce14b405f80b3196634343408cf721ea14dc63d833d16c902ce0028c3709262f54312856f017e492c6ab841906ce154427387c90f9a208c1488c9319520c5434080b28aa32ff45ee83150d0216040e042918eba00145ea856f249613b4225800517aa15a438d803f0e1a124c34b836702120a4423dd0070be616b2148cc61048a314a05fd24b1aae33f46a88ca117e60bac3e6875d18c234d2002c367021200fc27681db0e3614bc2998499092e0014879847b18b2321c67e82110b3a09343e187cd20021e2c05f8291072a10e431a801924ad0a466ab8ca10422170c2198d4d04f631e41888cbf01e2014401d802a817f33f462c84ed092e12642ec8d270bc6322c31a8c75072a32842e283971a9a33ac14880be88f713b424c849706ce001401f90f308f6076c38d855106a6322c078859d04221c7c0ef8051007600ac11c825f058515462768499092e0d9c00290f321ea11ee01f81db0e360d546428c3118f63fac1268c6f0f861fac936400589da125c24c800508f61a9c305447b89da126424b824121e63162002c4ed092e12643e787c3000a33f4200824d09ce15f462c8bf321463532002c7cf0f861f543a7803f0e36076c11383551fd619242ff8cb3197a10042018551000a11ea324c7d50e9e49b4305c24121d50d9e01f81df03b607340ea8cd50c921984655866518e6182c1b38cd28c1700fc3328c730c92182c665849317aa33742b7858108021f0c3e687cf0eba33449168ccf1aae492c64a8c6117bd199601f866103b61c6c1a990f48cc31924305803f03aa077c0ed81cd19aa042427685310e3614bc10a8b7501e2125c6698feb0c6a128c1aa859d072a00fc0ea81df03b6073466a852d0a6214bc6688051007614dc0158bbb0866491a324c03f1999182e01f8ccd007e332c0ea81df03b6073466a8c0d0f821f0c3e784ed093230dc38d83530a6214bc93180210e3e1c34296853321ea334441f8c730a6e48b41628ccf1aae10fc64a8cdb0c460ad430d8b2286cf128c3538a0115ed088e27685310a5e43cc11141d398b20ca461041098b12182a05acb751a2900fe1b38693071a00fc1b3859d0a6214cc2c486932166426419d8051105244cc30b80b5042213b40ed81d50a5e05040ab805f24c62a0c070802109a21adc2f7916f107e0e5422191c30b5e355c0bd810909f6161420080ef184e074c60344fb99660c7460a410989f6042408686490eca341c2a8924e8c93042408687631a0632ca2dcc03b023d0d9e2768497007e127c2dc856901e61c7c0ef81cd02ae0d9c858463da52e00aa305c4ed0ac216e21b3c35d226502d605a8649016a0d9c276849f0b7218942b0906d18d2160420087c910461934362860b188102d631e80b5188d0d9e1b3863d188d19262768c47213a127a1b3c4ed06ce02d424f85b90ac241b4634860b186e30e418d8c408c1702d4305803f09da127c2dc856120da31a42c084010f92208c2b78625216619fc324923f0d6e318c2fd866b054e19ba305c4ed016a127c2bac5ab02ae0e3205ac367007e08442ce863d092618cc2c4869318020e5432f90b30f8216bc2f386b70c2e1f1c631903301690d9e2988533007e13b424b84990b3a18f42c4869321660d9c6ab81572162444c89944fb982a182c63c44cd982e0c7465a410d806a317c086403f8aea1a4c276803f0e36076c24c8c37024f0d5c1c2403f8aea1a4c31e871503aa124c33286a1007e049c21f84cd0cc233f42f185d9049a322c2ad87c90d6e1b942fc880d09f60e940bd90048cc318f42ba86930926199409386a1087e) (q (ReplayFast.packedGroup 6 0x2d3c3988bcf00be271c28e80d905d229ec0428b51010e0d9455b402d800e00bc00282e30e1a14b4298871b169e147428d8a7b16a6455440f87bf005a1a5c2d5864316a240bc0de8c7918a500b6017853106b20bec59e400799fa33bc0af8063028200cc0168d0d0b4200bc00384cb0ff620dc32585790b06456a003c141005a3434017800505c61a0466581570936305467b8473089e137c67980e3087607546838be70ed2001a0afc033005e14b42998b4880c700cc017852d0a662d2467b8cef00660014171844f19e6355c21d8c991a0e14c4296802f005a34342d0820b0af616dc5e783f70c9620d441d87610ffe102c2624033805a34342d0802f000a0b8c019867f0b56018c6778cf70a72057c0ed8463089e33cc6ab843b03aa32646838be7050215ec2db83de83b700bc2988533145e12fc5a3415f805e14b4299805f02be198c99e89c4806700bc0318cef19ee14e4019805f02be04340e6c02f0a6214cc5a3415f805a34342d08bd1005e001417185310a4614bc2318465089e33cc6ab843b03aa32646838be704160a042bd85b70bba2094416882b1ffa1f3c3b0875b104621342ca840f08160234326815f09aa27ba019ccf7000a0b8c38f870d0a5a14c40198463089e288c8bf8cf2806714c4299856c805b33f40168be703aa33cc00282e3091e33ec01785310a6633bc2518b47089e33da016c00505c6123c67d802f0a62125467e8c15005a07343498cef1996128c01941cd805a33f4017924d014900ce0a18a30805b0014171848f19f6125460a80e5005a09041fd802f03b607340a0815b021648643b18c470fd6081c3a3804519fa0014171848f19f633bc93680490065090603580690cb5088e01789570f9a1e2c142871683ab001421e82e2838300dc22784090f9a1f143c587e30e2e311416d846e834f15842d6411f800a0b8c62b84911801043625e80a4807f160401f41098bce188a017d02f005d02fe61b8c9280c70fd41fb8cee806732cc5978c7a805f0704086803300c600bc2dd8c01045a305c60280490b2e305401b92d323d900be05f8033005e018c084800505c6069c01d8157023e48bc0708cc7187232f465986270b0649ba0e0c0bf005e018c084800505c607040d3803b02ae48bc2ff8cbe83830434610803303821752086c033020202fc24d403380c600bc00282e30dce156c0848033243230e2019c00505c600bc37381d500661254031848f02121a4c2c4855b0cbe32d465e8cbf09f6499c31284a30b0a48c2017d02f005e043462c402f848200bc00282e300c640bc111925d0ab61b8c05f825300660cbc6748ce519c21a9c2c2853c84a7315c6248c63188e1a9c2be80350a790906031902f04464974116925b1861088e01781d5800a0b8c24a8063205e02fc0848c011842305c60f8c09182a00dc2c284090f861f3c353822d18090436017800505c61254675832f184100be017902f18d235440848cc7021a018c68680371a3e47b43e187cf0d4e08b4648402f83aa33ac0ea8109195a40bc620833518220434031800505c600ec0ab922f19ca06945f08ce1005e47b43e187cf0d4e08b463b41d5a05e0cc462383331802042461c806304461f0c3e781d5186208b62ce83472131088e2c081091872018c00282e30076055c91781a525462f5a0ead02f066231642b1810da05e02fc62b8d4b066233a205fc00505c611cc24784910ba902ce61b8cc680c7018c0598cdd017e33241988333187a427460640bf821a018c05f8cdb205e30f40ea8c9504de001417180b319ba0cd460681a707ba0ab4665843d006e33441c88cce817f018c0ea8c95000a0b8c0598cdd205e30f419a8c0d034e1ba421d80bf07b2333c6658bdf071e098a0eac063016633748178c3d066a30340848cab072e41fc2b4871b03b646a41aa800505c6069c078871f07aa00ec02883fd22650436002851b05c502ce03181091956001417185890166146c93040b380c614bc298810919562dd466980b3181a07540ef81db039a335400282e30a6619fc6658035205e30f466684a323da1f243fe902d098a040c2d58cd10a3a49fa084c10d205e0c7408082ef000a0b8c2dd848f0bae315c623810917ae3124936874f0f92139a0e9c985130612f44c44109800a0b8c6238035091e315c316844118c615f420487c30fd60424272410d85de0014171810d205e16ec600848f1842307c60a80370b0a0bbc0e984cc821b00141718495021a088c248909d18ae31641168bd7188e160401881d3189108e60079198845b427405f8c630af60014171849118ae311c6248bd324d9088e84e8c68821b0014171849509220bbc18f810d0bf9074e378926c821b001417184951a1a16146a8822d0f861fac9368d1e817f001422082e280c740bc03140418b160102031c0bf03a6018c059800505c6018c247810d02120ca460f81c18946305a086c36d06e60d640ed8531039a02fc0ad8a3e817f02cc031c0bf06b20db41ba871b0e1a0014171869700c612442988b8d048a042662b84a3189102fe05f8c69065a300205fc329065630b2059c005092a0b8a031cd510656316201fc32121a1001e8178c46800b02cc01f84ed03b614c438d852f000e00145ba84971fd601441aa4005800a33bc68b80b306ce00fc0ed871b06a632d408480bf189243cc68f86810b02) (ReplayFast.packedGroup 6 0x15c2148c00506b50a06002857284f700141c94263800a296a129c0051a8909060028e00845700147c54223800a414a00bc005002d086600284aa827b001409e420b800a1bea08bc005022d081e00292dc80e3001403841e1800a18ea0efc0050c5d076e00292d483ab001499d41cd800a409a0e0c005253506f60028638834b00148ec415f800a0fc207bc00501ed04b600283c6823f00148ae410b800a4022076c0050d490396002885c81b3001483840bf800a0eaa05ac005202502ce0029022811700148184087800a03b2035c0050e4501a600281e080c707ec20d402f83f24a4c0ad402d859a0b3c4ed400d88a21a5a005c005031e4b12003c5690c6e44cc1ab4005800a0b8c003802d001600340428031005e018c2e9902f18023124248824f20ee313433a87c31aae00cc7fe8ba31869018e0178063005e002c0068007005a00c400282e3087640bc6248c59023e313420184a300d6113c3e187cf200210442a9834080c740bc631402f800e088c006c00d000a0b8c0ea806300d212440038037007200bc38f91ed0f861e5c0438d15047e31f4108805121ea00cc19d88e9011632d2043c063000e00dc8f687c30f2e1f3c00282e303aa01a424880871a4a02cc63f86a71a4d02ce00282e3092207546928039005e1c7c108805121ea00cc19d88e9196e022e078863c810f018c003803723da1f0c3e7802f18f20014171802d245a021c22082871919021e016800700c600dc8f6844f0f8a1f8c0178c7904da0754034871f03be00cc161800505c6069401c802d000e00bc80280d5188a11ba034c0070b0a002c016802f1832070460b40638016001c031857d0b0201a460090a3184d01a603490a3247901a600282e30882318a031c1d50072002c0168007005e1c7c03190f500660cec0348c49189a300408f8401089e1f0c3cb900111d2420c61c8c3501e201d422b406980661c7c0ef90670585018e0348063205e3122034d02f1861018e0ea902f005a001c6268401209a48b2006c00d205e2f5a006c02d000e00bc00282e30b0a00345fb843b17d607045f4400d800e00bc2e98c7904f606f45ed400b800e00bc00282e3001a355c21d81d5001631e4652925f17ed002e8178007001600d400684030f863ff40ea800505c610ec6ab8473186a19d46318bd71f9a0acc019400d801a018c6968d1f00d23542031c007001600d401784030f861f343e787eb0ed6018c6938d0f244a1a9c9368ccf18fe08b465b4063805e001c01a800b01ca100c3e6876b021605043c58063244a01a466686932432312438b826d043101a6003800b006a100c3e187eb20021f3c01684a3089e02d42724063800e002c01a84030f861e5c3e78589005a00bc0ef8d17245a321c10890f50b3a00cc19d88e9197e18d490c84ad06d63162005c00d000e00d4016802f000a0b8c031857d20ee1f0c3e79001017e01a42478d151a4a113c91685b5016a0d04642808b001643d465e8347010e1e4c6694069817e001c01a806320ee1f0c0068d2d1a9601a405940bf800e00d4016806320ee1f343ae800d0832075405f8ca918c22ff205fc1d51aae001c01a802d00c641dc3e6875d000a0b8c2478c9f18c22fc2031c00d000a0b8c05f815f00c6123c21d8d46817f003400380bf1a9630dc66380690f861f02034c0e3005a003468f844f005e1f3c3cb9001245a02d4648806905ed02fe016800505c6123c68a844f01b21f0c3e79001016a02fc0458cbc816b155c2aa81da8117038c68a802d005e1f3c3cb922d05ee3214034c33b21e9018e00282e302be123c692400d98aa01a40038581006a10243e287e30f9a1e2c3e190010f9e00b4017800505c602fc006864f196a10ec2c38657016a1874916808b18de084c2e2859d072a1894751867f2166018c30b8c3908de0b6c38b400d800e160401a84090f92208c3e6876b0f861e5c017852d0a6214bc314803f01c604b493a842705f23a8c32683e50bc20794393800d10b6323c0fe8bba817f1f3c016800505c614c429782ef16ea193c68a843b0cae48b46428051165e334c122902f18ad01a60038581006a10243e190010a6214bc03481cd017e082c2db8207016a07545bc40b5805a14c429786572106187422780b4840f001c2c0803508121f2441187c30f2e1f341fa802f0c5200fc07192751d4619343b083e50e4e08ac0068c8f10a102fe03480070b0200d420487c910461f343b587c30f2e00bc00280bf0c5200fc071842705f219340f2919083b70d040048414817f07340038581006a10242e987cd0f16001c01780bf050e1c5a05fc0bf1aae111c8338646839b001c2c0803508121f2441187cd0ed61f0c3f5802f01ca189c80f917b21ba0cfc2728ea303ca1afc42d4069800e160401a84090f9a1e2c5828069010a174c05f81bd9aae111a05fd02f1869022e05f8c9e80d3001c2c0803508121f1c81987cd0eba01a4820828105d2022a0afc00505c6356c21d8d2c81b31f040034087800a0b8c6a8848f1a85018e2c5847a805b34d4689802d094634c4689802d000e00bc00282e3091e124461b8d4119763074314803f09823a8a016c1cd005a1c7c0ef8d2300c6355c161803280c7001c0e6802d000a0b8c6918c81087607543a88d3d17de1f3c3e1840480670144882402d88321164016802f000a0b8c2968531014a))) (q (q (ReplayFast.packedGroup 6 0x541368e6122362a8c2ab42758a02373a0c0c049007203a411e801504da3a340c08e9504ea394c03a82890c12188c22b87090e86038400d8e8723a61db42be83392182470c030817b02820fe417d43399d2201d401c860908ae0fb400a82b921ea05fc1cf80dd00be46542b58d090b410a2602480e903023a5413a8e5300ea00e411e801504da0a24137c845018a037402b9145058a00ac0b7871304dd0bee0778dc88513012407481811d2a09d472980751d1a186c01c823d07da0054136805105720aec01590f502fe474c7448e91027e0e7c06e919501ee342474785a124e10a0603a85cf212a138c21c418181d23a34024823d07da005413685871d1210fc74585a103fe39140c0860902be2a8c8898341175d057e94b805107da00540bf81d102bd07fe91687d30fca0b6c16e846e8303161c0248039047a0054136859d05f6014487a833925620314551911b095a17ec04b85bb0371057e0e48590809303a495a8587050208f406280df03fe4a040c085c507da005413691d321be01241448d791aea057c30490c121ea0d0409f90950b2a15aa0afc587018a171400a85fb05060b146fb870b0e26184425492d08093474c2c380c50b8a0fb400a8e8d1d0e012430490c121ea0d0409f90950b4215aa024ce890b0e171400a85fb0d6e0a0c72282c51bee01242cb861107c619fc254815f0c4a3a5c3ea858118850a0e1f682bb0b3a167c859428181d24ad42c381810b8a08f41f6801504da0a0c30486210b460a1c1a0839521320ae40288269037a19dc008828122760182141c0e905060a246be8d79256a161c0c085c504da17ec28a82dd01d24ad42c381810b8a09b42fd828305124b0429b851b1afd0d9e236846e850703a495a81810b8a09b411e8283108a0a1e2c380150c12402c31085e1266d057e744841502be1682141c0e9256a06042e28587002a16741ca80e91ae63a3406b823d23a6060495a826d02be168416c89d882bf020499490950876238a074c283050e03a40af8ac884df10941d1415f847a15e4143828304de03a478582851b523e142c282bb018a01d41f6803900a2037422b815f01ee38847d3824506ce3d522bcc287050609bc0748f0b050a36a411e826d159201d400a82b9057605fe01c8051238601840fc827a81d308f400a817f0b8a176430480e9175e161c3108579201617860e8811f0b460e522bcc587175e18242e283ed002a0d022b8cf57066a381219cc2b900ea2ebc1f6801500720144015816f074603d412980dd0162088c03040e9850a0a0c2bc823d0bb218240bf85c5050a0a0c1f680150b0e18842ce839503be06f47f8860907da0a1414186210b0e171400a859d072a07846d381bd1b2603a40ef8dab1b4a185c13682db21ea0d0419d90950ae20ce493a45d9847a2114062801504da176466f82c50e161c4c0a683b507c6194496845d982fe171411e83ed002a09b415d85870b3a17ec2cf85ac8baf0c0c1ca440388063e8a2eac075175e0aec06283ed002a00e406e835d02de094c1cf80f525ee1aa499245bb876a1a4c377459f88a202fa29ec6db03bd05fe141817f047a0fb4136853d0c12444c87c9019252e07440e480530b2300548e182e307f2317229ec587050605fc11e801504da2114551911b0a7a2a922abc14d0a7b0ed498d859f09521bba22ccb230986289a11ec23d0aae14f402f828b0b224b8497c80db0b5643f496f92ff09863b1c22c8eba8aaf08f429e85570b2111668e7823d25c241ec21f84590b4209c472b844f1cb116869648e8a8303060413882891add164611e826d25c224b422c859104e20a246b78d791aea05ac2cac44f1aed164611e826d1d1a35cc7448273089e394c0b58e8a8b0705640a880708aab01e4140423d847a0a1c137828304da00cc4cd8555239e2b2211ec283050a09b40bf82871b5208f42bcc23f1b0515ce342840c847b167400a91cd0b8a161c00c807d04ca0e5411e86ad074515c66d18da1089e36922b6c32d1d2d158e0de83948aaf4b842d592df01ba017c2a592f90aa23a422aad2e10b564b7c06e805f0a964be4783855189864bfa29ec26d133514e622980688a6703c4015442982c21a6c21445318152029c928447588ea0fea297c517016214b6098903c83bb072c0ee80de8a471c2438c86228a1b12041ca450186520cb475f44fba05e0f6490d44e7939e0b945a244df859e0b9457d44d593720b344ef44cd855a0e6c15844cb847e3b92262c097005512ae30a81bc88f71c743878696801b06ec006407b80fe01ec0e6445985b20b1c58741098c06042221bce81047e3b8a213cebb1fb20c7c7a0441b9cfa08fc770440fa29a10dc3ab440b848609147244403866a386a1fdc5cb08710fde16782e516210fc66aa8335063a3d2a188c3f106520c446fd43f19c160c7478e43e181ee00aa0b9c17302de00aa09bc13701fd0f7e1f5813300d10f1e1c08d04876f2d842868dc8875711743b64393a14a1714223438f80aa014c034436b81fa18fc3ce410b809e015c026810a86cf3a541b3831d045a3cba1b3c03508121f0c3cb90f506760d1c4748f2e86cb1614932435b86424aca1a0c59d21ea18841f083950cee01aa068c0d120f50cfe261873122ae403c752433d80fa01a217dc587076e4c7a17cc5f322150016002850085ef00148be42e3800a) (ReplayFast.packedGroup 6 0x16ac059930d200e007c14383f1230203a2059c0b3050a13a405390f9039216ac1a080e5003e09cc2a584c30bf90a162d583410166168c05383ed0326187c3108587003e145c2e2839503be13a41c680e50326007c1438377050a19142f785d885170bec1eb40e58326187c310801f0a2e0124136899b07da4a5c92c80e505160b1c2d1803900b24b6c015857705b306f423640e584da064c00f861f01c9064e0c9801f10890b1e0eb834b0589064e2d58192850f0b6c16c89c28327007c136899b09d2064c28b82c71b7e4c3407483d50c12402c064805d050e1db2163c2c7003e09b44cd860907da064c02485a30b4e11441a5845d0c3a2cbc01c93050c464b6c39d800507ad117630481f90cc5114630492970a2e40648cf91c30352067216ec01f05b62702163c4e904da012400f819313360b1c6df82dd261a03a41eac13f21e90d0600f826d05b628ea16ec26d0092007c0c984e913360b1c6df8517201607240eb80c9019a056c23e9181261a03a2163c609252e4964145c0390a5d0a1e38486228327007c13692b10b5613a40c98dbf050e0e34467428789d2029c136801f25621824059819306be050c8e390af0515064e0c9826d003e0a0e2d592b084cb46ec805419da52e02ac22184a50b9e10e428990a4832709b41da801f01cb012405383ed252e067431740b385b6007c16c8980814f09b400f899a813f13fc8724093884a0d5a011c5d10729007e024826d003e008c16380930b0e029c80392e107da031455184510bf6440c36f86e50dae0704256805f11c2037c34b84bb03f60e0c04f83d505fe09cc1438356814f161c8598df68127008c00f826d0126401c88f805f11c236fc995809e8127017c011826d076a007c8038dbf0126031416292810b3a18b484c4093a5c2008e00f804904da008c1f680c52116430430480930b0e2a8c06f834101ca07ec1ed409380461824062801f009209b431180df0e7607ec1ee40238b56017c00f809304da161c11090fd004609cc97c855125bd008e00f88e103ba161c024826d0426099431d85c50166078c212845d25f24b7c97f835f00461992049c5ab00be09b41da801f11c2188c80380330e120e341aa835f119d007e02f826d003e161c14185e3154601242fd80a701261b943748646803f012405385e3012617541c686932626007a04fc2d905ba291200fc3ed2236007c06c4093a11603141f681fb0126064c04f8069073e0e0a32dc6b10d5a1442324c5870455178e14192e08b77070482c4349944a2c7459242fb8b76022c1a483a68507029c0a6c5ab0719029e02f80a7029a161c32d826d051e0124141911b22260f8c1ea8cd922721104372931d093d0a0e32d814d1546161c136828f00920bec2fd82830c9237da17dc04904da48e40a6c6610cb609b414780490072037402b85e322361c64385814d076a0f8c17d86968bc70314147801f00ea00ac335859d0476082c2f187e1250919ae062828f058a37dc385814d0c22183400646618cb609b402486610e99199616c8a728cb74b842d592e1014e09b4024923904da0ed432d92e08cc7188c330c73b07b9196e02486230e763a4a32bc1df03c2126a327c08b07ad19262e291510ce2114436f86968c8f127c24b80f3263918f638c870b0d2d168602380f681170fa4035808b0b4118ee8e6828118da0304034463989ea2a32115c22b0bf509962e682648c6f1acc978462f80724b6c171462d827e2dea163c2c702c90e760818d8e84cb0e74132442d885a400a313c51b0895187600792db071d14de36c853681cb1cec30a86d701c9185630482b302ca0fb4305c5e50e7617ac36b85ff884a01aa2fec2d905b6277a029c0530475178e11982b302ca0fb41cb825f07360e7c002417f803205fa2f0ce851cca0c846e345d985b20b6c4f245d5809209b41ee4139836a04e22e0c1f523ca2e1c25f8a408b2f165c5cd45bb8b821686356839482ff003c0bf43f19aaa0fc498b8ec88b2f292425f8b8e8b2b36141ee459189ae34222bccd090a16112a2abc51b092d14de370806a89c7146c85644a98736064c1ed41a983522cda236c1e101fd109633d867707291056159816507da097c1cd813100d1074e4f881d28673172c03542fb8ca20f72146c65d07290a2e4738d5d051a3752144cba705810a166cf82851d0909ce3eb8d7d04e6397a143c2b302ca0fb42e282bb04790a061cd807d244509c603c80d282d705ac22341ab83f206aa024c4e9009109be28e81ae84a71414684423d8b3e17ea0ffc227103a06f41a7822b0729060611d8453073e01a20bfc01b08ad057e0e881c9035d03a616d826d14760b644dd4049809203a411e801504da00e40c08271051609bc304929708ae006c0af90192182402c80281d1039205fc75e8e4d1d5e01840ff83f91d6e10f40d7417f8bce0a1a0afc609252e00e422b83ed002a057c062911301ba017c4b280f723a60a040bf8ebd0c463abc75b8709089e3b1c3b6856a82ff182494b803908ae0fb400a8253073e43d20afc609252e00540af8e61057205fa0afc60902bd09be0248039047a00541368289259a09ba0ffc44f03fd0a260c0828b009200e4074823d07da00541368051108a031406e91d3051201d42ea802b1d7a3abc07b82811d6e113c16e82d917050a2611e884503020a2c138804901d2)) (q (ReplayFast.packedGroup 6 0xb6c0e6807300ea01dc04c8c8900460f642b781bf074d073604280470282145c098802b03be14b40e280e102aa00cc1368517039e03fc244839521de2eac1ec8fe708e2073411441cf836a498424d40238092145c01141cd98f215f42038dc681a7039c019818d00b201742d5852300920ab415881cd02b205441c2851707d60d5c2aa839715da1144866845b01a507360c680590092145c0e68119055a175412d83f2839b0634156805900ba169c2d180490a2e0734728852c839b0ab42ea84cd0bae2eac12d8395026200ac24480fe80fb01e403e81cc81cf148c0c6805900ba169c2d185ab0092145c30483fd039e039c2408395070a0c0413240e7831a148c0e7815902ae182402c805d07fa04bc01080d1234e05042d385a30b56012428b90f503b202bc19d8347260a0d241f6826d0a464c1402485170c2e096412a82b905360e5410380f7232a1894320883315060cfc073835f07163a2c74a8ae31b910e2e01b824d0f861fac25a8b311f1e3e9c1c58e20896b3e1c7c98e190717128c272435f86be3a1a073c1a301ce29da1afcf7d1efe38547bd8f251f02113c18e84a3168d0cfe19f835f1ba639c47488319195d0d7e2c2824d18f21f1c94690331f5a41147ca433f9f6e3efc7c1833f1f790d262e282aa867f068c17ec44f259d07661f682ad04aa0ae40c085d4839f182402c805d07fa04bc2d385a30092145c00b81cf21ea402c0e9c11305b5073e010839f03720bf41ca83d916ed063612885fb006618542d5838b06be10dc0248517031a00e4291806100321db48eb81d30ad6052417282cf08ca2c520c6c6150bf60ab40e78743104e40343118603088e02040c641cf806616ac1c5835f086e01240e781d305ca0b3c583834914420cfc58c41cf8a46012425d84b5039e071c0eb81d905ee41ec00884471a02112a30ac5fb0b560e3430a448d8936127c284848c8c2b0fac01985a70b46148c024835106aa073c0e382e305ee0ab42eb89cd0bfb15bc1c945fb80921824068817f00c200e415882ad04aa0964008816307b102ce05992088bd7132c74242dd85ba111a2f1c44708721746282844a873b07941ce43c5a5ae11421dec3bd0ba20efc1e28a7c8bb70c343f888e88bb32c843958ba0873f0d4c98a839e899b0ac426683d8818700ac06180828baf0ab41cb82b08bab40bc5ad45d1967e0f2454743bd95422e6c1de8b5688934c5422445c5828e0f6227fc3cf20221b1a1f7d0350bb5097600a825d07490be607c806880930be40548048875f0fbc40e42f9809213fc49682f9088e40bc129c25305590eb61d782cd078a0eb458643af859a29c41d78a7483df2cfc5198b57166a07bc1d785bd8e5a2f2a2a8d28d1c3e3a4418e8f2a8a831c9c32286828a5f19741e0425d84ba175c1d140bd817a2cca0d8c1b116dd008e1e080228a2701240548f1689ff17cc02442d983ba232416c44ad8772106a22ec3eb0e76029c31143b98a264abc56d41fd877207f220dc4ff157106f61f586210bce15dc21281bd06ad012602f8048881701f40ef43ef847e30ea114ce79047e3b7a0a4c40b083501260518541009102ee2d3839480930124051c01f0291022e84a8ad12149012611485ab0176012401989e9260a148c062911304220fac02d808b01ba028c1ae806901f24bca045c8c9088e42541ee845c809308a401991130b3a08442d580bb0b0e188455181ff084a022c5d788e100910ed67488c791f0508a680385ab0176007c87e813f142e0fbc1c6843680930e34024418987de10da05dd0fd003e02ec2d58a1515822b6419f8ad4817716ac05d873b076a2cea05dd0fd017643d486040bb845206242d58551003e0b345578aad01762972114c1890b56007c50b84ad059a08a455644ada116031486092790b4e168c25692f70a4612ea0c4c5ab0aa2007c29781888453130c5084189803e28645778ac30312089c11490c11551154614780628a5f29a45784513877e0ef45364501a43e410227fcab5157e46c452f44e98afa137695485dc88e33d8c63c8e8286f3284c56c837914390bee22982fa88df2b14237410d9572043455b446f96060f02236c2ff070511761d1825f079511461f5839f005601a407c835687b703ac1ed836d06ea291a1edc0a506fe0dec51643698c12472a1b3c3e900d1055651b81548697021c07b849a868311c495142fb82e60f6a16ec43909ba112a14cc07f02ea10e2145cfe520ed0a1e227846f0532420a142d22d089e0d9a13ace611c9a3abc75b806f8b7a01bc227921d2459077e098802b010e056a0c9c6291d7d0556052837b06d103a639d86ec814f17942f583a10bfd01261a980a70e121c645ae401f803e012442240b384ea14041958e38814f10941a940498326187c3108587003e145c024826d014e02cc2d585a302aa03a487c901903a2075c06688610c2a07fc1a9871124a9055630f82c7071a0e140aa91c70c2a045c1ee40e98326188405383ed0c3e007c28b85870b4617141ca81df037a09b402485ab01662da4142930d01ca4ce48dc8a5101d20a1c16e932c81cb109489d40b3814e064c30f86210b0e007c28b804904da02cc2d180e521f240640e880cd10c2185414582db83ae07240ad427387da01740ac8201040d03960c98621014e0fb430f801f0a2e161c2d185c5072a07840ef81bd04da) (ReplayFast.packedGroup 6 0x7c90d8021060a3f9c03b408380b6015c04180c3227213ea062c68f01a20e0a05cc02304ee161c817818900a20bb4019859d018a0e5406f805b03f602e405192bf0552030c89c81d38bf20f6205cc0b9031200cc06280df03f6078c2c380230b3a016c1768277072a43d402885d3205e2384119932b03ba446c148859f047a092414e825704aa0b6422281b9020248bc276835901b21a6459381ef084e097c0f8861903a60b7a0f8ca7f0ee22e0a05cc1890b0e008c2ce805b05da09dc1ca805111c208cc99581bb01724afc31e8083165e07c205cc033018a037c0fd81e30b0e008c2ce805b05da09dc1ca90f500a2174c59381dd2236167c11e824904ae095416c844503720404276835901b21a6405c825f03dd02e652280b905bf0ef41b140b9817228f425f8b7c84bf0b9c544825f05be283a0f7c38703de0b9c39b8a0e85f74c6c12b802b0ca60bea068c587011e0d5c34a80d10ac50bee0ef81f085b3238488d83fd04ae0b6434a81b8850b03cc2dc425d827e214a119c2330b1e111a119c023031208cc12e8447210a166c470838d086e0d5440c425d834e15944708447210a10348538bc10fe508ce01190b30b0e111a0efc0f121fd06268d28517004606242d28447256217a40dd8189205e111c0118233256217e422282fd0ba6073441e8bc708be077c09f932b0706075c31e82c48467111417e84470ba640bc0c485a5039a145c011803307aa117c5e392b10bf217a40dd81df850a012c276833725160fc424d85050a3a11cc0ef80e705d20b9c25f89da83bf282c02581fd046609742cb4189a05e073428b8023034e111c2228587210a103417e82fb2166166c22d85f905fe04fc25d838903ae076c59481df03110bfe0d391bf192d0bf60e6851d0b710bee28d83b285db159c551913285c30fac2ff41cf84b2073a16bc5670abe17f2143c0a308ae0b5a142d19d192d0a063a490b3086d027e22592810182027a073c2e901cd09ee22385910895069e2b481a684eb141424284a684df20f41f182698116073422b883c84bf2e5c2de8bcc81cf0b9c4ef407780ee31e40738a87075a02e496740e79d1a39147458e8901ce0a1212ec9e117062e5c23285c084670b9450384eb13f108be2d284a6840f3f2463c8ec483fb2a644cb8465153d077e0ef82d105d226cc4dc89ad0ebe25f20efcca3059e11620edc3e3058907668e383fc83a744042318b85151607f45b341cf84660e520e6c0132135042e00c810a838b007c1c840838182020a08bc1f9022d06fe14d84a88357187c2b940078c7e001a08ac509022906a62af8480833b04841dd4195803e0bb20c6cb39075d05be0a3857682d70a7414041478a26145a090d08b0a2d04361908a7881cf0b9c47640d18b7e076a011c0490b46008c30f862101a2145c2bb899b07da05fc030803b0cad03462f980228193067c0ca82e280eb0cbc1988e128047008c2d580750e760482045c01120dd01d603a802301cd01d6045807500b2017401185a70b46012428b860901a24a5c59b813103f20fe4229801704de18240248517166e07e413d93050352051c15c819c8117008c0738023200e05ac00f852300ea469c02e930d0b4616ac30b80d1011643e480c81d101920f0c87a816f06b2055c1a381ab026e111c22584d7091e10e42d7818d021a1b441dc84e91f6106361f8841a82df0b6c078913a81170fb4011805900ba169c2d193050092145c04585550056111c84a90a502de0c0c1d1408b8c12008c02c805d0b4e168c98280490a2e022c80581d30949022e1f6851721ea0ae40c681c50116111a0c6c40b07bd05ae03a805900ba008c024851705f616520a3d01921ea0d1c94e40758046012403a803900c201340288127a016266a03ac02300ea039e024899a80eb01d4011900701ce007c2d58523260a0b8480c90f921ea074409f83a5142e0de41c68f531d023d845668c7880eb008c0b5802301ce007c2d385a30b56148c982804905c218243a680d102fe018400880750ade09a4093846d05ba0e8a093d00706f2051c87a900b086e075c093414786f204fc17f8a171fde12b47a940758a2e01d2073c0230092039c4cd41278976285a073c02301ce169c2d59305009240641eb83dd253a42c487a814724c20bfc09f848c81cf008c0b5802301a20f5c1ee826104be058a069c02b02de0972011c0490a2e008c2d38593265e0f02011d02f004502662db84e880eb0e4c1ca406f8bc615bc64b4023831a017402c80e70066034c042807502ae05640a8804700e2012428b802b0a46050413685a70b5601bc24d8cff0cbe13440b79171004501be07e8126804703842d385a30b564c1430b80230cbe498454184d1087a074483d806f013206fc0e782751d7906fe2c2824d006e08fc3e39033037e2cc491b8ed0837f37841b28ed8813306fc11f8ddd063a3b5a037c09918f207340e7806f1d79073e2be8fff09b901be75b8eaf00de39820e6ce4d1b6e370204cc099037f3a6c7238e991d3a01bc72a4099847e3bcc77a8ef11d9e0a1c22782cf15f9008e24f849b087a12240114077813208fc7438e9b1d3201dc74e40999dce3bcc77a8ef100ef0eb417e4075831a034c03a8153029e01dc04c8c89045e01c203bc0590092145c1f9407581ce00cc291818d226a16ac069805900ba169c2d193050092)))) (q (q (ReplayFast.packedGroup 6 0xc646e740bd817a29dc0d181b08457118c23489d8817b068c05e8a76836b3fac0da8498819f119c5c040cb8196033a10fc463132508662a383848417070484242058bee17a4282813f084a2dd41ab41fb893606d402b40b983fa26542338a96812f02e41844095812a025c75f83331b9d07c657d8b1906ee28820f1c019244507764f284f51321074e0e9832d062a37d20e9ce2306263cc20e6c4252269072e96c85de80f301e419e41c780264b0a0d2c3c10c45067e1988f648333028c311419386360ccc6f9418d815e4bea0c4c655051905e630481d882c7012428b81cf21f104f62be83ef081103de00d80f6827704d409f90a7047504b60e08394824f16745bf410b8936127c2828b7481ef00640bc838e8113022426440f5827608da06fc5890b59037628885c90b9a02d206dc3311ea10346177902a819315c473b40c781ea0c2a060c31d1e4900a601480d1063a0cd477d40a19e520c7470d4097866235b204ac4031d19023e8088056810f058c0438a0308ce2ed2043c46308d227b2037c1931cd9016e7e1831f1e69015e19b83b6809f15e4223404d8db61b4c170404788ca2b3a011c1a1032e01a2005c00b00b6021401c901d008d002e02d806f001602a428b400b80de016c005802301ba036c04380568047002c02d803903120182005c05b00de02a40058095039a016c01c806100a2013c349808f16da40bc026858900de008c5e3883d04de012c15f80a10ca20dcc14d8d69015e031a04ac05b0072002c2c4806f012a008c3f081a70756025c32f8515015e081204bc05b0046069c01c81cd0b1201bc17b865f0bf2146c0608ae10931002e02d80390016037403080df00b6002c06e8097093e067c17882048017016c03780a900b607c401c82f70016016c01c806100a20bdc0e6806f012a008c24f849b019213640bc883d0143016c01c825521c5025e02d8039012e037403080a101bf066411c40a180b6025c06e849f033e143c102409780b601bc04a803903e2025c043800b0259025e02d81f10046069c037809500720d2c02b8c970eda1c641344095812a022a02bc057014101be03785a500b6025c0e381cb01ba4cac28b808b039a470c09380c924c6127c5db81ba812f01bc02d821f01be1a4c0c68097002a14c428b409780de169406f81bb0d221a4c32c868d0b52016c011803903e208ac0e980f700ae025c015820b21ea063a07bc08b2386032422140df80de008c07b813d01bd03de1f5838308f5037e02d80df01b6015c01c81dc81bf01bc07b805b0072145c04580612386013c026851d034a127c24b90110216037c23d40f780b600e4108921100a200cc0f88061069600ac1ae8073057a18f2037c05b00de03740f1406f804603dc03741f183a2036c17140f787da2aaa037c05b03e2036c02b80230aca069c01c80970056021c07b834b00de12620f8c05b03c7008c01c808b039a0a1a0eec34b098904f600f813c831f012455580a317810626093823882c7281c5e68465177104f60b282d111c903d607a82f8824f00e40c7819905ed03e609392b081bf0e0c34783c481a3393c73140c7978e2a1c53b83c91529020e1568083056102e607c80f506ce0c1a04fc5c70b9603643f04077847e3bd2031c0b905ce0b4457d400d8b4a003202dc13d11c2018c0638a5700b601dc011912304ee474c5d4870b0b8e183c817809f0b52003204fc3db0fe60a02031c13d00ee008c817809f00c6037c03183db0b4a40bc011805b02c601da031c3db0b4a008c13b80770b86018a04fd02f027a01dc01180d1013e037e2e385cf055a037a04fc02300ee04f481780d1013e169402d8163889609dc2e881bb0312342431e80de813f40bc09e805b00461f84140809f027a23840118163003e1fcc50b91610bc5058e12e84b71bee09ec15640d1a05e008c13b813d00b601dc2e181630b4a018e21d81bb004609dc24f806301a1058e2c388e1210a42cc96590a7178210dc3f9843b097104f601181dd205e022c03b8023107a4ac409e844b055a173c684825502c6142c2ea413d804620f403b8587087604f42a185450e161d040e490b3058904f601192b10bf201dc04593290b86145c09e81e321b504f601192b10bf2145c09e85a504e904f62c38023107a145c03b81a7210a1d14137859b027a00ec26d41e38b4a06ea0eed1d31079074e2e38338831310ec12940d58a0a46f2060d263192e01be28d90ee80b70e341c1867300ee008c2d4827700de238402b805b03e2016c02b88e1119216943498695205e19cc1f581dd018210cc04082190a22078c019834722361c4c0518343074e074c154406f870604fc1c686930d2a022c0e6883d23a603542178511031201ba0f8cba923a619f420e8033005607be180835683c70fac55284ab06ad07762d285a90ce600ac06a8475085e14442458d1a831322b42dc406f961601ba06fd11b155503561fd929103a903461428496818b2d2c99e89c508c62722061ce7d016631e47ae40b996820b34580407780ee19e40c4408384aa0f6203bc4470172008c13b858703122c9c119805700b601dc05181ab081a2a942fc82fa80ef08cc2d2818900b6015c01188e1017209dc2c385d3205e2c9c0ee80d5178245d455580c5011e08bc22285f90a3a194c50580831fee14ec03b825b01a501de22284ed1556) (q (ReplayFast.packedGroup 6 0x167415c800b003e09145d68c791c2608b40ac805700d205ac4028e42814f38ac10b822b003e002c122823f1c26378c0ac8151045a00cc87a826318f2015c0538e2b006e161471c84090f8e40cc11f8de3003e390c30d9237246a177c6f885af0d6e0ae41ef81bf05b9026e077828880a7075c1a980528057026c0154139903a089c1f6818e823f1c8438587190c3e1922011c1f900be145c02e805902a2008c133407383f2017c28b81af036601cc0b380390c09045e09c8b548213039c4ff40f98092029c07c85a30092188430f85870a2e042207cc5ef0b46012402686210c3e145c0d5800b21ea179c0b7805901f2266c0e882db022e069c99b8ff7023d04260058109039903be43081e3024d022e0458edb205e08fc73a408b801616745d6803305663ce4028808b1b2a08448178e75198a0914791822102b23d3420287c31ffa3f3477d82b900d23cec02e8f4323a605d41278d091e7d022e00f8211205e39d4662824100a208ac00580391e7205042c280371e86091479182530442022c7018f4d0056186c07080ef13ea05ec2db91c305363bea120d02f0482015c00f902f1cea31e479c4241a05e39d412982451e4508f63fb81c315f212ca11bc00b00be0132045c5830115088611580a6831f063c4cd420b8e764ac20fec709043107c601a80311ad5064e0c98b131c25032606481f106e20dbc514411182224a920fdc3d322b103a698280e8822f00ec030814f022d04b639d85890da6179430f853d0259001e02480068347068c532804905ce29aa0ecc0a303de266a0e7c4fd08fe134c2a48711255506de19092b88357012405341a3803e26320d0c7091a31065e2bf8f4d1d960c7472140c181823a1a0bcc13502b5053618881b6826304c41f9815a8143028473681a31d19001e2ba80a70b56001c39d849b0a2e188c3a685a30b4e180c01986f90465001e0038137827e0e12040c4df04b9001e00380a70b4e05341c281330936127c29193050b46020409b83dd07ae065c0d0850916ea00141324137844206ac5ba90110df209845af4081806607f2003c14d070a04cc24d849f014e145c29193050b46169c0fd870b0102001c817805d02b207640ef80fb043204dc00292330559001e0538523029a04cc1f5849b0a2e082c02c805d00660564003835715a6077c80885d701960902040c517014e126c0a68385026607ec2d385230102454c8088219205e0ac415581cf091202b40bc4081814e148c1f5849b04160aac05385a70b464c1402c805d02b2097c0409106841704cc80e800f220a07f6085835683f7169c1c286230e9a001c1e041bd93ba277c27789e4827318e4579411d827e04e2067c11d25d611a406740a7814e013414141a7a1f2014c16040a7834e06f405386db0da6082c1f58384837b002c0ab8ced034f029c02683b2814f187c0d38517014e33fc14041a78bde069a053c5a3014e0e120d3c00b02a205640fd804d0a2e0e142f685a30c3e069c0de41fb84a60e1402681fb027e042a0fdd0cf0357015c00f899c834f187c3108587034e0d3432741a78c3e08ec11b81270032069c9114047808e2b520d3c3890476003c00d80cd082a07ba072c275014901362fc804d034e0a7428b800b00b201740fd85a5094e07f4010867d01ca18f431a90c521ea08040d541fd805644e41ec81110a5903960d3804d0a2e161c0fd800b00ba16ac14e85a50bd2129c07282c11079039687a803301ca0c040f741fb801610ac0d3800b0be6421402690570a2e161c965805d0546052486d81fd03f6032c21d823c83fb27ac04380c506ea19142f541cd83fa0732142c2cf163108be34990da834f17e40d385f321b6194c28b822e809b17cc02642818b1a1a4c87786210c3e18c41708384834f17cc0d34277805a26d209bc1d9026e073a13ac9c9097a271a12ec9c3059a26aa09bc489026d07f60fe80e4834f163c12e804d0bee2f1c41e80751fce09bc12a81a720fd09762d5858f009a11ec28b800b00b209d4154825d00fb01f41f942758882027424f847d092d067e191819e843f01d483f8fe6814f0fac05341dba3a201d2090c12103b506a609081a8842b085429941bd828e06f20c0c211030108261908208800b0fa400240a78e76029a0ffc4f3085107f610a81fe829713040a540b983fa02e423481fd043e02e212ec075178d08161f182c281930814052407580ea0974064856d1b91032619383251bad01d606480751d0a0ccc6e3427180ba181206dc0db1ee20c9c1958e8c84df42cc0d3819c81b73dc406d8e7c84d307d4983425d86520c8c1958e2283a7074c57f420583e20df450f41fb8c1e116a069ca951a55013611585170b0e034c34982f3070a1f8402690da81a7002c02e8059040a0e0487a858703f60a74153851702b220f41f6825d033a0afc010913903a217e406941fba05e002c0ab8205070207ec5e342058a2e002c0a88157070a415c102423384660e1212fc5170aaa09c41f0425d8a2e00ac2aa820084b70744230829884a7055c00540cb8196118202dc05b1d39092601580cb0859081624d8205093d047608e89e08457017c005411d8456277a069c11d07b1020600a90cd0102034a11ecbc5093d0286050832f062e37ea100c201057d08ce2128218836347bc0d841ef84020b0a0d8c19d057e075c0f782008347) (ReplayFast.packedGroup 6 0x28c4cd80db058e401c147801f0016094c0d9899d036a08b494580a1025a0f5c94e839b09a209ca0dac0f90a460d5c2ad800683670e1406dc99b0146401c0bf80db10c2052206dc00b2562169c0d2899b0e7e148c0cc820b014605fc803828f003e44ec02b83dd133a498406d41a581f24ac20ced1b10089057e10484d4825b43bc2c4873b025a0692078c0f107f904e602e83fc8247012428b8248814b029453e84bd14f5038e1728284818f0ea40398a7f05d20b9c09c4073a56220f412a82aa80d708ac035899b0dce2f0c1cb81b50cba18d4033819d069e051a035c3cf191613fa033c2b302ca0f8a015c00b005601ac36a8119005619640fc851f02461954071822b0a2e458c0d9815f225a00e403380c702b64b5c1c2406b8a3e038c0158073032a01ac82d871901d901ce01581190a3e1b74039406b8056038c0ca806b0a46416a071c0e3001607e401586e50dc607ec115811922ca44b40af822300722ebc0ec40e3801600ac37286e3023206ca000c00101c50626000823c830f00043c0418380021d4a0bbc0010f05051e36e86d500d5026e10a839e80c30ae40c04043838608ea015c1fb04564ac4051899b00560f4428b80432562082c0cc404585ca268a021c205013500ae0fd86f3045617bc95840038456145c0154001841e000c021852b0a520b5410682790afa00e4115840100021f0c0a087cf082601140304003808614ac2938529087e0b5412580030a9e153420f8ffb0821000e29585270a52000c11a84130012108208fc1cf0e12051a021c11f0306010c24a818300860b5408f85270a5214948988279030e05dc5b48493056e087412687c30fd611dc23c830d0c4a038416590811fd631943c4901b23fe2eea0c3d13104f20b4c16a818300860a4c018811f0a4e14940c384f9101e20343ae87c904fa09341648225056d060e08f8189043a123c14982d50062149c29282d3030613e44068c5a83130a4c16a8c670fda1d3c3ed880b0f92101413c85270a4a0bd4125843b194e0b4a0a3c7070311000629585290a4a131c3fc87fd0f9e1f24000411f85aa070410d811f04f215ec0a3829304220adc01b81ff081108460a382930382086c08f8279213a010c81281ff8f86400437a843d0495070610d811f04f20b4c16a8c2b101a1f241269025056e42740214147823e086c13c814705a61b0410882d4828f086c08f8279028e40bc15b414785aa00c42bd84090f9a1e2c0a3821d160a1244021414785aa00c45fd411f843607fc11b82d50b020a4c018846b150a092c10e85c308760b4c10886b70b0e121c08f81470b4618840e08394846b14ac29487d920021d2c3e180018002104a108c5270a4a492417541ff843607fc2938525087e1104164824b05aa0b4c15287dd200220343e184f7204a09343628043056e2da40bb420985ca0b3c58a41ff803e473c14f852b0a4e10fc22f8add175e110489240b1845e1b7405841e783ce07fa09cc9910272270a023c047133d01362f0804d014e0c74045404d863e1482011c04d004501ee026807a825b01340964205809a182a03ec04d00f9031e02680c681ef013407b409f809a027a0f8c04d0a6d078e026865683c301342cf41c3809a0e3a0c0c04d030101c60268070838301340f04195809a070206cc04d01b102fe02680be816b013405a406b809a01aa034c04d00d106268e0847f24a503b602680490a2e413c076818882c7013415d829081bb013410980dc80f3013403c826a821f0b9417389a900922bd2058c04d0b761b541174067809a07e429c40578266005a00ace151c2e081401982b303c638842be8c0f1c36474c00f861b002a358401881c32546035c4fa8de90f861f3414591830682154c13d87cf0eba1e5422a800900ce112c70e808d032a105c27684b10e6e128c7ef40159c36078c710861b003e0814005859d21ea00cc028822b002a00e4104810f06d216ac22e9297016208b488c8dc9006e015c4fa8a830b6a07c2058c133002e0b6c0dc81630161043e70d81e31c42186c102800b21ea08ac8598381021e381406782e506da272a104c2050b1616246e4805718f208b403a42059bb640bc11f8dc883e310f470c4057842e015c63c41e384423814122858f1b91070e00f8c22836f0c8c18783251b89069e1bb92e882730ec44eb404d845604e4026822b07da20f4390870f0c4505f600f91e681eb167407a411d823a042a092c4bd2559038e01a83f50c52038c0d3840520c62fd435f86b90f861f240f2817d0f2e208c1ad81b7244e04948a786690f5e1ec43d687a7038620841a280650b6208220e6cb1b059e27920dfc4c1007d06be1158060834f15ec32690d3080904be30d809881971bdc3bd401d803a032a088c12f0221063e11d856904221574102823482f707dc29a8a0b00be09a2086c5810219032e00780ca82df148c8d3416b8a060852077c57d0a01029e71c8e2b014e375c803858b04da38bc0778e430afa186c720816b20ca0a846f88e230b6e48dc91a88251ffa09fc15982b50066378a0b5ce391c86186c715857d1ad607c406b92a3246a0a2c8c187c30aa616dc22680090f9e37c413d8417094638f2077c0a70b1e375a053c0a723a600cc46a40a79c56161401b82171c7230a471780a71c6a113c20487c30f8e1f3c8009033245a420c6f18df10066))) (q (q (ReplayFast.packedGroup 6 0x168c29180ec800300040208079006e02c40288007008e09b407c861724163afc75e8e8d0d86072a03cc03701620144003804704da085c04a8c78806f427400581570141001e000809700a2011c07c826d006e002c03c91e71c6e055c0034037808e014404b829b000a00cc01b804704da185c4fa85b7047e3b4a04bc051008e0a6c81780f904da185c75e80991cb501e607c8fdb0072001e1228f6e8003001c03c800118f2014203cd02f01f22a9a003c0b10002001c0198079047e3bda03cc0790002001c019833504a608fc6ef4079a05e0282000c05101f202c47e0902f000e185c04b8ebd1d7e10143e3903320820a5474680bb205e396c07c80b11d7e3af462780511f82001c04b83590016055c0ac81511b9e0004736839705ae01e2003c0b1000e0112058d2190072028602280ba812f028404b80391b31025e8178096814336bc8178d79014235940be8db8814340bc6bc8253048a366201ac33b0069025e1228d788127007c63c4015802a06dc004832f06323992040c0b501bd016e01d821480a30144115883d00b601de01c800680b73d74028803304863bd2028d02f1d3a01441228f5c80a33a7403b822b00a20014597803900b62f1a000c321000101ae050835080c7018c024808080cf28e416d809680bf194403380be8073031c28d8093210e1a4c01c802b21dd00e601c806b01ae017c62581c70a2e08840a2844280d700e407a80932432088403582ab1912110c06b805f0a2e342405680d50c0901ae03580b081eb024c2c4869300d642cc06b805f0a2e16b43f090db217e44a424c8b75046500e60359219044202c401c40c780d608ba049c15701ad01ae349809300d6022a049c69301ae16241c2813301ea017c28b8cff018e024a07ac0d70d26017c28b8655025903ce4c58a030986282206bc693071902a616789908063035c2c38561006241fc05484e301e902a601885870aae00ec0798491250601441fe403181521674086823b0062169c07d80d70b16161c15682bb021e013407f410fa0220d3c0f8849c8153169c06b858b01522f1c0269011207504362c580310462035c00d8305009a169c07fc22b178d00c607f85a70ac2035c2c5910500360c2c018410783aa049a07fc0d70b52158407f81df061503fe0aa80a10e121c442fa40fb8b0e4c3a06bc587079e4c3a050c0a106a5029e3bc87b524f6463c89540198c1a18f430881ba801f003c00c82310891022e0d58523000a022c01980070ab60862045c0470be2012428b80d680d301a4223404d809a022c19580a6814b02940e940f7856605941ff814680f7056c02c807a81e3141427040238046011a017c843030d008e057851d005e03c40fc8119035a0744011402f8232147401740f182324c62077c4bd23c242d409240e98e6e1762072c607024502960528192803b006c00e4035806a0432006c5a90019036e1fb827680fb084c03e40a7862a0cb46e2408b814e022c189804c81af1cec07486230caa14ba069c239007605aa03fc65301b901a6900807f00d1031e002803281831c9c42086ca802b00546b483290626399a05ec4a1192d02ee019814880d701ac2ad407b80f60fca05cc17b016e2a3a052c327064a029a02bc05701463dda02bc22b0a2e3db430d80a521ea00cc005859d00a2015c022805d1766474c5f180b9019e0b944ff91b1078e034a052d02f086d0286005859d175902362c481630ca601b603382c280cb06440cd806880c313f408f40398562011a018c04d00c50086215800a800b1824005817f008e04e402380450b56012428b85a70b46001411680650a19001607c8049260a011c30485930e9a004c005804502b2168c0108031205e05fc0ab82c70b56145c0fe803901f600141ec8061007b02bc1564039802603fc088817307b100c6023826d0016050402281590c1205fc0ab82c706b203e42d580490a2e00e41fe85a70b46152c07080210e9a164c29191190eda1c948a982ab05620964042839500ca00f432184d10c6605740e8816702e2096c8058031044e110c19d80bd09da005403680a1018200d43e087cd0ed6041c05b818b0eee1e3412383651e4e0714797406d89ce0ed40c280a501ca3c947c081e70bb501961808384807b44640d082330572168201cc039007a0ac2022c06500920112032c06500161824024851702fe43d4162901900fa0b6a032c00b00ca1c2430491c7227644d42ce806d05b643e412b825900ba18248e380490a2e06e405d406d807603c2032c0f90e9900c607b823a8013382c70380650c3600246af80311bce084c00f80a3008e0a5c14d80af0152371c7028c79047e01b418b8dd91be6031c0198635208e04b2032c0a31c2100c60518e110afa16dc00f85dd104a3ff44fa87ef05660ad40198dd8801300c40428c0b014638442be801f01ae03bc6f392a313ea0d0414591830f861f343e385530ab216c42d9844d001201943e7875d206609ec04685df1c1238340f5872b082e12bc0bb84b109460622051c237008d01b603a829b008f08ac022d2b1003e028c14181a50332148c10587430b4e043c023804505ca26a44d3837b033a036c0d1851d036625ec036899c8367046447d419d803e12f426189a1234e25ea087d1d31335036e00f819d021d028e958899b014603e439f40a3a56203e40cc820b260a) (ReplayFast.packedGroup 6 0x2a6c06d40118316001c00882cf05ca003400a8b188033191442388550196424a00ac18b00220b940d68077002701f43938375059e0b9406d906b1442006c02b4011831600340088013023e0dd400a81450e4e04e434487bb108600640a486690a810066006811f06ea0514322813903d21c9c34487bb10861ee4417816902b600943d080190246040c90a86ff01a2036a00cc00d023e0dd40a2864502721c9c34487bb1086006409f80da804b003408f8385071a00648c280da802b001c0c54013808e0b340098015079e025a00ac00d0316004c00a8007004d0056006818b059a02d40088015018e0f64166815d01f2011c09f914b005a057c2c980250366141c03c40158022040c00680eb0282062c07c852300ee0024069806a80270b3400680b5059a00441ba86450e4e004c00a810303ca485406d401586ea0b340c5802d009e006c9908014803712f400a4019a4ee0056986815e802700440c583a9002603e4027930d02be13d400a80790d36005e84980a710a9005609a8518802700446ce839d02be018403c401182aa0b34054400f8e4e199c260802f034d00362d5818b001a00e4007849f0936005400686950026003c11085ab008e111c04f84d70022184c87b80d903c6095435a4011844210e413d8011203a0ab200ac00f19d9004e00680390b5603fc007800d0442004c24d804101fe01cc04740138442011c00f829b054202b424d80130da2065c014812f2515004e1b580fd0401003e129800d808e00340d4800f0b32064431e800f8b56003c00680150581003e007800d0c7a0b140eb80cd002e002a007c07f001a0064160400da05e011c11b800d02c60ab405785ab0b121674346805f001e0f640d1801901010036023823700260ab4006803b013a00d400d863d03dd00d62ce803510c2016c029400d808e08dc00982ad001a027401e400d808e16740098739006205f4083860d001900f62d580470b3a08dc00780ff002600f402682ad07b20e6402181c90c7a0b0a021c04d008602b41e5403d807a011a009c04704b20674007804705360ae415d825904ae16ac07f859d046e15840d0808300261bac0264013807601940cd80550301003e2d58047046e03fc009807319120aac0b1821f00ea3f9c0ed866d0076003c10a40138b5603fc023823700824274157825502c6004c05240538ce6014a036c06d017e0b9c093406d85ca0ba45c5404f818e0b3c5104015802a002a009d01d0026294a00ac06d0316467c023825501fe40bc051806f002a0f6414d804e80df062c80882db058a166400c80df093501b60c58059008e095c0c34035857e0b0c0c787190135000601a800101fd00d601a8039205e053431a85890002002c16d818b00da03748598120806b40bc01a811d251500d6028808504423f04817920b08121f0c3e7801f18f23afc6e78ea900de00d425087511c9101be028808504423f04817920b08121f2441187c30f9e3afc6e78ebb1d5200d4724875102163afc0378e6d037e192a01ad02f00a208b487a80351cd90216028808501260144048902f2416021475f8dcf1d76050c619868101c241a4044862501790246817801f0185021681780b280fb002c033c0f902dd0076005801d00ee0b6c83d401d80fa181c00e806680fb046c303801d02260392033c03b035d009e0dd8111021e025c013806701e601f412880d680fb0b9c04b406790920242013c1110212025c1d4842b0142201c3db87bd0ef21eec3d381f7021e1ccc0dd8809103e19a41f2817302e206f425e8099026a019c0e481f9016205ac1ec83dd025209b411b9123026601f430b815302b2002408289e7012a058493d808515ce111c0c184191a1204ac013840f0d3e3bf409e8f0480fb02840438b2d13ce0252033c10f085602840de84bd01321a2c0888109012e0ea440387bd0ef20e140bc80670202046402c807d016206e41ec41bd822204241c2805683770444084810f07521efc04b8a43100e07a4050912f016106e65cc863701290426087836102d503b60f980ec81cf04240738d28836f001c07f4049809209c202fc04900bd03ce11580f2836b01243b640a9845602a200cc049003101ee024807a817308ac05c41b3809211ba039c22b00e5057e115815e835b08ac0e6410984560422098c049026106ae11581bc819f08ac067400d8092003206dc22b01b5069611581dc810f08ac04340c584560312073c22b01cd068e024865a834301240f0402d845600b20cec0490a2102de11580b6833308ac50240178092005a025c22b0095064e1158a94832301240dd4175809205d20c5c22b10790626115897e830f01241f94185809210c20bfc22b13d505f602483a082ef08ac4d741738456222a0b8c22b111105ae11589ce82cf08ac4e141658456267a0aec22b13ad056e11589b682ab08ac4c74149845626b20a3c22b1355051611589be827308ac4d84133845627b2096c22b13b1049e11589f2824b08ac4f04123845625f208fc22b1379044611589d4821f08ac504410d8456274207dc22b132103d6115899681db08ac4ca40d78456281a063c22b130102fe11589da817708ac4ef40b58456278a058c22b133102861158a02813308ac4fb40978456279204ac22b13f901e611589dc809308ac28b40379cf20cd47b240078a3603e40248517086a)) (q (ReplayFast.packedGroup 5 0x240188045008e008401680a301e200ac27880170066009a009c02508d202d4022801f02ca008402880a301e2004c03c80fb09e2005c0198096806f0dd40224033802a189a012c02100a5000e0558002802f1a6c1e480168013004c023400580760094002800b05b609343e6878b006600242c4800d2072001a004c009003e14fc2654033804a001401d801f00160b6c02c8c79205e00cc09d80370216013201bc59d011a0152012c00d007e00ec00582db0b12010401b8024807f00ec0058141205e00240028e85007e0474732403b8016054c0a78059007604c403d80710146111a02dc09d00d1006e00d806c80ab006c06f40538036039a028c01b019d013e00d80868023006c008404b8036012a022c01b01fd010e00d872e8083006c965403d803605fa01bc01b216500d600d81248063006c548402f80362e72016c01b172d00ae00d8b928053006c5c5402780362e7a012c2c5000d0056012829b054e002c00a80ad0a3600340038385004e4a0c0f78113093d009e32e80f7069a06c200ac041004a0a6c0db800b0036003400a86dd0daa065406f4015802a13fc02640158036003401d8113000e09bc00a8200804b02b428a80410016028c28d9163191206d4024811301aa12645ba801b002203fc073806d097a154200ec01b003a2a4417280f4803b0ba417380fa803701dc0228006800b40bc0108007001a006c2c48005216608a200dcf59000e474c15980510016028c023826d1cf200740cf801b1e9e3d6c223829b089e204477e401d800a031200dc0370012053c0a9807a802b16240184013846e0632008c00d0331003e05b817b01da02e2003c011000e0b3c00382cd001a02d40c5800f0026006c033802c8027001c166800d016a015c1ba8166801f001c166800d016a062c063818900ae130403e802c800f003c006818b0026047c008813906f6051c09c902f000e05141df8e77006608fc76e4013801a038c172818b001e018c0458007002606b2008c00d001e022c0c5400f80c60034023801100560f3400a82cd059e06b40ae80b50406043409f8015059a062c0238011001a0b3c05a802b035a0f340ae869d07ce00b4012804f001e180400e812c804b0054166818b008e004400682cf016a199c01581ad079a05741ba869d0c8a0ea4897801b015e03042768687035500560238011079a00ac0c5800d2152057c074802505ca038c00a81f5035a2c241ba864504062c1c09f80db015e03bc0b68a60804b062c0238011079a42a40af802b001a04e40a28177023e133c10180db027e052200ac00d071a032417280e3035a2c2402786450e4e080c0f68b070296) (ReplayFast.packedGroup 3 0x11c002800d001600e40ab800102a208dc0ac805b0092120c022842b0006001c01e8ced009e006c2678052800f474c0034005800a000c1b6804480070034001804b0042004c00180110032130c1bf838d00ad000e00880030a36028c02380150895000e01080530026064c00480210006008c08b8043001e108c40d80170039000e02c805d205e004c0048021003e05d42828185003200940b681150005009600782e9034a02fc25e862b06ea081a00cc2e90175005e022837507920062009c02f004200b401a8009002e00a40fa801306b218aa00bc02f026e004e01b8004801300840288013005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26747 : (runProg 6 (evenMask 217) (s26747,get4 s26747 0) p26747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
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
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h20 h24 h68 h88 h90 h96 h100 h102 h106 h108 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u100 (R u68 Z1854 68) 100) 116)
  have u104 := (R u116 (R u100 (R u68 Z1863 68) 100) 116)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26747 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z791 79),Z4899,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6104,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2826 63),Z7105,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4036,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1086,(R Z5114 u90 90),Z1086,Z1086⟩,⟨(R u106 Z2112 106),(R Z6268 u104 104),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3087,(R Z7233 u108 108),Z3087,Z3087⟩⟩,⟨⟨Z459,Z4360,Z459,Z459⟩,⟨Z1277,(R Z5428 u90 90),Z1277,Z1277⟩,⟨Z2377,(R Z6556 u98 98),Z2377,Z2377⟩,⟨(R u63 Z3240 63),Z7428,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z688,(R Z4740 u96 96),Z688,Z688⟩,⟨Z1430,(R Z5728 u96 96),Z1430,Z1430⟩,⟨(R u49 Z2549 49),Z6915,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,(R Z7691 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4955 u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1893 u38 38),(R Z6152 u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 Z2896 116),Z7126,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z285,Z4100,Z285,Z285⟩,⟨Z1119,Z5189,Z1119,Z1119⟩,⟨Z2189,(R Z6332 u108 108),Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R (R Z7252 u98 98) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,Z4468,Z512,Z512⟩,⟨Z1298,Z5499,Z1298,Z1298⟩,⟨(R u102 Z2394 102),(R Z6603 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3261 127),(R Z7573 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z713,Z4793,Z713,Z713⟩,⟨Z1495,(R Z5752 u96 96),Z1495,Z1495⟩,⟨(R u113 Z2635 113),(R Z6983 u99 99),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3566,(R Z7716 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z972 20),(R Z5007 u96 96),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u102 Z1970 102),Z6192,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2961,(R Z7166 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z4172,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),(R Z5341 u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2252,Z6436,Z2252,Z2252⟩,⟨Z3194,(R Z7278 u108 108),Z3194,Z3194⟩⟩,⟨⟨Z565,(R Z4546 u96 96),Z565,Z565⟩,⟨Z1362,(R (R Z5539 u90 90) u96 96),Z1362,Z1362⟩,⟨Z2479,(R Z6652 u104 104),Z2479,Z2479⟩,⟨(R u127 Z3296 127),(R (R Z7613 u104 104) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4813 u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1514,Z5856,Z1514,Z1514⟩,⟨(R u113 Z2731 113),Z7037,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3620,(R (R Z7752 u98 98) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u84 84),Z3885,(R (R u68 Z188 68) u84 84),(R (R u68 Z188 68) u84 84)⟩,⟨Z1064,Z5075,Z1064,Z1064⟩,⟨(R (R Z2028 u99 99) u104 104),Z6227,(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨Z3018,Z7200,Z3018,Z3018⟩⟩,⟨⟨Z406,Z4298,Z406,Z406⟩,⟨(R u24 Z1197 24),Z5403,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2339,(R Z6496 u98 98),Z2339,Z2339⟩,⟨Z3219,(R Z7336 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z622 15),Z4688,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1398,Z5628,Z1398,Z1398⟩,⟨(R u113 Z2527 113),Z6890,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3403,(R (R Z7647 u98 98) u108 108),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z757 79),(R Z4856 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6060,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2778 u38 38),Z7066,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4903,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6120,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2841 127),(R Z7109 u99 99),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4045,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1090 24),Z5137,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u106 Z2119 106),Z6280,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3096 u52 52),(R Z7239 u99 99),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4392 u90 90),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1285 u90 90),(R Z5443 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2381 106),(R Z6566 u98 98),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3249 127),Z7440,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z694,Z4749,Z694,Z694⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5739 u96 96),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6937 u99 99),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3495,(R Z7699 u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z922 20),Z4964,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1899 102),Z6166,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2921 49),(R (R Z7132 u98 98) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z289 102),Z4116,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1123 u88 88),Z5323,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2197,Z6348,Z2197,Z2197⟩,⟨(R u127 Z3154 127),(R (R Z7258 u99 99) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4500,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1302,Z5506,Z1302,Z1302⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6616,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7581 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z717,Z4798,Z717,Z717⟩,⟨Z1500,Z5826,Z1500,Z1500⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6990,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3578,Z7722,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R Z5011 u96 96),Z1023,Z1023⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z6200 u99 99),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R Z2986 u42 42),(R Z7181 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z340 79),Z4186,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1184 24),(R Z5352 u96 96),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6452,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3199,(R Z7286 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R Z589 u4 4),Z4626,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1371,(R Z5562 u90 90),Z1371,Z1371⟩,⟨(R Z2504 u104 104),Z6669,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3318,(R Z7623 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),(R Z4822 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1519,Z5864,Z1519,Z1519⟩,⟨(R u113 Z2739 113),Z7042,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,(R (R Z7759 u98 98) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3958,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1074,Z5084,Z1074,Z1074⟩,⟨Z2050,Z6232,Z2050,Z2050⟩,⟨(R u63 Z3025 63),(R Z7217 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4306,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u24 (R u20 Z1201 20) 24),Z5407,(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨Z2345,Z6512,Z2345,Z2345⟩,⟨Z3223,(R Z7346 u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z646 79),Z4700,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u20 Z1403 20),(R Z5658 u96 96),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2531 113),Z6899,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,Z7661,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z761 15),Z4878,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6068 u99 99),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u102 Z2789 102),Z7071,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4937,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1786 u36 36),Z6128,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2850 127),Z7116,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z273 u38 38),Z4060,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1094,(R Z5145 u96 96),Z1094,Z1094⟩,⟨(R u106 Z2169 106),Z6292,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u116 Z3108 116),(R Z7243 u108 108),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z486,(R Z4412 u90 90),Z486,Z486⟩,⟨Z1290,(R Z5458 u96 96),Z1290,Z1290⟩,⟨(R u106 Z2386 106),(R (R Z6575 u99 99) u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3253 127),Z7477,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z703,(R Z4757 u96 96),Z703,Z703⟩,⟨Z1452,(R Z5743 u96 96),Z1452,Z1452⟩,⟨(R u113 Z2576 113),Z6959,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3524,(R Z7704 u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z960,(R Z4973 u90 90),Z960,Z960⟩,⟨(R u102 Z1906 102),Z6172,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2943 113),Z7146,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z294,(R Z4134 u90 90),Z294,Z294⟩,⟨(R Z1128 u88 88),(R Z5327 u90 90),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2204,(R Z6411 u98 98),Z2204,Z2204⟩,⟨(R u127 Z3165 127),(R Z7264 u99 99),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4524 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1306,(R Z5520 u90 90),Z1306,Z1306⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6632 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),Z7587,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z721,(R Z4802 u96 96),Z721,Z721⟩,⟨Z1506,Z5830,Z1506,Z1506⟩,⟨(R u49 Z2701 49),(R Z6995 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3595,Z7732,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3874,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1048,Z5042,Z1048,Z1048⟩,⟨Z1980,(R Z6207 u104 104),Z1980,Z1980⟩,⟨Z2992,Z7190,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z346 79),(R Z4260 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 (R u20 Z1189 20) 24),(R Z5367 u96 96),(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨Z2313,(R Z6468 u104 104),Z2313,Z2313⟩,⟨Z3203,Z7299,Z3203,Z3203⟩⟩,⟨⟨(R u68 Z599 68),Z4640,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1389,(R Z5574 u90 90),Z1389,Z1389⟩,⟨(R u49 Z2511 49),(R Z6688 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,(R Z7636 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),(R Z4827 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1536,(R Z5914 u98 98),Z1536,Z1536⟩,⟨Z2750,Z7047,Z2750,Z2750⟩,⟨Z3644,(R Z7786 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3992,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1078 24),Z5090,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6246,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3050 127),(R Z7222 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4316 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1236,Z5414,Z1236,Z1236⟩,⟨Z2352,(R Z6539 u98 98),Z2352,Z2352⟩,⟨Z3227,(R (R Z7353 u98 98) u99 99),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z657 79),Z4716,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1407,Z5693,Z1407,Z1407⟩,⟨(R u113 Z2535 113),Z6905,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3437,(R Z7672 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z765 15),Z4890,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1629,Z6080,Z1629,Z1629⟩,⟨Z2794,Z7081,Z2794,Z2794⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z875 20),Z4948,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1871,Z6140,Z1871,Z1871⟩,⟨(R u24 Z2869 24),Z7120,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨Z281,Z4076,Z281,Z281⟩,⟨Z1109,Z5169,Z1109,Z1109⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6312 u98 98),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3124,(R (R Z7248 u98 98) u99 99),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z498 106),Z4448,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1294,(R Z5462 u96 96),Z1294,Z1294⟩,⟨Z2390,(R Z6588 u99 99),Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R Z7568 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z708,Z4767,Z708,Z708⟩,⟨Z1479,(R Z5748 u96 96),Z1479,Z1479⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6975 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3559,Z7710,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3847,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z966 u84 84),Z4989,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,Z6184,Z1923,Z1923⟩,⟨(R u113 Z2953 113),(R Z7157 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4144,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1167,(R Z5336 u90 90),Z1167,Z1167⟩,⟨(R Z2238 u108 108),(R Z6423 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3182,(R Z7272 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z551 79),(R Z4538 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1314,(R Z5531 u90 90),Z1314,Z1314⟩,⟨Z2471,(R Z6640 u104 104),Z2471,Z2471⟩,⟨(R u127 Z3291 127),(R Z7596 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4809,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1510,Z5836,Z1510,Z1510⟩,⟨(R u49 Z2712 49),(R Z7021 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3615,(R (R Z7740 u98 98) u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z176 68) 100),Z3880,(R u100 (R u68 Z176 68) 100),(R u100 (R u68 Z176 68) 100)⟩,⟨Z1053,Z5054,Z1053,Z1053⟩,⟨Z1990,(R Z6216 u108 108),Z1990,Z1990⟩,⟨(R u106 Z3003 106),Z7194,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z375 u4 4),(R Z4272 u96 96),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u24 (R u20 Z1193 20) 24),(R Z5371 u96 96),(R u24 (R u20 Z1193 20) 24),(R u24 (R u20 Z1193 20) 24)⟩,⟨Z2328,Z6480,Z2328,Z2328⟩,⟨Z3213,Z7330,Z3213,Z3213⟩⟩,⟨⟨(R u68 Z608 68),Z4676,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1394,(R Z5584 u90 90),Z1394,Z1394⟩,⟨(R u49 Z2520 49),Z6711,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3373,(R (R Z7643 u98 98) u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z752 79),(R Z4851 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6038,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2774 u38 38),Z7056,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3663,(R (R Z7826 u104 104) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4008 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1082,(R (R Z5104 u90 90) u96 96),Z1082,Z1082⟩,⟨(R Z2105 u42 42),(R Z6254 u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3061 127),(R Z7228 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4348,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1260,(R Z5419 u90 90),Z1260,Z1260⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6545 u98 98),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3233 63),(R Z7391 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,Z4732,Z669,Z669⟩,⟨(R u20 Z1411 20),Z5704,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2541,(R Z6910 u104 104),Z2541,Z2541⟩,⟨Z3456,(R Z7681 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z785 79),Z4895,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6098,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2799 102),(R Z7098 u99 99),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z793 79),Z4900,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6106,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2834 127),Z7106,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z244,Z4038,Z244,Z244⟩,⟨(R u24 Z1087 24),(R Z5127 u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u106 Z2113 106),Z6270,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3093 u52 52),Z7236,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z471,Z4364,Z471,Z471⟩,⟨Z1280,(R Z5429 u90 90),Z1280,Z1280⟩,⟨Z2378,(R Z6562 u98 98),Z2378,Z2378⟩,⟨(R u63 Z3242 63),(R Z7429 u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z689,Z4745,Z689,Z689⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5729 u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u49 Z2550 49),Z6921,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3467,(R (R Z7692 u98 98) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3771,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4960,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),Z6156,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7127,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z286 102),Z4104,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1120,Z5191,Z1120,Z1120⟩,⟨Z2191,Z6336,Z2191,Z2191⟩,⟨(R u127 Z3151 127),(R Z7255 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4470 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1299,Z5503,Z1299,Z1299⟩,⟨Z2401,(R Z6604 u104 104),Z2401,Z2401⟩,⟨(R u127 Z3263 127),Z7577,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z714,Z4795,Z714,Z714⟩,⟨Z1496,Z5823,Z1496,Z1496⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6984,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3572,(R Z7717 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u20 Z975 20) 24),(R Z5008 u96 96),(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z6194 u98 98),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨Z2965,Z7172,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),Z4176,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),Z5348,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2261,Z6444,Z2261,Z2261⟩,⟨Z3195,Z7282,Z3195,Z3195⟩⟩,⟨⟨Z581,(R Z4548 u96 96),Z581,Z581⟩,⟨Z1364,(R (R Z5540 u90 90) u96 96),Z1364,Z1364⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6656 u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3298 127),(R Z7617 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4815 u90 90) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1515,Z5857,Z1515,Z1515⟩,⟨(R u113 Z2732 113),Z7038,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3632,(R (R Z7753 u98 98) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z194,Z3886,Z194,Z194⟩,⟨Z1070,Z5076,Z1070,Z1070⟩,⟨Z2038,Z6228,Z2038,Z2038⟩,⟨(R u63 Z3019 63),Z7201,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4300,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 Z1198 24),Z5404,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2342,(R Z6497 u99 99),Z2342,Z2342⟩,⟨Z3220,(R Z7338 u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z631 15),Z4692,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1400,Z5638,Z1400,Z1400⟩,⟨(R u113 Z2528 113),(R Z6892 u99 99),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3412,(R Z7650 u98 98),Z3412,Z3412⟩⟩,⟨⟨Z758,(R Z4857 u96 96),Z758,Z758⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6062 u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2779 u38 38),Z7067,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3745,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4910 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1782,Z6121,Z1782,Z1782⟩,⟨(R u127 Z2846 127),(R Z7111 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4047,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1091 24),(R Z5140 u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2128,Z6286,Z2128,Z2128⟩,⟨(R Z3097 u52 52),Z7240,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4400 u90 90),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1286 u90 90),Z5450,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u102 Z2382 102),(R Z6567 u98 98),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3250 127),Z7442,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z695,Z4750,Z695,Z695⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5740 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6940,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3496,(R (R Z7700 u99 99) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3814,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z926 20),(R Z4966 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u102 Z1900 102),Z6167,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2930 49),(R Z7136 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 Z291 102),Z4120,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1124 u88 88),Z5324,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2198,Z6404,Z2198,Z2198⟩,⟨(R u127 Z3162 127),(R Z7259 u99 99),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4508,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1303,(R Z5509 u90 90),Z1303,Z1303⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6623,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7583 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z718,(R Z4799 u90 90),Z718,Z718⟩,⟨Z1501,Z5827,Z1501,Z1501⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6991,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,⟨Z3589,(R Z7723 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3866,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z1025,Z5030,Z1025,Z1025⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z6202,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R Z2989 u42 42),(R Z7183 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),Z4188,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1185 24),Z5360,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6456 u98 98),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3200,Z7292,Z3200,Z3200⟩⟩,⟨⟨(R Z590 u4 4),Z4628,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1375,(R Z5563 u90 90),Z1375,Z1375⟩,⟨(R (R Z2505 u104 104) u108 108),Z6672,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3320,(R Z7626 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),(R Z4823 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1520,Z5869,Z1520,Z1520⟩,⟨(R u113 Z2743 113),(R Z7043 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,(R (R Z7762 u98 98) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3976,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1075,Z5085,Z1075,Z1075⟩,⟨(R (R Z2051 u36 36) u38 38),Z6234,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z3037 63),(R Z7218 u99 99),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z429,Z4308,Z429,Z429⟩,⟨(R u24 Z1202 24),Z5409,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2347,(R Z6516 u108 108),Z2347,Z2347⟩,⟨Z3224,Z7349,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z647 79),Z4704,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1404,(R Z5659 u96 96),Z1404,Z1404⟩,⟨(R u113 Z2532 113),Z6900,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3420,(R Z7662 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z762 15),Z4881,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6072,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2790,(R Z7073 u99 99),Z2790,Z2790⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4938 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1787 u36 36),(R Z6131 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2852 127),Z7117,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z275,Z4064,Z275,Z275⟩,⟨Z1095,(R Z5147 u96 96),Z1095,Z1095⟩,⟨(R u106 Z2172 106),Z6300,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u116 Z3112 116),Z7244,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4420 u90 90),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1291,(R Z5459 u96 96),Z1291,Z1291⟩,⟨(R u106 Z2387 106),(R (R Z6576 u99 99) u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3254 127),Z7478,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z705,Z4760,Z705,Z705⟩,⟨Z1470,(R Z5744 u96 96),Z1470,Z1470⟩,⟨(R u49 Z2606 49),Z6960,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3525,Z7706,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,(R Z4975 u90 90),Z961,Z961⟩,⟨(R u102 Z1907 102),Z6174,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2946 113),(R Z7147 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,(R Z4136 u90 90),Z300,Z300⟩,⟨Z1129,(R Z5328 u90 90),Z1129,Z1129⟩,⟨Z2212,(R Z6412 u98 98),Z2212,Z2212⟩,⟨(R u127 Z3166 127),Z7266,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4532 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1307,(R (R Z5521 u90 90) u96 96),Z1307,Z1307⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6635 u104 104) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),(R (R Z7588 u98 98) u99 99),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z722,Z4805,Z722,Z722⟩,⟨Z1507,Z5833,Z1507,Z1507⟩,⟨(R u49 Z2705 49),(R Z7003 u99 99),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3596,(R (R Z7733 u98 98) u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1049,Z5044,Z1049,Z1049⟩,⟨Z1981,(R Z6208 u104 104),Z1981,Z1981⟩,⟨(R u106 Z2994 106),Z7191,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z349,Z4262,Z349,Z349⟩,⟨(R u24 Z1190 24),(R Z5368 u96 96),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2318,Z6472,Z2318,Z2318⟩,⟨Z3208,(R Z7300 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u68 Z602 68),Z4644,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1390,(R Z5576 u90 90),Z1390,Z1390⟩,⟨(R u49 Z2514 49),Z6696,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,(R Z7638 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),Z4836,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1546,Z5947,Z1546,Z1546⟩,⟨Z2753,(R Z7048 u108 108),Z2753,Z2753⟩,⟨Z3645,(R (R Z7787 u99 99) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3996 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1079 24),(R Z5091 u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2083,Z6248,Z2083,Z2083⟩,⟨(R u127 Z3051 127),Z7225,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4326 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1238,Z5415,Z1238,Z1238⟩,⟨Z2358,(R Z6540 u98 98),Z2358,Z2358⟩,⟨Z3228,(R Z7354 u98 98),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z658 79),Z4720,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u20 Z1408 20),Z5695,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2537 113),Z6906,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,(R Z7673 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z766 15),Z4891,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1659,(R Z6084 u108 108),Z1659,Z1659⟩,⟨(R u102 Z2795 102),Z7095,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z879 20),Z4949,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1885,(R Z6143 u104 104),Z1885,Z1885⟩,⟨(R u24 Z2875 24),(R Z7121 u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4080 u96 96),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1110,Z5178,Z1110,Z1110⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6316 u99 99),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u63 Z3127 63),(R Z7249 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4456,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1295,(R Z5463 u96 96),Z1295,Z1295⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6595 u99 99),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3258 127),(R Z7569 u99 99),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z709,Z4784,Z709,Z709⟩,⟨Z1481,(R Z5749 u96 96),Z1481,Z1481⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6976,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3560,Z7711,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3848,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z967 u84 84),Z4999,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1958 102),Z6186,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2955 113),(R Z7158 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4146 u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1168,(R Z5337 u90 90),Z1168,Z1168⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6424 u104 104),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3184,(R (R Z7273 u104 104) u108 108),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z555 79),(R Z4540 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1341,(R (R Z5534 u90 90) u96 96),Z1341,Z1341⟩,⟨Z2475,(R Z6647 u104 104),Z2475,Z2475⟩,⟨(R u127 Z3292 127),(R Z7604 u99 99),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4810,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1511,Z5853,Z1511,Z1511⟩,⟨(R u49 Z2717 49),Z7025,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3616,(R Z7742 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),Z3881,(R u100 (R u68 Z180 68) 100),(R u100 (R u68 Z180 68) 100)⟩,⟨Z1057,Z5055,Z1057,Z1057⟩,⟨(R (R Z2024 u99 99) u104 104),Z6218,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u106 Z3005 106),(R Z7195 u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u68 Z380 68),Z4284,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u24 (R u20 Z1194 20) 24),(R Z5372 u96 96),(R u24 (R u20 Z1194 20) 24),(R u24 (R u20 Z1194 20) 24)⟩,⟨Z2329,Z6488,Z2329,Z2329⟩,⟨Z3214,Z7331,Z3214,Z3214⟩⟩,⟨⟨(R Z614 u108 108),Z4678,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1395,(R Z5585 u90 90),Z1395,Z1395⟩,⟨(R u49 Z2524 49),Z6712,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,(R Z7644 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z753 79),(R Z4853 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1550 u96 96),Z6044,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2775,Z7057,Z2775,Z2775⟩,⟨Z3665,(R Z7832 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4020,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1083,(R Z5109 u90 90),Z1083,Z1083⟩,⟨(R Z2107 u42 42),(R Z6256 u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3062 127),(R Z7229 u99 99),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4354,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1261,(R (R Z5420 u90 90) u96 96),Z1261,Z1261⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6548 u98 98),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3235 63),Z7422,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z671,Z4735,Z671,Z671⟩,⟨(R u20 Z1412 20),Z5706,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2546 49),Z6911,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R (R Z7688 u98 98) u99 99),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z786 79),Z4896,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6099,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2801,(R Z7100 u104 104),Z2801,Z2801⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z810 u96 96),Z4901,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6108,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),Z7107,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z247,Z4040,Z247,Z247⟩,⟨(R u24 Z1088 24),Z5133,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u106 Z2115 106),Z6272,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3094,Z7237,Z3094,Z3094⟩⟩,⟨⟨Z476,(R (R Z4378 u90 90) u96 96),Z476,Z476⟩,⟨(R Z1282 u90 90),(R Z5430 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6563 u98 98),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3247 63),Z7432,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z690,Z4747,Z690,Z690⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5731 u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u49 Z2551 49),Z6930,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,(R Z7695 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3810,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z915 u90 90),Z4962,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1896 u38 38),Z6163,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2912,(R (R Z7128 u98 98) u99 99),Z2912,Z2912⟩⟩,⟨⟨Z287,Z4108,Z287,Z287⟩,⟨Z1121,(R Z5313 u90 90),Z1121,Z1121⟩,⟨Z2192,Z6344,Z2192,Z2192⟩,⟨(R u127 Z3152 127),(R Z7256 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4472 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1300,Z5504,Z1300,Z1300⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6608,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R Z7578 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z715,Z4796,Z715,Z715⟩,⟨Z1497,Z5824,Z1497,Z1497⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z6985 u104 104),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3574,(R Z7718 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨(R u24 (R u20 Z981 20) 24),(R Z5009 u96 96),(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R Z6195 u98 98),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨Z2978,Z7177,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z334 79),Z4180,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),Z5349,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6446,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3196,(R Z7283 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R Z586 u4 4),(R Z4550 u96 96),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1366,(R (R Z5541 u90 90) u96 96),Z1366,Z1366⟩,⟨(R (R Z2502 u104 104) u108 108),Z6667,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R Z3316 u96 96),(R Z7618 u108 108),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4818 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1516,Z5860,Z1516,Z1516⟩,⟨(R u113 Z2733 113),Z7040,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3633,(R (R Z7754 u98 98) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3910,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1071,(R Z5077 u96 96),Z1071,Z1071⟩,⟨Z2039,Z6230,Z2039,Z2039⟩,⟨(R u63 Z3023 63),Z7215,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4302,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 (R u20 Z1199 20) 24),Z5405,(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨Z2343,(R Z6500 u99 99),Z2343,Z2343⟩,⟨Z3221,Z7342,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z634 15),Z4694,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1401,Z5648,Z1401,Z1401⟩,⟨(R u113 Z2529 113),(R Z6894 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3415,(R Z7651 u98 98),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z759 15),(R Z4858 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6063 u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2781,Z7069,Z2781,Z2781⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3746,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4917,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1783,Z6124,Z1783,Z1783⟩,⟨(R u127 Z2847 127),Z7112,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z271 u38 38),Z4048,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1092 24),(R Z5143 u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2135,Z6288,Z2135,Z2135⟩,⟨(R u116 Z3099 116),(R Z7241 u104 104),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4404 u90 90),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1287,Z5453,Z1287,Z1287⟩,⟨(R u102 Z2383 102),(R Z6568 u98 98),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3251 127),(R (R Z7444 u98 98) u99 99),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z697,Z4752,Z697,Z697⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5741 u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2572 113),(R Z6941 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3510,(R Z7701 u99 99),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,(R (R Z4968 u90 90) u96 96),Z935,Z935⟩,⟨(R u102 Z1901 102),Z6168,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2932 49),(R Z7137 u99 99),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z292 102),Z4126,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1125 u88 88),Z5325,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2199,Z6408,Z2199,Z2199⟩,⟨(R u127 Z3163 127),(R (R Z7260 u99 99) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4510,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1304,(R (R Z5510 u90 90) u96 96),Z1304,Z1304⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6628,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3268 63),Z7584,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z719,Z4800,Z719,Z719⟩,⟨Z1503,Z5828,Z1503,Z1503⟩,⟨(R u116 (R Z2695 u84 84) 116),(R (R Z6992 u98 98) u99 99),(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,⟨Z3591,(R Z7725 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3868,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1045,Z5032,Z1045,Z1045⟩,⟨Z1977,Z6204,Z1977,Z1977⟩,⟨(R Z2990 u42 42),Z7186,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),Z4254,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 (R u20 Z1187 20) 24),Z5362,(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨Z2300,(R Z6460 u99 99),Z2300,Z2300⟩,⟨Z3201,Z7296,Z3201,Z3201⟩⟩,⟨⟨(R Z591 u4 4),Z4634,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1376,(R Z5572 u90 90),Z1376,Z1376⟩,⟨(R u49 Z2509 49),(R Z6684 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3322,Z7632,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z746 79),(R Z4824 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1534,Z5870,Z1534,Z1534⟩,⟨(R u113 Z2744 113),(R Z7044 u99 99),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,(R Z7768 u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3980,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1076,Z5087,Z1076,Z1076⟩,⟨(R (R Z2052 u36 36) u38 38),Z6242,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3045 127),(R Z7220 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4310,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1206 24),Z5412,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2348,Z6520,Z2348,Z2348⟩,⟨Z3225,Z7351,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z648 79),Z4708,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u20 Z1405 20),(R Z5660 u96 96),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2533 113),Z6901,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3432,(R (R Z7668 u104 104) u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z763 15),Z4882,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6075 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u102 Z2791 102),Z7076,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4941 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1788 u36 36),(R Z6132 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2855,(R Z7118 u98 98),Z2855,Z2855⟩⟩,⟨⟨Z276,(R Z4068 u90 90),Z276,Z276⟩,⟨Z1096,Z5166,Z1096,Z1096⟩,⟨(R u106 Z2181 106),Z6304,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u116 Z3115 116),Z7246,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4426 u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1292,(R Z5460 u96 96),Z1292,Z1292⟩,⟨(R u102 Z2388 102),(R Z6580 u99 99),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3255 127),(R Z7482 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z706,Z4764,Z706,Z706⟩,⟨Z1471,(R Z5746 u96 96),Z1471,Z1471⟩,⟨(R u49 Z2608 49),Z6970,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3551,(R Z7707 u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3842,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R Z4977 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1912,Z6176,Z1912,Z1912⟩,⟨(R u113 Z2947 113),Z7151,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4140,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1130 24),(R (R Z5329 u90 90) u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6416 u99 99),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3175,(R Z7267 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z545 79),(R Z4534 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1308,(R Z5528 u90 90),Z1308,Z1308⟩,⟨Z2454,(R (R Z6636 u104 104) u108 108),Z2454,Z2454⟩,⟨(R u63 Z3272 63),(R (R Z7590 u98 98) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z723,Z4807,Z723,Z723⟩,⟨Z1508,Z5834,Z1508,Z1508⟩,⟨(R u49 Z2706 49),(R Z7008 u99 99),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,(R (R Z7735 u98 98) u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1051,Z5047,Z1051,Z1051⟩,⟨Z1984,Z6210,Z1984,Z1984⟩,⟨(R u106 Z2997 106),(R Z7192 u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z353,Z4264,Z353,Z353⟩,⟨(R u24 Z1191 24),(R Z5369 u96 96),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2319,(R Z6474 u108 108),Z2319,Z2319⟩,⟨Z3210,Z7321,Z3210,Z3210⟩⟩,⟨⟨Z603,Z4648,Z603,Z603⟩,⟨Z1392,(R Z5581 u90 90),Z1392,Z1392⟩,⟨(R u49 Z2515 49),Z6700,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3347,Z7641,Z3347,Z3347⟩⟩,⟨⟨(R u79 Z750 79),Z4837,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6034,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2762,Z7051,Z2762,Z2762⟩,⟨Z3647,Z7807,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4000,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1080 24),Z5101,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2096,Z6250,Z2096,Z2096⟩,⟨(R u127 Z3056 127),Z7226,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4328 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1257,Z5416,Z1257,Z1257⟩,⟨Z2364,(R (R Z6543 u98 98) u104 104),Z2364,Z2364⟩,⟨Z3229,(R (R Z7355 u98 98) u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z659 79),Z4724,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u20 Z1409 20),Z5701,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2538 113),(R Z6908 u99 99),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R Z7678 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z767 15),Z4892,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6088,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2796 102),Z7096,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z889,Z4950,Z889,Z889⟩,⟨Z1886,(R Z6144 u104 104),Z1886,Z1886⟩,⟨(R Z2880 u52 52),Z7122,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u102 Z283 102),Z4092,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1111,Z5180,Z1111,Z1111⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6323 u104 104),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u63 Z3128 63),(R (R Z7250 u98 98) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4460,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1296,Z5495,Z1296,Z1296⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6599 u99 99),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3259 127),(R Z7571 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z711,(R Z4785 u90 90),Z711,Z711⟩,⟨Z1482,(R Z5750 u96 96),Z1482,Z1482⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6980,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3561,(R Z7712 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3854,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z969,(R Z5004 u96 96),Z969,Z969⟩,⟨(R u102 Z1959 102),Z6188,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2956 113),Z7162,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4148 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1174,(R Z5338 u90 90),Z1174,Z1174⟩,⟨Z2248,Z6428,Z2248,Z2248⟩,⟨Z3187,(R Z7276 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u79 Z556 79),(R Z4542 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1343,(R (R Z5536 u90 90) u96 96),Z1343,Z1343⟩,⟨Z2477,(R Z6648 u104 104),Z2477,Z2477⟩,⟨(R u127 Z3293 127),(R Z7607 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4811,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1512,Z5854,Z1512,Z1512⟩,⟨(R u49 Z2719 49),Z7026,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,(R (R Z7743 u98 98) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z182 68) 100),Z3882,(R u100 (R u68 Z182 68) 100),(R u100 (R u68 Z182 68) 100)⟩,⟨Z1058,Z5073,Z1058,Z1058⟩,⟨(R (R Z2025 u99 99) u104 104),Z6220,(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R u106 Z3008 106),Z7196,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u68 Z390 68),Z4292,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u24 (R u20 Z1195 20) 24),Z5392,(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,⟨Z2330,Z6492,Z2330,Z2330⟩,⟨Z3216,Z7332,Z3216,Z3216⟩⟩,⟨⟨Z618,Z4680,Z618,Z618⟩,⟨(R u20 Z1396 20),(R Z5606 u96 96),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2525 113),Z6884,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R (R Z7645 u98 98) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z754 79),(R Z4854 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6052,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2776 u38 38),(R Z7058 u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3666,(R Z7836 u108 108),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4028,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1084,(R Z5111 u90 90),Z1084,Z1084⟩,⟨(R Z2108 u42 42),(R Z6260 u99 99),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3063 127),(R Z7231 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4356,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1273,(R Z5423 u90 90),Z1273,Z1273⟩,⟨(R u106 Z2375 106),(R (R Z6552 u98 98) u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3237 63),(R Z7424 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z676,Z4736,Z676,Z676⟩,⟨Z1413,(R Z5726 u96 96),Z1413,Z1413⟩,⟨(R u49 Z2547 49),(R Z6912 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R Z7689 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z788 79),Z4897,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6100,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2806,Z7101,Z2806,Z2806⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4902,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6112,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2840 127),(R Z7108 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z261,Z4044,Z261,Z261⟩,⟨(R u24 Z1089 24),Z5135,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u106 Z2116 106),(R Z6276 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3095 u52 52),(R Z7238 u98 98),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4380 u90 90) u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1283 u90 90),(R Z5432 u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2380 106),(R Z6564 u98 98),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3248 127),(R Z7439 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z691,Z4748,Z691,Z691⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5738 u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6935,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3493,(R Z7697 u99 99),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z4963,Z917,Z917⟩,⟨Z1897,Z6164,Z1897,Z1897⟩,⟨(R u49 Z2920 49),(R Z7131 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4112,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1122,(R Z5316 u96 96),Z1122,Z1122⟩,⟨Z2193,Z6347,Z2193,Z2193⟩,⟨(R u127 Z3153 127),(R Z7257 u99 99),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4492,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1301,Z5505,Z1301,Z1301⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6612 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),Z7580,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z716,Z4797,Z716,Z716⟩,⟨Z1499,Z5825,Z1499,Z1499⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6986,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3575,Z7721,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u52 52),(R Z5010 u96 96),(R (R u20 (R Z994 u4 4) 20) u52 52),(R (R u20 (R Z994 u4 4) 20) u52 52)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R Z6196 u98 98),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨Z2983,(R Z7178 u98 98),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z335 79),Z4184,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 (R u20 Z1183 20) 24),Z5351,(R u24 (R u20 Z1183 20) 24),(R u24 (R u20 Z1183 20) 24)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6448,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3198,(R Z7285 u108 108),Z3198,Z3198⟩⟩,⟨⟨Z588,(R Z4552 u96 96),Z588,Z588⟩,⟨Z1369,(R Z5560 u90 90),Z1369,Z1369⟩,⟨(R Z2503 u108 108),Z6668,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3317,Z7622,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),(R Z4820 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1518,Z5861,Z1518,Z1518⟩,⟨(R u113 Z2738 113),Z7041,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,(R Z7758 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z3918 u90 90),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1072,Z5082,Z1072,Z1072⟩,⟨Z2040,Z6231,Z2040,Z2040⟩,⟨(R u63 Z3024 63),Z7216,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4304,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u24 (R u20 Z1200 20) 24),Z5406,(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨Z2344,(R Z6507 u104 104),Z2344,Z2344⟩,⟨Z3222,(R Z7343 u98 98),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z645 79),Z4696,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u20 Z1402 20),(R Z5655 u96 96),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2530 113),Z6895,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,(R Z7652 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z760 15),Z4877,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6064 u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u102 Z2782 102),Z7070,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3749,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4918,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1784,Z6125,Z1784,Z1784⟩,⟨(R u127 Z2849 127),(R Z7113 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4052,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1093,(R Z5144 u96 96),Z1093,Z1093⟩,⟨(R u106 Z2168 106),Z6290,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u116 Z3106 116),Z7242,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4408 u90 90),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1289,(R Z5456 u96 96),Z1289,Z1289⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6572 u99 99),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3252 127),(R Z7460 u99 99),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z702,Z4753,Z702,Z702⟩,⟨Z1447,(R Z5742 u96 96),Z1447,Z1447⟩,⟨(R u113 Z2574 113),Z6944,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3517,(R Z7703 u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z937,(R Z4971 u90 90),Z937,Z937⟩,⟨(R u102 Z1905 102),Z6170,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2940 113),(R Z7144 u99 99),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4128,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1126 u88 88),Z5326,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2203,(R Z6410 u98 98),Z2203,Z2203⟩,⟨(R u127 Z3164 127),(R Z7263 u99 99),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4512,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1305,(R Z5519 u90 90),Z1305,Z1305⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6631 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),Z7586,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z720,Z4801,Z720,Z720⟩,⟨Z1504,Z5829,Z1504,Z1504⟩,⟨Z2700,(R (R Z6994 u98 98) u104 104),Z2700,Z2700⟩,⟨Z3593,(R Z7726 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3873,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1046,Z5034,Z1046,Z1046⟩,⟨Z1978,(R Z6205 u104 104),Z1978,Z1978⟩,⟨(R Z2991 u42 42),Z7189,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4258 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 (R u20 Z1188 20) 24),(R Z5365 u96 96),(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨Z2312,Z6464,Z2312,Z2312⟩,⟨Z3202,(R Z7297 u98 98),Z3202,Z3202⟩⟩,⟨⟨(R u68 Z593 68),Z4636,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1382,(R Z5573 u90 90),Z1382,Z1382⟩,⟨(R u49 Z2510 49),(R Z6687 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z7633 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),(R Z4825 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1535,Z5887,Z1535,Z1535⟩,⟨(R u113 Z2745 113),(R Z7046 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,(R Z7775 u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3990,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1077 24),(R Z5088 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6244,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3049 127),Z7221,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4312,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1235,Z5413,Z1235,Z1235⟩,⟨Z2351,(R (R Z6536 u98 98) u99 99),Z2351,Z2351⟩,⟨Z3226,Z7352,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z656 79),Z4712,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1406,(R Z5662 u96 96),Z1406,Z1406⟩,⟨(R u113 Z2534 113),Z6902,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,(R Z7671 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z764 15),Z4889,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u24 Z1617 24),(R Z6076 u104 104),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u102 Z2793 102),(R Z7077 u108 108),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z4946,Z864,Z864⟩,⟨(R Z1789 u36 36),(R Z6136 u99 99),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2859,(R Z7119 u99 99),Z2859,Z2859⟩⟩,⟨⟨(R u102 Z277 102),Z4072,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1108,Z5168,Z1108,Z1108⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6311 u98 98),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R Z3120 u108 108),Z7247,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z496,(R Z4428 u96 96),Z496,Z496⟩,⟨Z1293,(R Z5461 u96 96),Z1293,Z1293⟩,⟨(R u102 Z2389 102),(R (R Z6584 u99 99) u108 108),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3256 127),Z7567,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z707,Z4765,Z707,Z707⟩,⟨Z1478,(R Z5747 u96 96),Z1478,Z1478⟩,⟨(R u49 Z2610 49),(R Z6973 u99 99),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,Z7708,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3843,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z965 u84 84),(R Z4980 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1917,Z6182,Z1917,Z1917⟩,⟨(R u113 Z2952 113),(R Z7156 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4142,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1142,(R Z5334 u90 90),Z1142,Z1142⟩,⟨(R (R Z2237 u99 99) u108 108),Z6420,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3177,Z7270,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),(R Z4536 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1311,(R Z5529 u90 90),Z1311,Z1311⟩,⟨Z2465,(R Z6639 u104 104),Z2465,Z2465⟩,⟨(R u63 Z3274 63),(R Z7591 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4808,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1509,Z5835,Z1509,Z1509⟩,⟨(R u49 Z2707 49),(R Z7020 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3614,(R (R (R Z7736 u98 98) u99 99) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z174 68) 100),Z3879,(R u100 (R u68 Z174 68) 100),(R u100 (R u68 Z174 68) 100)⟩,⟨Z1052,Z5051,Z1052,Z1052⟩,⟨Z1989,Z6212,Z1989,Z1989⟩,⟨Z3002,(R Z7193 u99 99),Z3002,Z3002⟩⟩,⟨⟨(R u24 Z369 24),(R Z4270 u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1192 24),(R Z5370 u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2326,(R Z6476 u108 108),Z2326,Z2326⟩,⟨Z3212,(R Z7322 u98 98),Z3212,Z3212⟩⟩,⟨⟨(R u68 Z605 68),Z4674,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1393,(R Z5583 u90 90),Z1393,Z1393⟩,⟨(R u49 Z2518 49),Z6710,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,Z7642,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z751 79),(R Z4838 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6036,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2768,Z7052,Z2768,Z2768⟩,⟨Z3661,(R Z7811 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4006 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1081,(R Z5103 u90 90),Z1081,Z1081⟩,⟨(R Z2104 u42 42),Z6252,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3057 127),Z7227,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4340,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1259,(R Z5418 u90 90),Z1259,Z1259⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6544 u98 98) u104 104),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3232 63),(R Z7382 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4728,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1410,Z5702,Z1410,Z1410⟩,⟨(R u113 Z2540 113),Z6909,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3454,(R Z7680 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z768 15),Z4893,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6096,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2798 102),(R Z7097 u98 98),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4952 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1892 u38 38),Z6148,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u116 Z2886 116),(R Z7123 u108 108),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z284,Z4098,Z284,Z284⟩,⟨Z1112,Z5187,Z1112,Z1112⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6328,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u63 Z3138 63),(R Z7251 u98 98),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z506 u90 90),Z4464,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1297,Z5497,Z1297,Z1297⟩,⟨(R u106 Z2393 106),(R Z6600 u99 99),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3260 127),Z7572,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z712,(R Z4788 u96 96),Z712,Z712⟩,⟨Z1494,(R Z5751 u96 96),Z1494,Z1494⟩,⟨(R u113 Z2633 113),Z6981,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3564,(R (R Z7713 u104 104) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u20 Z971 20) 24),(R Z5006 u96 96),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u102 Z1960 102),Z6190,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2958 113),(R Z7163 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4168,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R Z5339 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2249,(R Z6432 u108 108),Z2249,Z2249⟩,⟨Z3188,(R Z7277 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z557 79),(R Z4544 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1356,(R (R Z5538 u90 90) u96 96),Z1356,Z1356⟩,⟨Z2478,(R Z6651 u104 104),Z2478,Z2478⟩,⟨(R u127 Z3295 127),Z7611,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4812,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1513,Z5855,Z1513,Z1513⟩,⟨(R u113 Z2727 113),(R Z7029 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3619,(R (R (R Z7749 u98 98) u104 104) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z185 68) 100),Z3883,(R u100 (R u68 Z185 68) 100),(R u100 (R u68 Z185 68) 100)⟩,⟨Z1063,(R Z5074 u90 90),Z1063,Z1063⟩,⟨(R Z2027 u104 104),Z6226,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3013 u90 90),(R Z7197 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4296,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1196 24),Z5394,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2338,(R Z6495 u98 98),Z2338,Z2338⟩,⟨Z3218,(R Z7333 u98 98),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z621 15),Z4684,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1397,(R Z5607 u96 96),Z1397,Z1397⟩,⟨(R u113 Z2526 113),Z6889,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,(R Z7646 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z755 79),(R Z4855 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1553,Z6056,Z1553,Z1553⟩,⟨(R Z2777 u38 38),(R Z7061 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4032,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1085,(R Z5112 u90 90),Z1085,Z1085⟩,⟨(R u106 Z2110 106),Z6264,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3071,Z7232,Z3071,Z3071⟩⟩,⟨⟨Z455,Z4358,Z455,Z455⟩,⟨Z1274,(R Z5427 u90 90),Z1274,Z1274⟩,⟨(R u102 Z2376 102),(R Z6555 u98 98),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3239 63),(R Z7425 u99 99),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z679,(R Z4737 u90 90),Z679,Z679⟩,⟨(R u20 Z1414 20),(R Z5727 u96 96),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2548 49),Z6913,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,(R (R Z7690 u98 98) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z789 79),Z4898,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6102,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2814 63),(R Z7102 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3730⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26747 ok26747)
